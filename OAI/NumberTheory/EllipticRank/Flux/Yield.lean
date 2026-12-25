-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Trial
public import OAI.NumberTheory.EllipticRank.Flux.Delivery

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq
variable [Regime z] {m : Mill z}
namespace Job
variable {p : Job m} {I J : NSA.Obj.{0}} [z.G.Small I] [z.G.Small J]

namespace Mix
variable {t : Template m.C}

open HX.Obj

variable (d : Menu p) (x : p.Slip t I)

private theorem sales_eq :
    sales d x = (d.D (p.deck I) x.1.hi - d.D (p.deck I) x.1.lo - 6*x.width) * d.denom := by
  unfold sales Slip.pay Menu.D
  simp_rw [show ∀ j, 6 * p.target j * x.width = (6*x.width) * p.target j by intro; ring]
  rw [Scale.sum_sub,Scale.sum_sub,Scale.sum_mul]
  · rw [← Menu.denom, sub_mul,sub_mul,
      div_mul_cancel₀ _ d.denom_pos.ne',div_mul_cancel₀ _ d.denom_pos.ne']
  exacts [fun I => plot_fun fun J r x a => Plot.app (legal_target p J) (Plot.app (legal_ieval_const d J) ‹Plot x›), fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Seat.legal_price J) (legal_auto (deck p I) J)) (Plot.app
    (legal_ieval_const d J) ‹Plot x_1›)) (legal_auto x.fst.hi J), fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Plot.app (Seat.legal_price J) (legal_auto (deck p I) J)) (Plot.app (legal_ieval_const d J) ‹Plot x_1›))
    (legal_auto x.fst.lo J), fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app (Scale.legal_sub J) (Plot.app (Plot.app (Plot.app (Seat.legal_price J) (legal_auto (deck p I) J)) (Plot.app (legal_ieval_const d J) ‹Plot x_1›))
    (legal_auto x.fst.hi J))) (Plot.app (Plot.app (Plot.app (Seat.legal_price J) (legal_auto (deck p I) J)) (Plot.app (legal_ieval_const d J) ‹Plot x_1›)) (legal_auto x.fst.lo J)), fun I_1 => plot_fun fun J r x_1 a => Plot.app (Plot.app
    (Scale.legal_mul J) (legal_auto (6 * Slip.width x) J)) (Plot.app (legal_target p J) (Plot.app (legal_ieval_const d J) ‹Plot x_1›))]

variable [compileScale.Small I]

set_option maxHeartbeats 4000000 in
private theorem pay_bound
    (a : (p.deck I).Safe x.1.lo) (b : (p.deck I).Safe x.1.hi) (j) :
    |x.pay j| ≤ tier z 7 := by
  have r := p.deck_rated (I := I) (by
    rw [Big,hcard_hFin,← hnatCast_le (α:=ℝ)]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
     have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q3 }
     let q5 := Tropic.Step.one q4
     have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 0) (Ej 5) q5) (@Iff.refl _) q2
     have q7 := Tropic.Step.cmp_link q4 (Scale.v compileScale) (Ej 5) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
     let q9 := Tropic.Step.two q4
     let q10 := Q 510000000
     have q11 := Tropic.Op.subRow q4 (hnatCast (hcard I)) (hnatCast (EjN 12))
     let q12 := Tropic.Step.cost q4 (Scale.v compileScale)
     have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q14 : (Tropic.Basis q4) := { base := 19, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q12) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v compileScale)) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h =>
                                        Ej 12) fun h => hnatCast (hcard I)) (Tropic.fork q4 5 (fun h => q10) fun h => Tropic.Op.sub q4 (hnatCast (hcard I)) (hnatCast (EjN 12))))) (Tropic.fork q4 9 (Tropic.fork q4 7 (fun h => hnatCast
       (EjN 12)) (Tropic.fork q4 8 (fun h => Tropic.Op.sub q4 (hnatCast (EjN 12)) (Ej 12)) fun h => Tropic.Op.sub q4 (Ej 0) (Ej 12))) (Tropic.fork q4 11 (Tropic.fork q4 10 (fun h => Ej 0) fun h => Tropic.Op.sub q4 (Ej 0) q10)
       (Tropic.fork q4 12 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v compileScale)))) }
     have q15 := Tropic.spot_intro q4 q14 6 (Tropic.Op.sub q4 (hnatCast (hcard I)) (hnatCast (EjN 12))) 19 rfl rfl
     have q16 := Tropic.spot_intro q4 q14 7 (hnatCast (EjN 12)) 19 rfl rfl
     have q17 := Tropic.spot_intro q4 q14 4 (hnatCast (hcard I)) 19 rfl rfl
     have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q11)
     have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 8 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 3 _ 19 rfl rfl) _ _ q16 (@Tropic.Op.subRow q4 _ _))
     have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 9 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 10 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ _)) _
       (@Tropic.Lin.rzNeg q4 q14 _ (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 11 _ 19 rfl rfl) q10 _ (@Tropic.spot_intro q4 q14 5 q10 19 rfl rfl) _ _ (@Tropic.spot_intro q4 q14 10 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ q10)))
     have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19) _ q20
     have q28 := Tropic.spot_intro q4 q14 8 (Tropic.Op.sub q4 (hnatCast (EjN 12)) (Ej 12)) 19 rfl rfl
     have q29 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (hnatCast (EjN 12)) (Ej 12))) (Tropic.Op.eqSub q4 (hnatCast (EjN 12)) (Ej 12)) (EjN_cast 12)
     have q30 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q28 (Tropic.Step.of_zero _ _ false q29)
     have q31 := Tropic.spot_intro q4 q14 9 (Tropic.Op.sub q4 (Ej 0) (Ej 12)) 19 rfl rfl
     have q32 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 (Ej 0) (Ej 12))) (Tropic.Op.leSub q4 (Ej 0) (Ej 12)) (@And.left _ _ (@Ej_trigger _))
     have q33 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 (Ej 0) q10)) (Tropic.Op.eqSub q4 (Ej 0) q10) (And.left (And.right (Ej_trigger 0)))
     have q34 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q4 q14 11 _ 19 rfl rfl) (Tropic.Step.of_zero _ _ false q33)
     have q35 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q31 q32) (Tropic.Pack.spot (Nat.pow 19 11)) q34
     have q36 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 8)) q30 _ q35
     have q41 := fun (q39 : Tropic.Good q4 false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q4 true true q10) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q10) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q10 true q39)
     have q43 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q14 1 q5 19 rfl rfl)
     have q44 := Tropic.Mag.ofUnit _ _ (Ej 5) _ (Tropic.Mag.negUnit _ _ _ q43)
     have q45 := Tropic.spot_intro q4 q14 2 (Scale.v compileScale) 19 rfl rfl
     have q47 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q43)
     have q50 := fun (q48 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q48)
     have q55 := @Iff.mp _ (¬Tropic.Cmp q4 q9 q10 q5) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q56 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))) 19 rfl rfl
     have q61 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q14 _ (@Tropic.Lin.rscale q4 q14 _ _ (@Tropic.spot_intro q4 q14 12 _ 19 rfl rfl) q5 _ (Tropic.spot_intro q4 q14 1 q5 19 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
       (@Tropic.Lin.radd q4 q14 _ _ (@Tropic.spot_intro q4 q14 13 _ 19 rfl rfl) _ _ q45 _ _ (@Tropic.spot_intro q4 q14 12 _ 19 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
     have q62 := Tropic.spot_intro q4 q14 13 (Tropic.Op.sub q4 2 (Scale.v compileScale)) 19 rfl rfl
     have q63 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v compileScale))) (Tropic.Op.leSub q4 2 (Scale.v compileScale)) (Scale.two_le (EjS 5))
     have q66 := fun (q60 : ¬Tropic.Promo q4 true q5 (Scale.v compileScale)) => have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q45 q60) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q62 q63) :); (Tropic.Lin.finish q4 q14 true q5 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q4 q14 1 q5 19 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                             (Nat.pow 19 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap
                                                                                             (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                             (Nat.pow 19 13))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q64) 1 (@Tropic.checked q4 q14 _ 19 rfl rfl) (Tropic.Step.pos_one q4) :)
     have q67 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q66)
     have q68 := Tropic.Mag.weak _ _ _ _ _ _ q45 _ _ (Tropic.spot_intro q4 q14 1 q5 19 rfl rfl) (@And.left _ _ (@EjS_cmp _)) (Tropic.Step.cmp_link _ q9 _ _ q67 q7) (Tropic.Mag.rootMark q4 (Ej 5))
     have q75 := fun (q73 : ¬Tropic.Promo q4 true q10 (Ej 12)) => Tropic.Lin.finish q4 q14 true q10 true (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.spot_intro q4 q14 5 q10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))
       (Tropic.Pack.spot (Nat.pow 19 11)))) (@Tropic.Lin.plus q4 q14 _ q10 _ (@Tropic.Lin.plus q4 q14 _ q10 _ (@Tropic.Lin.ofZero q4 q14 _ q10 _ q20) _ (@Tropic.Lin.ofNotPromo q4 q14 q10 _ _ _ (Tropic.spot_intro q4 q14 3
       (Ej 12) 19 rfl rfl) q73)) _ q35) 0 (@Tropic.checked q4 q14 _ 19 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q10) (@And.left _ _ (@Q_large _)))
     have q76 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q75)
     have q78 := Tropic.Lin.ofGood _ _ _ (Ej 12) _ _ _ q28 (Tropic.Step.of_zero _ _ false q29)
     have q81 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 19 3))) 1))) 19 rfl rfl
     have q84 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 12 rfl)
     have q85 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 5) (Ej 12) q5) (@Iff.refl _) q84
     have q87 := Tropic.checked q4 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))) 19 rfl rfl
     have q89 := fun (q1 : ¬LE.le (α := Hy ℝ) (hnatCast (hcard I)) (hnatCast (EjN (OfNat.ofNat (nat_lit 12))))) => have q24 := (fun (q22 : ¬Tropic.Good q4 true false (Tropic.Op.sub q4 (hnatCast (hcard I)) (hnatCast (EjN 12)))) => q1
       (@Iff.mpr _ _ (@Tropic.Op.leSub q4 _ _) (@Tropic.Step.sign_cover q4 _ q22)) :); have q25 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q15 (Classical.byContradiction q24) :); have q38 := (fun (q8 : ¬Tropic.Cmp q4 q9 q10 (hnatCast
       (hcard I))) => have q26 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q8) (Tropic.Pack.spot (Nat.pow 19 6)) q25 :); have q27 := (Tropic.Lin.plus _ _ _ _ _
       (Tropic.Lin.ofZero _ _ true q10 _ q21) _ q26 :); (Tropic.Lin.finish q4 q14 true q10 true (Tropic.Pack.spot (Nat.pow 19 5)) (@Tropic.spot_intro q4 _ 5 q10 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 9))
       (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 11)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 19 10))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.spot (Nat.pow 19 11))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q36) 0 (@Tropic.checked q4 q14 _ 19 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q10) (@And.left _ _
       (@Q_large _))) :) :); have q42 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q38) q41 :); have q54 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 5 q10 19 rfl rfl) _ _ q17 (Classical.byContradiction q38) q41
       (Tropic.Mag.rootMark q4 q9) :); have q58 := (fun (q46 : Tropic.Cmp q4 q9 q12 q5) => have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q12 19 rfl rfl) _ _ (Tropic.spot_intro q4 q14 1 q5 19 rfl rfl) q46 q50
       (Tropic.Mag.rootMark q4 q9) :); have q52 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q14 0 q12 19 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q47 _ q51) (@Tropic.checked q4 q14 _ 19 rfl rfl) :);
       have q53 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q4 q14 1 q5 19 rfl rfl) (@Scale.small_mod _ _ qi1) q42 q52 :); have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 1 q5 19 rfl rfl) _ _
       (Tropic.spot_intro q4 q14 5 q10 19 rfl rfl) q55 q7 _ (Tropic.Mag.plus _ _ _ _ q53 _ q54) q56 :); (Tropic.Mag.finish _ _ q57 :) :); have q59 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q4 q14 0 q12 19 rfl rfl) _ _ q45
       (Tropic.Step.cost_ub _ _ q58) q50 (Tropic.Mag.twoMark q4 (Ej 5)) :); have q69 := (Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q59 _ q68) :); have q70 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q4 q14 0 q12 19 rfl rfl) _ q69 (@Tropic.checked q4 q14 _ 19 rfl rfl) :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ q17 _ _ (Tropic.spot_intro q4 q14 1 q5 19 rfl rfl) (@Scale.small_mod _ _ qi1) q42 q70 :);
       have q77 := (Tropic.Lin.ofGood _ _ _ (Ej 12) _ _ _ q15 (Classical.byContradiction q24) :); have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) q77 (Tropic.Pack.spot (Nat.pow 19 8)) q78 :); have q83 := (fun
       (q72 : ¬Tropic.Cmp q4 q9 (Ej 12) (hnatCast (hcard I))) => have q80 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q14 _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))
       (Tropic.Lin.ofSmall _ _ true _ true _ _ q17 q72) :); (Tropic.Lin.finish q4 q14 true (Ej 12) true (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q4 q14 3 (Ej 12) 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
       (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q79) 0 q81 q76 :) :); have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q14 3 (Ej 12) 19 rfl rfl) _ _ q17 (Classical.byContradiction q83)
       (Tropic.Step.cmp_z _ _ _ _ q85) (Tropic.Mag.twoMark q4 (Ej 5)) :); have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q14 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro q4 q14 3 (Ej 12) 19 rfl rfl) q85 q7 _
       (Tropic.Mag.plus _ _ _ _ q71 _ q86) q87 :); (Tropic.Mag.finish _ _ q88 :)
     exact Classical.byContradiction q89))
  have lo := r.mono j (p.deck I).safe_bot a bot_le
  have hi := r.mono j b (p.deck I).safe_top le_top
  rw [(score_price j).bot] at lo
  have m : (p.deck I).X.dim = z.G.res (hcard I) * p.V.dim := p.base.pow_mass
  have w : x.width ≤ (p.deck I).X.dim := by
    rw [Slip.width,Sector.dim_obj]
    exact (sub_le_self _ x.1.lo.dim_nonneg).trans x.1.hi.dim_le
  have h : 0 ≤ x.width := x.1.obj.dim_nonneg
  rw [Slip.pay]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := Input.instLightGMarks z
   let q3 := Seat.price (deck p I) j x.fst.hi - Seat.price (deck p I) j x.fst.lo
   let q4 := p.target j
   let q5 := 6 * q4 * Slip.width x
   let q6 := q3 - q5
   have q7 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Ej 0
   let q11 := Tropic.Step.one q9
   have q12 := @Iff.mp _ (¬Tropic.Cmp q9 q10 (Ej 5) q11) (@Iff.refl _) q7
   have q13 := Tropic.Step.cmp_link q9 (Scale.v compileScale) (Ej 5) q11 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12)
   let q14 := Tropic.Mag.join q9 q10 (Ej 5)
   let q15 := Ej 7
   let q16 := Tropic.Mag.join q9 q14 q15
   let q17 := Scale.v z.G
   let q18 := Tropic.Mag.join q9 (Tropic.Mag.join q9 q16 (Ej 10)) q17
   have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q18)
   have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
   let q21 := Scale.R.val (Scale.res z.G q15)
   let q22 := q15 - q21
   let q23 := Tropic.Step.cost q9 (Scale.v compileScale)
   let q24 := Scale.R.val q4
   let q25 := @HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 6) q24
   let q26 := Scale.R.val (Slip.width x)
   let q27 := Scale.R.val (6 * q4) * q26
   let q28 : (Hy ℝ) := hnatCast (hcard I)
   let q29 := Scale.R.val (Scale.res z.G q28)
   let q30 := Scale.R.val (dim p.V)
   let q31 := q29 * q30
   let q32 := |Scale.R.val q6|
   let q33 := Scale.R.val (dim (deck p I).X)
   let q34 := q28 - q29
   let q35 := Scale.R.val (Seat.price (deck p I) j x.fst.hi)
   let q36 := max (q35 - Scale.R.val (Seat.price (deck p I) j ⊤)) 0
   have q37 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 998)
   let q38 := @HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q24 (@Scale.R.val z.G 1000)
   let q39 := Scale.R.val (q4 / 1000) * q33
   let q40 := @Scale.R.val z.G 0
   let q41 := Scale.R.val (Seat.price (deck p I) j x.fst.lo)
   have q42 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                         (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                         (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27))))
                                         (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24)
     (Tropic.fork q9 19 (fun h => q32) fun h => q33))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h =>
     q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27 (fun h => q41) fun h => max (q41 - q35) 0)))) }) 2 (Tropic.Step.cost q9 (Ej 5)) 29 rfl rfl
   have q43 := Tropic.Mag.marked _ _ _ _ _ q42 (Tropic.Mag.rightMark _ _ _ _ q20)
   have q44 := Tropic.Mag.plus _ _ _ _ q43 _ (@Tropic.Mag.weak q9 _ q18 _ _ _ (@Tropic.spot_intro q9 _ 1 _ 29 rfl rfl) _ _ q42 (@Tropic.Step.cost_lb q9 _) (Tropic.Step.cmp_z _ _ _ _ q12) (@Tropic.Mag.twoMark q9 q18))
   have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 0 q11 29 rfl rfl))) _ q44
   have q46 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                         (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                         (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27))))
                                         (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24)
     (Tropic.fork q9 19 (fun h => q32) fun h => q33))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h =>
     q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27 (fun h => q41) fun h => max (q41 - q35) 0)))) }) 0 q11 29 rfl rfl
   have q47 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                         (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                         (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27))))
                                         (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24)
     (Tropic.fork q9 19 (fun h => q32) fun h => q33))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h =>
     q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27 (fun h => q41) fun h => max (q41 - q35) 0)))) }) 1 (Ej 5) 29 rfl rfl
   have q48 := Tropic.checked q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                      (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                      (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27)))) (Tropic.fork q9 20
     (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24) (Tropic.fork q9 19 (fun h => q32) fun h => q33)))
     (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h => q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27
     (fun h => q41) fun h => max (q41 - q35) 0)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1))))))) 29 rfl rfl
   have q49 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q47 q12 q13 _ q45 q48
   have q50 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 7 rfl)
   have q51 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 5) q15 q11) (@Iff.refl _) q50
   let q52 := Tropic.Step.two q9
   have q53 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                         (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                         (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27))))
                                         (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24)
     (Tropic.fork q9 19 (fun h => q32) fun h => q33))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h =>
     q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27 (fun h => q41) fun h => max (q41 - q35) 0)))) }) 3 q15 29 rfl rfl
   have q54 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                         (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                         (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27))))
                                         (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24)
     (Tropic.fork q9 19 (fun h => q32) fun h => q33))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h =>
     q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27 (fun h => q41) fun h => max (q41 - q35) 0)))) }) 4 (Tropic.Step.cost q9 q15) 29 rfl rfl
   have q55 := Tropic.Mag.weak _ _ _ q52 _ _ q53 _ _ q54 (Tropic.Step.cost_lb q9 q15) (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q9 q18)
   have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ q18 q15 _ (@Tropic.spot_intro q9 _ 4 _ 29 rfl rfl) (@Tropic.Mag.rightMark q9 q18 q14 q15 (Tropic.Mag.leftMark _ _ _ _ q19))) _ q55
   have q57 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q18 _ (@Tropic.Mag.ofOne q9 _ _ q46)) _ q56
   have q58 := Tropic.checked q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                      (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                      (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27)))) (Tropic.fork q9 20
     (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24) (Tropic.fork q9 19 (fun h => q32) fun h => q33)))
     (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h => q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27
     (fun h => q41) fun h => max (q41 - q35) 0)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))) 29 rfl rfl
   have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q53 q51 q13 _ q57 q58
   have q60 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 7) 10 rfl)
   have q61 := @Iff.mp _ (¬Tropic.Cmp q9 q15 (Ej 10) q11) (@Iff.refl _) q60
   have q62 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                         (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                         (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27))))
                                         (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24)
     (Tropic.fork q9 19 (fun h => q32) fun h => q33))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h =>
     q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27 (fun h => q41) fun h => max (q41 - q35) 0)))) }) 5 (Ej 10) 29 rfl rfl
   have q63 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                         (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                         (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27))))
                                         (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24)
     (Tropic.fork q9 19 (fun h => q32) fun h => q33))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h =>
     q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27 (fun h => q41) fun h => max (q41 - q35) 0)))) }) 6 (Tropic.Step.cost q9 (Ej 10)) 29 rfl rfl
   have q64 := Tropic.Mag.weak _ _ _ q52 _ _ q62 _ _ q63 (Tropic.Step.cost_lb q9 (Ej 10)) (Tropic.Step.cmp_z _ _ _ _ q61) (Tropic.Mag.twoMark q9 q18)
   have q65 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ q18 _ _ (@Tropic.spot_intro q9 _ 6 _ 29 rfl rfl) (@Tropic.Mag.rightMark q9 q18 q16 _ q19)) _ q64
   have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q18 _ (@Tropic.Mag.ofOne q9 _ _ q46)) _ q65
   have q67 := Tropic.checked q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                      (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                      (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27)))) (Tropic.fork q9 20
     (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24) (Tropic.fork q9 19 (fun h => q32) fun h => q33)))
     (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h => q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27
     (fun h => q41) fun h => max (q41 - q35) 0)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))))) 29 rfl rfl
   have q68 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q62 q61 q13 _ q66 q67
   have q69 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q49 q59) q68
   have q70 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 10) 50 rfl)
   have q71 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 10) (Ej 50) q11) (@Iff.refl _) q70
   have q72 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 7 _ 29 rfl rfl) _ _ q46 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q71) (@Tropic.Mag.rightMark q9 q18 _ q17 (Tropic.Mag.rootMark q9 q18))
   have q73 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                         (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                         (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27))))
                                         (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24)
     (Tropic.fork q9 19 (fun h => q32) fun h => q33))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h =>
     q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27 (fun h => q41) fun h => max (q41 - q35) 0)))) }) 7 (Ej 50) 29 rfl rfl
   have q74 := Tropic.checked q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                      (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                      (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27)))) (Tropic.fork q9 20
     (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24) (Tropic.fork q9 19 (fun h => q32) fun h => q33)))
     (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h => q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27
     (fun h => q41) fun h => max (q41 - q35) 0)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) 29 rfl rfl
   have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q73 q71 q13 _ q72 q74
   have q78 := fun (q76 : ¬Tropic.Cmp q9 q17 q15 q11) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q9 q18 _ q17 (Tropic.Mag.joinOut _ _ _ _ q69 q75) (@Tropic.Mag.forceOut q9 _ q18 q17 q11 _ q46 q15 _ q53 q76 q13 _ q57 q58))
   have q79 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q15) (Classical.byContradiction q78)
   have q80 := @Iff.mp _ (¬Tropic.Cmp q9 q17 q11 q22) (@Iff.refl _) q79
   let q83 := Q 510000000
   let q84 := Tropic.Step.zero q9
   have q85 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 q10 q83)) (Tropic.Op.eqSub q9 q10 q83) (And.left (And.right (Ej_trigger 0)))
   have q86 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q83 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q87 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q88 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q86 q87
   have q89 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q10 q83) (Tropic.X.NF.atom q9 q10) (Tropic.X.NF.atom q9 q83) q88
   have q90 := Tropic.X.D.good _ _ q83 _ _ _ q89 (Tropic.Step.of_zero _ _ false q85)
   have q91 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q92 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q91 q87
   have q93 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q10 q15) (Tropic.X.NF.atom q9 q10) (Tropic.X.NF.atom q9 q15) q92
   have q94 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q10 q15)) (Tropic.Op.leSub q9 q10 q15) (@And.left _ _ (@Ej_trigger _))
   have q95 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q96 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
   have q97 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q95 q91 q96
   have q98 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q83 _ _ _ q93 q94) q97
   have q99 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q83 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q100 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q83 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))))
   have q101 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q95 q99 q100
   have q102 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q104 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q83 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q105 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q91 q104
   have q109 := fun (q82 : ¬Tropic.Promo q9 true q83 q15) => have q103 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q9 q83 _ q15 _ (Tropic.X.NF.atom q9 q15) q82) q102 :); have q106 := (Tropic.X.D.plus _ _ _ _ _ _ q103
     (Tropic.X.D.plus _ _ _ _ _ _ q90 q98 q101) q105 :); have q107 := (Tropic.X.D.doneNeg _ _ _ _ _ q106 (Tropic.X.NF.atom q9 q83) q86 :);
     (@Iff.mp (0 < q83) (¬Tropic.Good q9 true true q83) (Tropic.Op.ltNot q9 q84 q83) (@And.left _ _ (@Q_large _)) q107 :)
   have q111 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 q16 (Scale.v feeScale))
   have q112 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q111)
   have q113 := Tropic.Mag.marked _ _ _ _ _ q42 (Tropic.Mag.rightMark _ _ _ _ q112)
   have q114 := Tropic.Mag.plus _ _ _ _ q113 _ (@Tropic.Mag.weak q9 _ _ q52 _ _ q47 _ _ q42 (@Tropic.Step.cost_lb q9 _) (Tropic.Step.cmp_z _ _ _ _ q12) (@Tropic.Mag.twoMark q9 _))
   have q115 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ q46)) _ q114
   have q116 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q47 q12 q13 _ q115 q48
   have q117 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ q46)) _ (@Tropic.Mag.plus q9 _ _ _ (@Tropic.Mag.marked q9 _ _ q15 _ q54 (@Tropic.Mag.rightMark q9 _ q14 q15
     (Tropic.Mag.leftMark _ _ _ _ q111))) _ (@Tropic.Mag.weak q9 _ _ q52 q15 _ q53 _ _ q54 (Tropic.Step.cost_lb q9 q15) (Tropic.Step.cmp_z _ _ _ _ q51) (@Tropic.Mag.twoMark q9 _)))
   have q118 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q53 q51 q13 _ q117 q58
   have q119 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q62 q61 q13 _ (@Tropic.Mag.weak q9 _ _ _ _ _ q62 q11 _ q46 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q61) (@Tropic.Mag.rightMark q9 _ q16 _ q111))
     (@Tropic.checked q9 _ _ 29 rfl rfl)
   have q120 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q116 q118) q119
   let q122 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q24 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   let q123 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨6, 0, 0⟩) q122
   let q124 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   let q125 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q24 (nat_lit 1) q124
   let q126 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨6, 0, 0⟩) q125
   have q127 := Tropic.Op.scaleMul q9 6 q24 q25 1 6 rfl (Tropic.Op.castRow q9 6)
   have q128 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q122
   have q129 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) q128 rfl
   let q130 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q122
   have q131 := Tropic.X.NF.scale q9 q24 q25 q130 q123 0 6 5 0 rfl q127 (Tropic.X.NF.atom q9 q24) q129
   have q132 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q124
   have q133 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q24 _ _ _ 1 q132
   have q134 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) q133 rfl
   have q135 := Tropic.X.NF.mul q9 q25 q26 q27 q123 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q124) q126 (@Eq.refl (Hy ℝ) q27) q131 (Tropic.X.NF.atom q9 q26) q134
   let q138 := q40 - q26
   have q151 := fun (q149 : Tropic.Good q9 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q149)
   have q157 := fun (q148 : Tropic.Cmp q9 q52 q23 q11) => have q152 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 9 q23 29 rfl rfl) _ _ q46 q148 q151 (Tropic.Mag.twoMark q9 q10) :); have q153 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q9 _ q10 _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q46))) _ q152 :); have q154 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q9 _ 9 q23 29 rfl rfl) _ q153
     (@Tropic.checked q9 _ _ 29 rfl rfl) :); have q155 := (Tropic.Mag.weak _ _ _ _ _ _ q47 _ _ q46 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12) q154 :);
     have q156 := (Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q47 q12 q13 _ q155 (@Tropic.checked q9 _ _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q156 :)
   have q158 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                          (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                          (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27))))
                                          (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24)
     (Tropic.fork q9 19 (fun h => q32) fun h => q33))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h =>
     q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27 (fun h => q41) fun h => max (q41 - q35) 0)))) }) 9 q23 29 rfl rfl
   have q159 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                          (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                          (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27))))
                                          (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24)
     (Tropic.fork q9 19 (fun h => q32) fun h => q33))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h =>
     q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27 (fun h => q41) fun h => max (q41 - q35) 0)))) }) 10 (Scale.v compileScale) 29 rfl rfl
   have q160 := Tropic.Mag.weak _ _ _ q52 _ _ q158 _ _ q159 (Tropic.Step.cost_ub _ _ q157) q151 (Tropic.Mag.twoMark q9 q18)
   have q161 := Tropic.Mag.plus _ _ _ _ q160 _ (@Tropic.Mag.weak q9 _ q18 _ _ _ q159 q11 _ q46 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q9 q52 q23 _ (Tropic.Step.cost_ub _ _ q157) q151) (Tropic.Mag.rightMark _ _ _ _ q20))
   have q162 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q18 _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q46))) _ q161
   have q163 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q9 _ 9 q23 29 rfl rfl) _ q162 (@Tropic.checked q9 _ _ 29 rfl rfl)
   have q167 := fun (q147 : ¬Tropic.Cmp q9 q17 q28 q11) => have q164 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 17 q28 29 rfl rfl) _ _ q46 (@Scale.small_mod _ _ qi4) (Tropic.Step.cmp_z _ _ _ _ q147) q163 :);
     have q165 := (Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ (@Tropic.spot_intro q9 _ 17 q28 29 rfl rfl) q147 q13 _ q164 (@Tropic.checked q9 _ _ 29 rfl rfl) :); have q166 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q69 q75) q165 :); (Tropic.Mag.finish _ _ q166 :)
   have q168 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q28) (Classical.byContradiction q167)
   have q169 := @Iff.mp _ (¬Tropic.Cmp q9 q17 q11 q34) (@Iff.refl _) q168
   let q172 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q29 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   let q173 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q29 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q9))))
   have q174 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   have q175 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q29 _ _ _ 1 q174
   have q176 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q175 (@Eq.refl Bool true)
   have q177 := Tropic.X.NF.mul q9 q29 q30 q31 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q172) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q30 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) q173 (@Eq.refl (Hy ℝ) q31) (Tropic.X.NF.atom q9 q29) (Tropic.X.NF.atom q9 q30) q176
   have q178 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q29 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q180 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q33 q31) (@Iff.mp _ _ (@RTrop.eq _ _ _) m))
   have q181 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q29 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q182 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q33 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   let q183 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q182
   have q184 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q183
   have q185 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q181 q184
   have q186 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q33 q31) (Tropic.X.NF.atom q9 q33) q177 q185
   have q187 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q182 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q188 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q187 q181 q96
   have q189 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q33 _ _ _ q186 q180) q188
   have q190 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q182)
   have q191 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q181 q190
   have q192 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q182 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q196 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ q14 _ _ q42 (@Tropic.Mag.rightMark q9 q14 q10 _ (@Tropic.Mag.rootMark q9 q14))) _ (@Tropic.Mag.weak q9 _ q14 q52 _ _ q47 _ _ q42 (@Tropic.Step.cost_lb q9 _)
     (Tropic.Step.cmp_z _ _ _ _ q12) (@Tropic.Mag.twoMark q9 q14))
   have q197 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q14 _ (@Tropic.Mag.ofOne q9 _ _ q46)) _ q196
   have q198 := Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q47 q12 q13 _ q197 q48
   have q199 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q14 _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q46))) 2
   have q205 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                          (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                          (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27))))
                                          (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24)
     (Tropic.fork q9 19 (fun h => q32) fun h => q33))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h =>
     q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27 (fun h => q41) fun h => max (q41 - q35) 0)))) }) 14 q29 29 rfl rfl
   have q206 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                          (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                          (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27))))
                                          (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24)
     (Tropic.fork q9 19 (fun h => q32) fun h => q33))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h =>
     q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27 (fun h => q41) fun h => max (q41 - q35) 0)))) }) 15 q30 29 rfl rfl
   have q207 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                          (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                          (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27))))
                                          (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24)
     (Tropic.fork q9 19 (fun h => q32) fun h => q33))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h =>
     q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27 (fun h => q41) fun h => max (q41 - q35) 0)))) }) 16 q31 29 rfl rfl
   have q213 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ q14 q52 q23 _ q158 _ _ q159 (Tropic.Step.cost_ub _ _ q157) q151 (@Tropic.Mag.twoMark q9 q14)) _ (@Tropic.Mag.weak q9 _ q14 _ _ _ q159 q11 _ q46 (@And.left _ _ (@EjS_cmp _))
     (@Tropic.Step.cmp_link q9 q52 q23 _ (Tropic.Step.cost_ub _ _ q157) q151) (@Tropic.Mag.rightMark q9 q14 q10 _ (@Tropic.Mag.rootMark q9 q14)))
   have q214 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q14 _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q46))) _ q213
   have q215 := Tropic.Mag.forceMark _ _ _ _ _ q158 _ q214 (@Tropic.checked q9 _ _ 29 rfl (@Eq.refl Bool true))
   have q219 := fun (q217 : Tropic.Good q9 false false q24) => @Iff.mp (q40 < q24) (¬Tropic.Good q9 true true q24) (Tropic.Op.ltNot q9 q84 q24) (@Iff.mp _ _ (@RTrop.lt _ _ q4) (@And.left _ _ (@target_size z qi1 qi2 p j)))
     (Tropic.Step.of_zero q9 q24 true q217)
   have q220 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 18 q24 29 rfl rfl) _ _ q46 (@And.left _ _ (@And.right _ _ (@target_size z qi1 qi2 p j))) q219 q215
   have q223 := fun (q221 : Tropic.Good q9 false false q30) => @Iff.mp (q40 < q30) (¬Tropic.Good q9 true true q30) (Tropic.Op.ltNot q9 q84 q30) (@Iff.mp _ _ (@RTrop.lt _ _ _) (@And.left _ _ (@tape_size z qi1 qi2 p)))
     (Tropic.Step.of_zero q9 q30 true q221)
   have q224 := Tropic.Mag.weak _ _ _ _ _ _ q206 _ _ q46 (@And.left _ _ (@And.right _ _ (@tape_size z qi1 qi2 p))) q223 q215
   have q230 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 5⟩) (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) q128 rfl
   have q233 := fun (q228 : ¬Tropic.Cmp q9 q52 q24 q25) => have q229 := (Tropic.X.D.small q9 false q24 false q25 q123 q131 q228 :); have q231 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q229 q230)
     (Tropic.X.NF.atom q9 q24) :); (@Iff.mp (q40 < q24) (¬Tropic.Good q9 true true q24) (Tropic.Op.ltNot q9 q84 q24) (@Iff.mp _ _ (@RTrop.lt _ _ q4) (@And.left _ _ (@target_size z qi1 qi2 p j))) (Tropic.Step.of_zero q9 q24 true q231) :)
   have q237 := fun (q227 : ¬Tropic.Cmp q9 q52 q25 q24) => have q234 := (Tropic.X.D.small q9 false q25 false q24 q130 (Tropic.X.NF.atom q9 q24) q227 :); have q235 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q234 q129) q131 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q233) q219 q235 :)
   have q238 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q233) q219
   have q239 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                          (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                          (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27))))
                                          (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24)
     (Tropic.fork q9 19 (fun h => q32) fun h => q33))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h =>
     q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27 (fun h => q41) fun h => max (q41 - q35) 0)))) }) 11 q25 29 rfl rfl
   have q240 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                          (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                          (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27))))
                                          (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24)
     (Tropic.fork q9 19 (fun h => q32) fun h => q33))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h =>
     q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27 (fun h => q41) fun h => max (q41 - q35) 0)))) }) 18 q24 29 rfl rfl
   have q241 := Tropic.Mag.weak _ _ _ _ _ _ q239 _ _ q240 (Classical.byContradiction q237) q238 (Tropic.Mag.twoMark q9 q14)
   let q248 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   have q250 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q251 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q248 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q172)
   have q252 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q172 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q253 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q248
   have q254 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q252 q253
   have q255 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q28 q29) (Tropic.X.NF.atom q9 q28) (Tropic.X.NF.atom q9 q29) q254
   have q256 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q257 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q172)
   have q258 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q256 q257
   have q263 := fun (q261 : ¬Tropic.Good q9 true false q30) => @Iff.mp (q40 < q30) (¬Tropic.Good q9 true true q30) (Tropic.Op.ltNot q9 q84 q30) (@Iff.mp _ _ (@RTrop.lt _ _ _) (@And.left _ _ (@tape_size z qi1 qi2 p)))
     (Tropic.Step.sign_cover _ _ q261)
   have q268 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q18 _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q46))) 2
   have q270 := Tropic.Mag.weak _ _ _ _ _ _ q240 _ _ q46 (@And.left _ _ (@And.right _ _ (@target_size z qi1 qi2 p j))) q219 q163
   have q271 := Tropic.Mag.weak _ _ _ _ _ _ q206 _ _ q46 (@And.left _ _ (@And.right _ _ (@tape_size z qi1 qi2 p))) q223 q163
   have q272 := Tropic.Mag.plus _ _ _ _ q271 _ (@Tropic.Mag.strong q9 _ q18 _ q11 _ q46 q15 _ q53 q51 q13)
   have q281 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q124)
   have q282 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q192 q281
   have q283 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q26 q33) (Tropic.X.NF.atom q9 q26) (Tropic.X.NF.atom q9 q33) q282
   have q284 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q26 q33)) (Tropic.Op.leSub q9 q26 q33) (@Iff.mp _ _ (@RTrop.le _ _ _) w)
   have q285 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q124 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q286 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q192 q285 q96
   have q287 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q26 _ _ _ q283 q284) q286
   have q288 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q124)
   have q289 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q192 q288
   have q291 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q124 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q295 := Tropic.X.D.good q9 true q138 false q26 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q124) (Tropic.X.NF.atom q9 q26) (@Iff.mp _ _ (@RTrop.le _ _ _) h)
   have q296 := Tropic.X.NF.sub q9 q84 q26 q138 (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q124) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q124)
     (Tropic.Op.subRow q9 q84 q26) rfl (Tropic.X.NF.atom q9 q26) q291
   have q301 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q125 (⟨6, 0, 0⟩) (⟨0, 6, 0⟩) rfl
   let q302 := Scale.R.val q3 - Scale.R.val q5
   let q303 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q41 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
   let q304 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q303
   let q305 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
   have q306 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q303 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q307 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q305
   have q308 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q306 q307
   have q309 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q35 q41) (Tropic.X.NF.atom q9 q35) (Tropic.X.NF.atom q9 q41) q308
   have q310 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q304 q305
   have q311 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q125 (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
   have q312 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q304
   have q313 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q311 q312
   have q314 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q313 q310
   have q315 := Tropic.X.NF.sub q9 (q35 - q41) q27 q302 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q304 q305) q126 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q304 (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 6, 0⟩) q125)) q305) (Tropic.Op.subRow q9 (q35 - q41) q27) q309 q135 q314
   have q316 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q303 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q317 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q316 q301 q96
   have q318 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q319 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q317 q318 q96
   have q320 := Tropic.X.NF.sub _ q84 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) _ _ (Tropic.Op.negRow q9 q302) (@Eq.refl (Hy ℝ) q84) q315 q319
   have q321 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q322 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q311 q321
   have q323 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q324 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q306 q322 q323
   have q325 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q326 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q324 q325 q321
   have q327 := Tropic.X.NF.sub _ _ _ _ _ _ _ (@Tropic.Op.subRow q9 q32 _) (Tropic.X.NF.atom q9 q32) q320 q326
   have q335 := Tropic.Mag.strong _ _ (Tropic.Mag.join q9 q16 (Scale.v feeScale)) _ _ _ q46 _ _ q53 q51 q13
   have q336 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                          (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                          (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27))))
                                          (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24)
     (Tropic.fork q9 19 (fun h => q32) fun h => q33))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h =>
     q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27 (fun h => q41) fun h => max (q41 - q35) 0)))) }) 23 q35 29 rfl rfl
   have q337 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 q16 (Scale.v feeScale))
   have q345 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q346 := Tropic.Op.subRow q9 q36 (q35 - Scale.R.val (Seat.price (deck p I) j ⊤))
   have q347 := Tropic.Op.subRow q9 q35 (Scale.R.val (Seat.price (deck p I) j ⊤))
   have q348 := Tropic.X.NF.atom q9 (Scale.R.val (Seat.price (deck p I) j ⊤))
   have q349 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val (Seat.price (deck p I) j ⊤)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩)
     (⟨1, 0, 0⟩) rfl
   have q350 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q349 q307
   have q351 := Tropic.X.NF.sub _ _ _ _ _ _ _ q347 (Tropic.X.NF.atom q9 q35) q348 q350
   have q352 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val (Seat.price (deck p I) j ⊤)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩)
     (⟨0, 1, 0⟩) rfl
   have q353 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q354 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q318 q353
   have q355 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q352 q354 q353
   have q356 := Tropic.X.NF.sub _ _ _ _ _ _ _ q346 (Tropic.X.NF.atom q9 q36) q351 q355
   have q357 := Tropic.X.D.good _ true q35 false _ _ q356 (@Tropic.Op.maxX q9 _ q84)
   have q358 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q359 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q360 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q358 q359
   have q361 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val (Seat.price (deck p I) j ⊤)) (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q362 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q360 q361
   have q364 := Tropic.Op.flipMul q9 q24 (Tropic.Op.inv q9 1000) q38 (Tropic.Op.divRow q9 q24 1000)
   have q365 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 1000)
   have q366 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) q128 rfl
   let q367 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 999⟩) q122
   have q368 := Tropic.X.NF.scale q9 q24 q38 q130 q367 999 1 0 999 rfl (Tropic.Op.scaleMul _ _ _ _ _ _ q364 q365) (Tropic.X.NF.atom q9 q24) q366
   let q369 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 999⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q24 (nat_lit 1) q182)
   have q370 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q182
   have q371 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q24 _ _ _ 1 q370
   have q372 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) (⟨1, 0, 999⟩) q371 rfl
   have q373 := Tropic.X.NF.mul q9 q38 q33 q39 q367 q183 q369 (@Eq.refl (Hy ℝ) q39) q368 (Tropic.X.NF.atom q9 q33) q372
   have q374 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q24 (nat_lit 1) q182) (⟨1, 0, 999⟩) (⟨0, 1, 999⟩) rfl
   have q376 := Tropic.Op.subRow q9 (Scale.R.val (Seat.price (deck p I) j ⊤)) q39
   have q377 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q24 (nat_lit 1) q182) (⟨0, 1, 999⟩) (⟨1, 0, 999⟩) rfl
   have q378 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val (Seat.price (deck p I) j ⊤)) (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q379 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q377 q378
   have q380 := Tropic.X.NF.sub _ _ _ _ _ _ _ q376 q348 q373 q379
   have q381 := Tropic.Op.leSub q9 (Scale.R.val (Seat.price (deck p I) j ⊤)) q39
   have q382 := Iff.mp (@RTrop.le _ _ _) (@Seat.Rated.cap _ qi1 _ _ _ r j)
   have q383 := (Iff.mp q381 (by exact_mod_cast q382) : (Tropic.Good q9 true true (Tropic.Op.sub q9 (Scale.R.val (Seat.price (deck p I) j ⊤)) q39)))
   have q384 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q352 q377 q96
   have q385 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q35 _ _ _ q380 q383) q384
   have q386 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (Scale.R.val (Seat.price (deck p I) j ⊤)) (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q387 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q377 q386
   have q388 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q389 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q352 q388
   have q395 := fun (q393 : ¬Tropic.Good q9 true false q24) => @Iff.mp (q40 < q24) (¬Tropic.Good q9 true true q24) (Tropic.Op.ltNot q9 q84 q24) (@Iff.mp _ _ (@RTrop.lt _ _ q4) (@And.left _ _ (@target_size z qi1 qi2 p j)))
     (Tropic.Step.sign_cover _ _ q393)
   have q396 := Tropic.X.D.good q9 true q38 false q24 q130 (Tropic.X.NF.atom q9 q24) (Classical.byContradiction q395)
   have q397 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q396 q366) q368
   have q402 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                          (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                          (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27))))
                                          (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24)
     (Tropic.fork q9 19 (fun h => q32) fun h => q33))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h =>
     q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27 (fun h => q41) fun h => max (q41 - q35) 0)))) }) 24 q38 29 rfl rfl
   have q403 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                          (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                          (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27))))
                                          (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24)
     (Tropic.fork q9 19 (fun h => q32) fun h => q33))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h =>
     q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27 (fun h => q41) fun h => max (q41 - q35) 0)))) }) 20 q33 29 rfl rfl
   have q404 := Tropic.spot_intro q9 ({ base := 29, env := Tropic.fork q9 13 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 4
                                          (Tropic.fork q9 3 (fun h => q15) fun h => Tropic.Step.cost q9 q15) (Tropic.fork q9 5 (fun h => Ej 10) fun h => Tropic.Step.cost q9 (Ej 10)))) (Tropic.fork q9 9 (Tropic.fork q9 7 (fun h => Ej 50)
                                          (Tropic.fork q9 8 (fun h => q22) fun h => q23)) (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => Scale.v compileScale) fun h => q25) (Tropic.fork q9 12 (fun h => q26) fun h => q27))))
                                          (Tropic.fork q9 20 (Tropic.fork q9 16 (Tropic.fork q9 14 (fun h => q29) (Tropic.fork q9 15 (fun h => q30) fun h => q31)) (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q28) fun h => q24)
     (Tropic.fork q9 19 (fun h => q32) fun h => q33))) (Tropic.fork q9 24 (Tropic.fork q9 22 (Tropic.fork q9 21 (fun h => q34) fun h => q36) (Tropic.fork q9 23 (fun h => q35) fun h => q38)) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h =>
     q39) fun h => max (q40 - q41) 0) (Tropic.fork q9 27 (fun h => q41) fun h => max (q41 - q35) 0)))) }) 25 q39 29 rfl rfl
   have q420 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1000, 0, 0⟩) (⟨1, 0, 999⟩) (⟨1, 0, 0⟩) q128 rfl
   have q423 := fun (q418 : ¬Tropic.Cmp q9 q52 q24 q38) => have q419 := (Tropic.X.D.small q9 false q24 false q38 q367 q368 q418 :); have q421 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q419 q420)
     (Tropic.X.NF.atom q9 q24) :); (@Iff.mp (q40 < q24) (¬Tropic.Good q9 true true q24) (Tropic.Op.ltNot q9 q84 q24) (@Iff.mp _ _ (@RTrop.lt _ _ q4) (@And.left _ _ (@target_size z qi1 qi2 p j))) (Tropic.Step.of_zero q9 q24 true q421) :)
   have q427 := fun (q417 : ¬Tropic.Cmp q9 q52 q38 q24) => have q424 := (Tropic.X.D.small q9 false q38 false q24 q130 (Tropic.X.NF.atom q9 q24) q417 :); have q425 := (Tropic.X.D.donePos _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q424 q366) q368 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q423) q219 q425 :)
   have q428 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q423) q219
   have q429 := Tropic.Mag.weak _ _ _ _ _ _ q402 _ _ q240 (Classical.byContradiction q427) q428 (Tropic.Mag.twoMark q9 q14)
   have q460 := Tropic.Op.subRow q9 (max (q40 - q41) 0) (q40 - q41)
   have q461 := Tropic.X.NF.sub q9 q84 q41 (q40 - q41) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q303) q304 (Tropic.Op.subRow q9 q84 q41) rfl (Tropic.X.NF.atom q9 q41) q306
   have q462 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (max (q40 - q41) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q9))))
   have q463 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q316 q462
   have q464 := Tropic.X.NF.sub _ _ _ _ _ _ _ q460 (Tropic.X.NF.atom q9 (max (q40 - q41) 0)) q461 q463
   have q465 := Tropic.X.D.good _ true q41 false _ _ q464 (Tropic.Op.maxX q9 (q40 - q41) q84)
   have q467 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (max (q40 - q41) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q468 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (max (q40 - q41) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q469 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q303)
   have q470 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q468 q469
   have q481 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q35 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q303)
   have q483 := Tropic.X.D.good q9 true q25 false q24 q130 (Tropic.X.NF.atom q9 q24) (Classical.byContradiction q395)
   have q484 := Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q483 q129) q131
   have q485 := Tropic.Step.prod_sign q9 q25 q26 q27 rfl false false q484 (@Iff.mp _ _ (@RTrop.le _ _ _) h)
   have q486 := Tropic.X.D.good q9 true q32 false q27 q126 q135 q485
   have q487 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q301 q321
   have q488 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q316 q487 q323
   have q489 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q488 q318 q321
   have q490 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q32 q302) (Tropic.X.NF.atom q9 q32) q315 q489
   have q491 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q492 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q491 q301 q96
   have q493 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q316 q492 q96
   have q494 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q493 q318 q96
   have q496 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q497 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q301 q496
   have q498 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q304 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q499 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q497 q498
   have q500 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q304 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q32 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))) q305
   have q501 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q499 q500
   have q502 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q503 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q316 q502
   have q504 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q503 q318 q496
   have q506 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q510 := Tropic.Op.neg q9 q302
   have q512 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q491 q311 q96
   have q513 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q306 q512 q96
   have q514 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q513 q325 q96
   have q516 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q311 q496
   have q517 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q303) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q32
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q518 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q516 q517
   have q519 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q303) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q35
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q520 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q518 q519
   have q522 := Tropic.Op.subRow q9 (max (q41 - q35) 0) (q41 - q35)
   have q523 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q318 q469
   have q524 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q41 q35) (Tropic.X.NF.atom q9 q41) (Tropic.X.NF.atom q9 q35) q523
   have q525 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (max (q41 - q35) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q9))))
   have q526 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q306 q525
   have q527 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q526 q325 q525
   have q528 := Tropic.X.NF.sub _ _ _ _ _ _ _ q522 (Tropic.X.NF.atom q9 (max (q41 - q35) 0)) q524 q527
   have q529 := Tropic.X.D.good _ true q32 false _ _ q528 (@Tropic.Op.maxX q9 _ q84)
   have q531 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (max (q41 - q35) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q532 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q304
   have q533 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) (max (q41 - q35) 0) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q534 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q533 q532
   have q535 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q534 q310
   have q537 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q316 q502
   have q538 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q537 q318 q496
   have q545 := fun (q110 : Tropic.Promo q9 true q15 q32) => have q140 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q110) (Tropic.Step.cmp_z _ _ _ _ q51) :); have q299 := (fun (q136 : Tropic.Cmp q9 q52 q32 q27) =>
     have q142 := (fun (q139 : q40 = q26) => have q141 := (Tropic.Step.prod_right q9 q25 q26 q27 rfl (@Iff.mp _ _ (@Tropic.Op.eqZero q9 q26) q139) :); (Tropic.Step.cmp_link _ _ _ _ q136 q140 q141 :) :); have q143 := (Tropic.Op.impApp _ _
     (@Scale.R.gap z.G 0 (Slip.width x)) (Iff.mpr (Iff.refl (¬q40 = q26)) q142) :); have q145 := (fun (q137 : ¬Tropic.Cmp q9 q17 q11 q138) => @Iff.mp _ (¬¬Grow q17 1 q138) (@Iff.refl _) q143 (@Iff.mpr _ _ (@Iff.refl _) q137) :);
     have q203 := (fun (q201 : Tropic.Good q9 false false q26) => Tropic.Step.cmp_link _ _ _ _ q136 q140 (Tropic.Step.prod_right q9 q25 q26 q27 rfl q201) :); have q279 := (fun (q146 : Tropic.Promo q9 true q26 q33) => have q194 := (fun
     (q171 : ¬Tropic.Promo q9 true q33 q31) => have q179 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q9 q33 true q31 q173 q177 q171) q178 :); have q193 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q179 q189 q191)
     (Tropic.X.NF.atom q9 q33) q192 :); (Tropic.Step.promo_sign _ _ _ _ q146 q193 :) :); have q200 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q194) :); have q204 := (Tropic.Step.cmp_link _ q52 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q146) q203 :); have q208 := (Tropic.Mag.ofMul _ _ _ _ q205 _ _ q206 _ _ q207 (@Eq.refl (Hy ℝ) q31) (Tropic.Step.cmp_link _ q52 _ _ q200 q204) :); have q209 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q9 _ q14 _ (@Tropic.Mag.ofMul q9 _ q25 _ (@Tropic.spot_intro q9 _ 11 q25 29 rfl rfl) q26 _ (@Tropic.spot_intro q9 _ 12 q26 29 rfl rfl) q27 _ (@Tropic.spot_intro q9 _ 13 q27 29 (@Eq.refl (Hy ℝ) q27) rfl) (@Eq.refl
     (Hy ℝ) q27) (@Tropic.Step.cmp_link q9 q52 q32 q27 q136 q140))) _ (Tropic.Mag.ofUnit _ _ q14 _ q208) :); have q212 := (fun (q210 : Tropic.Good q9 false false q29) => Tropic.Step.cmp_link _ q52 _ _ q200 q204
     (Tropic.Step.prod_left q9 q29 q30 q31 rfl q210) :); have q242 := (Tropic.Mag.plus _ _ _ _ q241 _ (@Tropic.Mag.plus q9 _ q14 _ (@Tropic.Mag.weak q9 _ q14 q52 q15 _ q53 q32 _ (@Tropic.spot_intro q9 _ 19 q32 29 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q110) (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q9 q14)) _ (@Tropic.Mag.weak q9 _ q14 q52 q33 _ (@Tropic.spot_intro q9 _ 20 q33 29 rfl rfl) q31 _ q207 q200 q204 (Tropic.Mag.twoMark q9 q14))) :);
     have q247 := (fun (q195 : Tropic.Cmp q9 q52 q29 q28) => have q216 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 17 q28 29 rfl rfl) _ _ q46 (@Scale.small_mod _ _ qi4) (Tropic.Step.cmp_link _ _ _ _ q195 q212) q215 :);
     have q225 := (Tropic.Mag.plus _ _ _ _ q216 _ (Tropic.Mag.plus _ _ _ _ q220 _ q224) :); have q226 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q199 _ q209) _ q225 :); have q243 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q9 _ q14 q52 q29 _ q205 q28 _ (@Tropic.spot_intro q9 _ 17 q28 29 rfl rfl) q195 q212 (Tropic.Mag.twoMark q9 q14)) _ (@Tropic.Mag.plus q9 _ q14 _ (@Tropic.Mag.weak q9 _ q14 q52 q32 _
     (@Tropic.spot_intro q9 _ 19 q32 29 rfl rfl) q27 _ (@Tropic.spot_intro q9 _ 13 q27 29 (@Eq.refl (Hy ℝ) q27) rfl) q136 q140 (Tropic.Mag.twoMark q9 q14)) _ (@Tropic.Mag.weak q9 _ q14 q52 q26 _
     (@Tropic.spot_intro q9 _ 12 q26 29 rfl rfl) q33 _ (@Tropic.spot_intro q9 _ 20 q33 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q146) q203 (Tropic.Mag.twoMark q9 q14))) :); have q244 := (Tropic.Mag.plus _ _ _ _ q226 _
     (Tropic.Mag.plus _ _ _ _ q242 _ q243) :); have q245 := (Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q53 q51 q13 _ q244 (@Tropic.checked q9 _ _ 29 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q198 q245) :) :); have q249 := (Tropic.X.D.small q9 true q29 true q28 q248 (Tropic.X.NF.atom q9 q28) q247 :); have q266 := (fun (q170 : ¬Tropic.Promo q9 false q29 q34) =>
     have q259 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q249 q250) (Tropic.X.D.lack q9 q29 false q34 q251 q255 q170) q258 :); have q260 := (Tropic.X.D.doneNeg _ _ _ _ _ q259 (Tropic.X.NF.atom q9 q29) q252 :);
     have q264 := (Tropic.Step.prod_sign q9 q29 q30 q31 rfl true false q260 (Classical.byContradiction q263) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q194) q264 :) :); have q267 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q266) :); have q269 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q18 _ (@Tropic.Mag.ofMul q9 _ q25 _ q239 q26 _ (@Tropic.spot_intro q9 _ 12 q26 29 rfl rfl) q27 _ (@Tropic.spot_intro q9 _ 13 q27 29
     (@Eq.refl (Hy ℝ) q27) rfl) (@Eq.refl (Hy ℝ) q27) (@Tropic.Step.cmp_link q9 q52 q32 q27 q136 q140))) _ (@Tropic.Mag.ofUnit q9 _ q18 _ q208) :); have q273 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q268 _ q269) _
     (Tropic.Mag.plus _ _ _ _ q270 _ q272) :); have q274 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ q18 q52 q25 _ q239 q24 _ q240 (Classical.byContradiction q237) q238 (Tropic.Mag.twoMark q9 q18)) _ (@Tropic.Mag.plus q9 _ q18 _
     (@Tropic.Mag.weak q9 _ q18 q52 q15 _ q53 q32 _ (@Tropic.spot_intro q9 _ 19 q32 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q110) (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q9 q18)) _ (@Tropic.Mag.weak q9 _ q18 q52 q33 _
     (@Tropic.spot_intro q9 _ 20 q33 29 rfl rfl) q31 _ q207 q200 q204 (Tropic.Mag.twoMark q9 q18))) :); have q275 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ q18 q52 q29 _ q205 q34 _
     (@Tropic.spot_intro q9 _ 21 q34 29 rfl rfl) q267 q212 (Tropic.Mag.twoMark q9 q18)) _ (@Tropic.Mag.plus q9 _ q18 _ (@Tropic.Mag.weak q9 _ q18 q52 q32 _ (@Tropic.spot_intro q9 _ 19 q32 29 rfl rfl) q27 _ (@Tropic.spot_intro q9 _ 13 q27 29
     (@Eq.refl (Hy ℝ) q27) rfl) q136 q140 (Tropic.Mag.twoMark q9 q18)) _ (@Tropic.Mag.weak q9 _ q18 q52 q26 _ (@Tropic.spot_intro q9 _ 12 q26 29 rfl rfl) q33 _ (@Tropic.spot_intro q9 _ 20 q33 29 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q146) q203 (Tropic.Mag.twoMark q9 q18))) :); have q276 := (Tropic.Mag.plus _ _ _ _ q273 _ (Tropic.Mag.plus _ _ _ _ q274 _ q275) :); have q277 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q9 _ 21 q34 29 rfl rfl) _ _ q46 q169 (Tropic.Step.cmp_link _ q52 _ _ q267 q212) _ q276 (@Tropic.checked q9 _ _ 29 rfl (@Eq.refl Bool true)) :); have q278 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q69 q75) q277 :); (Tropic.Mag.finish _ _ q278 :) :); have q280 := (Tropic.X.D.lack q9 q26 true q33 q183 (Tropic.X.NF.atom q9 q33) q279 :); have q290 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q280 q187) q287 q289 :); have q292 := (Tropic.X.D.doneNeg _ _ _ _ _ q290 (Tropic.X.NF.atom q9 q26) q291 :); have q293 := (Tropic.X.D.good q9 true q138 true q26 (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q124) (Tropic.X.NF.atom q9 q26) q292 :); have q294 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q293 q285) (@Tropic.X.NF.sub q9 q84 q26 q138 _ _ _ (@Tropic.Op.subRow q9 q84 q26) rfl
     (Tropic.X.NF.atom q9 q26) q291) :); have q297 := (Tropic.Step.sign_zero _ _ q294 (Tropic.X.D.doneNeg _ _ _ _ _ q295 q296 q285) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q145) q13 q297 :) :);
     have q300 := (Tropic.X.D.small q9 true q32 true q27 q126 q135 q299 :); have q456 := (fun (q329 : Tropic.Promo q9 true q32 q35) => have q453 := (fun (q330 : Tropic.Cmp q9 q52 q15 q35) =>
     have q332 := (Tropic.Step.promo_intro _ _ _ _ q330 (Tropic.Step.promo_sign _ _ _ _ q329) :); have q334 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q332) (Tropic.Step.cmp_z _ _ _ _ q51) :);
     have q338 := (Tropic.Mag.weak _ _ _ q52 _ _ q53 _ _ q336 (Tropic.Step.promo_cmp _ _ _ _ q332) (Tropic.Step.cmp_z _ _ _ _ q51) q337 :); have q343 := (fun (q333 : Tropic.Cmp q9 q52 q35 q36) =>
     have q339 := (Tropic.Mag.weak _ _ _ _ _ _ q336 _ _ (@Tropic.spot_intro q9 _ 22 q36 29 rfl rfl) q333 q334 q337 :); have q340 := (Tropic.Mag.plus _ _ _ _ q335 _ (Tropic.Mag.plus _ _ _ _ q338 _ q339) :);
     have q341 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 22 q36 29 rfl rfl) _ _ q46 (@Iff.mp _ _ (@Iff.refl _) hi) (Tropic.Step.cmp_link _ _ _ _ q333 q334) _ q340 (@Tropic.checked q9 _ _ 29 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q120 q341) :) :); have q344 := (Tropic.X.D.small q9 true q35 true q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q36
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (Tropic.X.NF.atom q9 q36) q343 :); have q363 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q344 q345) q357 q362 :); have q392 := (fun
     (q331 : ¬Tropic.Promo q9 true q35 q39) => have q375 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q9 q35 true q39 q369 q373 q331) q374 :); have q390 := (Tropic.X.D.plus _ _ _ _ _ _ q363
     (Tropic.X.D.plus _ _ _ _ _ _ q375 q385 q387) q389 :); have q391 := (Tropic.X.D.doneNeg _ _ _ _ _ q390 (Tropic.X.NF.atom q9 q35) q318 :); (Tropic.Step.promo_sign _ _ _ _ q332 q391 :) :); have q401 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q392) :); have q405 := (Tropic.Mag.ofMul _ _ _ _ q402 _ _ q403 _ _ q404 (@Eq.refl (Hy ℝ) q39) (Tropic.Step.cmp_link _ q52 _ _ q401 q334) :); have q406 := (Tropic.Mag.plus _ _ _ _ q199 _
     (Tropic.Mag.ofUnit _ _ q14 _ q405) :); have q409 := (fun (q407 : Tropic.Good q9 false false q33) => Tropic.Step.cmp_link _ q52 _ _ q401 q334 (Tropic.Step.prod_right q9 q38 q33 q39 rfl q407) :);
     have q430 := (Tropic.Mag.plus _ _ _ _ q429 _ (@Tropic.Mag.weak q9 _ q14 q52 q15 _ q53 q35 _ q336 (Tropic.Step.promo_cmp _ _ _ _ q332) (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q9 q14)) :); have q448 := (fun
     (q398 : Tropic.Promo q9 true q33 q31) => have q410 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q398) q409 :); have q411 := (Tropic.Mag.ofMul _ _ _ _ q205 _ _ q206 _ _ q207 rfl q410 :); have q414 := (fun
     (q412 : Tropic.Good q9 false false q29) => Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q398) q409 (Tropic.Step.prod_left q9 q29 q30 q31 rfl q412) :); have q436 := (fun (q400 : Tropic.Cmp q9 q52 q29 q28) =>
     have q415 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 17 q28 29 rfl rfl) _ _ q46 (@Scale.small_mod _ _ qi4) (Tropic.Step.cmp_link _ _ _ _ q400 q414) q215 :); have q416 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q14 _ q411) _ (Tropic.Mag.plus _ _ _ _ q415 _ q220) :); have q431 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ q14 q52 q35 _ q336 q39 _ q404 q401 q334 (Tropic.Mag.twoMark q9 q14)) _
     (@Tropic.Mag.plus q9 _ q14 _ (@Tropic.Mag.weak q9 _ q14 q52 q33 _ q403 q31 _ q207 (Tropic.Step.promo_cmp _ _ _ _ q398) q409 (Tropic.Mag.twoMark q9 q14)) _ (@Tropic.Mag.weak q9 _ q14 q52 q29 _ q205 q28 _
     (@Tropic.spot_intro q9 _ 17 q28 29 rfl rfl) q400 q414 (Tropic.Mag.twoMark q9 q14))) :); have q432 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q224 _ q430) _ q431 :); have q433 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q406 _ q416) _ q432 :); have q434 := (Tropic.Mag.forceOut _ _ _ _ _ _ q46 _ _ q53 q51 q13 _ q433 (@Tropic.checked q9 _ _ 29 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q198 q434) :) :); have q437 := (Tropic.X.D.small q9 true q29 true q28 q248 (Tropic.X.NF.atom q9 q28) q436 :); have q441 := (fun (q399 : ¬Tropic.Promo q9 false q29 q34) =>
     have q438 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q437 q250) (Tropic.X.D.lack _ _ _ _ _ q255 q399) q258 :); have q439 := (Tropic.X.D.doneNeg _ _ _ _ _ q438 (Tropic.X.NF.atom q9 q29) q252 :);
     have q440 := (Tropic.Step.prod_sign q9 q29 q30 q31 rfl true false q439 (Classical.byContradiction q263) :); (Tropic.Step.promo_sign _ _ _ _ q398 q440 :) :); have q442 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q441) :); have q443 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ q18 q52 q35 _ q336 q39 _ q404 q401 q334 (Tropic.Mag.twoMark q9 q18)) _ (@Tropic.Mag.plus q9 _ q18 _
     (@Tropic.Mag.weak q9 _ q18 q52 q33 _ q403 q31 _ q207 (Tropic.Step.promo_cmp _ _ _ _ q398) q409 (Tropic.Mag.twoMark q9 q18)) _ (@Tropic.Mag.weak q9 _ q18 q52 q29 _ q205 q34 _ (@Tropic.spot_intro q9 _ 21 q34 29 rfl rfl) q442 q414
     (Tropic.Mag.twoMark q9 q18))) :); have q444 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 _ q18 _ (@Tropic.Mag.strong q9 _ q18 _ q11 _ q46 q15 _ q53 q51 q13) _ (@Tropic.Mag.plus q9 _ q18 _
     (@Tropic.Mag.weak q9 _ q18 q52 q38 _ q402 q24 _ q240 (Classical.byContradiction q427) q428 (Tropic.Mag.twoMark q9 q18)) _ (@Tropic.Mag.weak q9 _ q18 q52 q15 _ q53 q35 _ q336 (Tropic.Step.promo_cmp _ _ _ _ q332)
     (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q9 q18)))) _ q443 :); have q445 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 _ q18 _ (@Tropic.Mag.plus q9 _ q18 _ q268 _ (@Tropic.Mag.ofUnit q9 _ q18 _ q405)) _
     (@Tropic.Mag.plus q9 _ q18 _ (@Tropic.Mag.ofUnit q9 _ q18 _ q411) _ (@Tropic.Mag.plus q9 _ q18 _ q270 _ q271))) _ q444 :); have q446 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 21 q34 29 rfl rfl) _ _ q46 q169
     (Tropic.Step.cmp_link _ q52 _ _ q442 q414) _ q445 (@Tropic.checked q9 _ _ 29 rfl (@Eq.refl Bool true)) :); have q447 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q69 q75) q446 :); (Tropic.Mag.finish _ _ q447 :) :);
     have q449 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q9 q33 true q31 q173 q177 q448) q178 :); have q450 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q449 q189 q191) (Tropic.X.NF.atom q9 q33) q192 :);
     have q451 := (Tropic.Step.prod_sign q9 q38 q33 q39 rfl false true q397 q450 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q392) q451 :) :); have q454 := (Tropic.Step.cmp_link _ q52 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q329) q140 :); have q455 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 23 q35 29 rfl rfl) _ _ q53 q453 q454 _ (@Tropic.Mag.plus q9 _ q52 _ (@Tropic.Mag.weak q9 _ q52 q52 q15 _ q53 q32 _
     (@Tropic.spot_intro q9 _ 19 q32 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q110) (Tropic.Step.cmp_z _ _ _ _ q51) (@Tropic.Mag.rootMark q9 q52)) _ (@Tropic.Mag.weak q9 _ q52 q52 q32 _
     (@Tropic.spot_intro q9 _ 19 q32 29 rfl rfl) q35 _ q336 (Tropic.Step.promo_cmp _ _ _ _ q329) q140 (@Tropic.Mag.rootMark q9 q52))) (@Tropic.checked q9 _ _ 29 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q455 :) :);
     have q457 := (Tropic.X.D.lack q9 q32 true q35 q305 (Tropic.X.NF.atom q9 q35) q456 :); have q479 := (fun (q458 : Tropic.Promo q9 false q32 q41) => have q473 := (fun (q459 : ¬Tropic.Cmp q9 q52 q41 (max (q40 - q41) 0)) =>
     have q466 := (Tropic.X.D.small _ true _ true _ _ (Tropic.X.NF.atom q9 (max (q40 - q41) 0)) q459 :); have q471 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q466 q467) q465 q470 :);
     have q472 := (Tropic.X.D.donePos _ _ _ _ q471 (Tropic.X.NF.atom q9 q41) :); (Tropic.Step.promo_sign _ _ _ _ q458 q472 :) :); have q474 := (Tropic.Step.cmp_link _ q52 _ _ (Tropic.Step.promo_cmp _ _ _ _ q458) q140 :);
     have q475 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q473) q474 :); have q476 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 _ _ _ q335 _ (@Tropic.Mag.weak q9 _ _ q52 q15 _ q53 q32 _
     (@Tropic.spot_intro q9 _ 19 q32 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q110) (Tropic.Step.cmp_z _ _ _ _ q51) q337)) _ (@Tropic.Mag.plus q9 _ _ _ (@Tropic.Mag.weak q9 _ _ q52 q32 _ (@Tropic.spot_intro q9 _ 19 q32 29 rfl rfl) q41 _
     (@Tropic.spot_intro q9 _ 27 q41 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q458) q140 q337) _ (@Tropic.Mag.weak q9 _ _ q52 q41 _ (@Tropic.spot_intro q9 _ 27 q41 29 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 26 _ 29 rfl rfl)
     (Classical.byContradiction q473) q474 q337)) :); have q477 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 26 _ 29 rfl rfl) _ _ q46 (@Iff.mp _ _ (@Iff.refl _) lo) q475 _ q476 (@Tropic.checked q9 _ _ 29 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q120 q477) :) :); have q480 := (Tropic.X.D.lack q9 q32 false q41 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q303)
     (Tropic.X.NF.atom q9 q41) q479 :); have q482 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q457 q325) q480 q481 :); have q508 := (fun (q328 : ¬Tropic.Cmp q9 q52 q32 (Tropic.Op.sub q9 q32 q302)) =>
     have q495 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ true _ true _ _ q490 q328) q494 :); have q505 := (Tropic.X.D.plus _ _ _ _ _ _ q482 (Tropic.X.D.plus _ _ _ _ _ _ q486 q495 q501) q504 :);
     have q507 := (Tropic.X.D.doneNeg _ _ _ _ _ q505 (Tropic.X.NF.atom q9 q32) q506 :); (Tropic.Step.promo_sign _ _ _ _ q110 q507 :) :); have q509 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q508) q140 :);
     have q511 := (Tropic.Step.of_zero _ (Tropic.Op.sub q9 q32 q510) true (Tropic.Op.maxComp q9 q302 q510 q509) :); have q515 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q32 _ _ _ q327 q511) q514 :);
     have q521 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q300 q301) q515 q520 :); have q540 := (fun (q121 : ¬Tropic.Cmp q9 q52 q32 (max (q41 - q35) 0)) => have q530 := (Tropic.X.D.small _ true _ true _ _
     (Tropic.X.NF.atom q9 (max (q41 - q35) 0)) q121 :); have q536 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q530 q531) q529 q535 :); have q539 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q521 q536 q538)
     (Tropic.X.NF.atom q9 q32) q506 :); (Tropic.Step.promo_sign _ _ _ _ q110 q539 :) :); have q541 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q540) q140 :); have q542 := (Tropic.Mag.plus _ _ _ _ q335 _
     (@Tropic.Mag.plus q9 _ _ _ (@Tropic.Mag.weak q9 _ _ q52 q15 _ q53 q32 _ (@Tropic.spot_intro q9 _ 19 q32 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q110) (Tropic.Step.cmp_z _ _ _ _ q51) q337) _ (@Tropic.Mag.weak q9 _ _ q52 q32 _
     (@Tropic.spot_intro q9 _ 19 q32 29 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 28 _ 29 rfl rfl) (Classical.byContradiction q540) q140 q337)) :); have q543 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 28 _ 29 rfl rfl) _ _ q46
     (@Iff.mp _ _ (@Iff.refl _) (@Seat.Rated.mono z qi1 qi2 p _ r j _ _ a b (@Sector.le _ _ _ _ _))) q541 _ q542 (@Tropic.checked q9 _ _ 29 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q120 q543) :)
   have q546 := Tropic.X.D.lack q9 q15 true q32 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     (Tropic.X.NF.atom q9 q32) q545
   have q550 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q551 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q550 q321
   have q552 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q32 q21) (Tropic.X.NF.atom q9 q32) (Tropic.X.NF.atom q9 q21) q551
   have q554 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q555 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q550 q554
   have q556 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q15 q21) (Tropic.X.NF.atom q9 q15) (Tropic.X.NF.atom q9 q21) q555
   have q558 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q102 q550 q96
   have q559 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q560 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q32 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))))
   have q561 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q559 q550 q560
   have q563 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
   have q564 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q506 q563
   have q573 := fun (q1 : ¬|q6| ≤ tier z 7) => have q549 := (fun (q547 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q32 q21)) => q1 (@Iff.mpr _ _ (@RTrop.le _ _ _) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q32 q21)
     (@Tropic.Step.sign_cover q9 _ q547))) :); have q553 := (Tropic.X.D.good _ _ q15 _ _ _ q552 (Classical.byContradiction q549) :); have q568 := (fun (q81 : ¬Tropic.Promo q9 true q15 q22) => have q557 := (Tropic.X.D.lack q9 q15 true q22
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q21 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))) q556 q81 :); have q562 := (Tropic.X.D.plus _ _ _ _ _ _ q553
     (Tropic.X.D.negate _ _ _ _ _ q557 q558) q561 :); have q565 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q546 q491) q562 q564 :); have q566 := (Tropic.X.D.doneNeg _ _ _ _ _ q565 (Tropic.X.NF.atom q9 q15) q91 :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q109) q566 :) :); have q569 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q568) :); have q570 := (Tropic.Step.cmp_link _ q52 _ _ q569
     (Tropic.Step.cmp_z _ _ _ _ q51) :); have q571 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 8 q22 29 rfl rfl) _ _ q46 q80 q570 _ (@Tropic.Mag.plus q9 _ q18 _ (@Tropic.Mag.strong q9 _ q18 _ q11 _ q46 q15 _ q53 q51 q13) _
     (@Tropic.Mag.weak q9 _ q18 q52 q15 _ q53 q22 _ (@Tropic.spot_intro q9 _ 8 q22 29 rfl rfl) q569 (Tropic.Step.cmp_z _ _ _ _ q51) (Tropic.Mag.twoMark q9 q18))) (@Tropic.checked q9 _ _ 29 rfl (@Eq.refl Bool true)) :);
     have q572 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q69 q75) q571 :); (Tropic.Mag.finish _ _ q572 :)
   exact Classical.byContradiction q573)

omit [compileScale.Small I] in
private theorem quiet {U} (a : (p.deck I).Safe U) : (p.deck I).security U ≤ tier z 15 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qqi1 qqi2
   have qq2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 14 rfl)
   have qq3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let qq4 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := qq3 }
   let qq5 := Ej 0
   let qq6 := Tropic.Step.one qq4
   have qq7 := @Iff.mp _ (¬Tropic.Cmp qq4 qq5 (Ej 14) qq6) (@Iff.refl _) qq2
   have qq8 := Tropic.Step.cmp_link qq4 (Scale.v payScale) (Ej 14) qq6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq7)
   let qq9 := Tropic.Mag.join qq4 qq5 (Ej 14)
   let qq10 := Ej 15
   let qq11 := Tropic.Mag.join qq4 (Tropic.Mag.join qq4 qq9 qq10) (Scale.v z.G)
   have qq12 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark qq4 qq11)
   have qq13 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ qq12)
   let qq14 := Scale.R.val (Scale.res z.G qq10)
   let qq15 := qq10 - qq14
   let qq16 := Q 510000000
   let qq17 := Tropic.Step.cost qq4 qq16
   let qq18 := Tropic.Step.cost qq4 (Scale.v payScale)
   let qq19 := Scale.R.val (Seat.security (deck p I) U)
   let qq20 := Tropic.Op.sub qq4 qq19 qq14
   have qq21 := Tropic.spot_intro qq4 ({ base := 9, env := Tropic.fork qq4 5 (Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => Ej 14) fun h => Tropic.Step.cost qq4 (Ej 14))) (Tropic.fork qq4 3 (fun h => qq10)
                                           (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4 qq10) fun h => Ej 50))) (Tropic.fork qq4 8 (Tropic.fork qq4 6 (fun h => qq15) (Tropic.fork qq4 7 (fun h => qq17) fun h => qq16))
     (Tropic.fork qq4 10 (Tropic.fork qq4 9 (fun h => qq18) fun h => Scale.v payScale) (Tropic.fork qq4 11 (fun h => qq19) fun h => qq20))) }) 2 (Tropic.Step.cost qq4 (Ej 14)) 9 rfl rfl
   have qq22 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq21 qq13) _ (@Tropic.Mag.weak qq4 _ qq11 _ _ _ (@Tropic.spot_intro qq4 _ 1 _ 9 rfl rfl) _ _ qq21 (@Tropic.Step.cost_lb qq4 _) (Tropic.Step.cmp_z _ _ _ _ qq7)
     (@Tropic.Mag.twoMark qq4 qq11))
   have qq23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ _ _ (@Tropic.Mag.ofOne qq4 _ _ (@Tropic.spot_intro qq4 _ 0 qq6 9 rfl rfl))) _ qq22
   have qq24 := Tropic.spot_intro qq4 ({ base := 9, env := Tropic.fork qq4 5 (Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => Ej 14) fun h => Tropic.Step.cost qq4 (Ej 14))) (Tropic.fork qq4 3 (fun h => qq10)
                                           (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4 qq10) fun h => Ej 50))) (Tropic.fork qq4 8 (Tropic.fork qq4 6 (fun h => qq15) (Tropic.fork qq4 7 (fun h => qq17) fun h => qq16))
     (Tropic.fork qq4 10 (Tropic.fork qq4 9 (fun h => qq18) fun h => Scale.v payScale) (Tropic.fork qq4 11 (fun h => qq19) fun h => qq20))) }) 0 qq6 9 rfl rfl
   have qq25 := Tropic.spot_intro qq4 ({ base := 9, env := Tropic.fork qq4 5 (Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => Ej 14) fun h => Tropic.Step.cost qq4 (Ej 14))) (Tropic.fork qq4 3 (fun h => qq10)
                                           (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4 qq10) fun h => Ej 50))) (Tropic.fork qq4 8 (Tropic.fork qq4 6 (fun h => qq15) (Tropic.fork qq4 7 (fun h => qq17) fun h => qq16))
     (Tropic.fork qq4 10 (Tropic.fork qq4 9 (fun h => qq18) fun h => Scale.v payScale) (Tropic.fork qq4 11 (fun h => qq19) fun h => qq20))) }) 1 (Ej 14) 9 rfl rfl
   have qq26 := Tropic.checked qq4 ({ base := 9, env := Tropic.fork qq4 5 (Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => Ej 14) fun h => Tropic.Step.cost qq4 (Ej 14))) (Tropic.fork qq4 3 (fun h => qq10)
                                        (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4 qq10) fun h => Ej 50))) (Tropic.fork qq4 8 (Tropic.fork qq4 6 (fun h => qq15) (Tropic.fork qq4 7 (fun h => qq17) fun h => qq16)) (Tropic.fork qq4 10
     (Tropic.fork qq4 9 (fun h => qq18) fun h => Scale.v payScale) (Tropic.fork qq4 11 (fun h => qq19) fun h => qq20))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 1))))))) 9 rfl rfl
   have qq27 := Tropic.Mag.forceOut _ _ _ _ _ _ qq24 _ _ qq25 qq7 qq8 _ qq23 qq26
   have qq28 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 14) 15 rfl)
   have qq29 := @Iff.mp _ (¬Tropic.Cmp qq4 (Ej 14) qq10 qq6) (@Iff.refl _) qq28
   let qq30 := Tropic.Step.two qq4
   have qq31 := Tropic.spot_intro qq4 ({ base := 9, env := Tropic.fork qq4 5 (Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => Ej 14) fun h => Tropic.Step.cost qq4 (Ej 14))) (Tropic.fork qq4 3 (fun h => qq10)
                                           (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4 qq10) fun h => Ej 50))) (Tropic.fork qq4 8 (Tropic.fork qq4 6 (fun h => qq15) (Tropic.fork qq4 7 (fun h => qq17) fun h => qq16))
     (Tropic.fork qq4 10 (Tropic.fork qq4 9 (fun h => qq18) fun h => Scale.v payScale) (Tropic.fork qq4 11 (fun h => qq19) fun h => qq20))) }) 3 qq10 9 rfl rfl
   have qq32 := Tropic.spot_intro qq4 ({ base := 9, env := Tropic.fork qq4 5 (Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => Ej 14) fun h => Tropic.Step.cost qq4 (Ej 14))) (Tropic.fork qq4 3 (fun h => qq10)
                                           (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4 qq10) fun h => Ej 50))) (Tropic.fork qq4 8 (Tropic.fork qq4 6 (fun h => qq15) (Tropic.fork qq4 7 (fun h => qq17) fun h => qq16))
     (Tropic.fork qq4 10 (Tropic.fork qq4 9 (fun h => qq18) fun h => Scale.v payScale) (Tropic.fork qq4 11 (fun h => qq19) fun h => qq20))) }) 4 (Tropic.Step.cost qq4 qq10) 9 rfl rfl
   have qq33 := Tropic.Mag.weak _ _ _ qq30 _ _ qq31 _ _ qq32 (Tropic.Step.cost_lb qq4 qq10) (Tropic.Step.cmp_z _ _ _ _ qq29) (Tropic.Mag.twoMark qq4 qq11)
   have qq34 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq4 _ qq11 qq10 _ (@Tropic.spot_intro qq4 _ 4 _ 9 rfl rfl) (@Tropic.Mag.rightMark qq4 qq11 qq9 qq10 qq12)) _ qq33
   have qq35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ qq11 _ (@Tropic.Mag.ofOne qq4 _ _ qq24)) _ qq34
   have qq36 := Tropic.checked qq4 ({ base := 9, env := Tropic.fork qq4 5 (Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => Ej 14) fun h => Tropic.Step.cost qq4 (Ej 14))) (Tropic.fork qq4 3 (fun h => qq10)
                                        (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4 qq10) fun h => Ej 50))) (Tropic.fork qq4 8 (Tropic.fork qq4 6 (fun h => qq15) (Tropic.fork qq4 7 (fun h => qq17) fun h => qq16)) (Tropic.fork qq4 10
     (Tropic.fork qq4 9 (fun h => qq18) fun h => Scale.v payScale) (Tropic.fork qq4 11 (fun h => qq19) fun h => qq20))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 3))))))) 9 rfl rfl
   have qq37 := Tropic.Mag.forceOut _ _ _ _ _ _ qq24 _ _ qq31 qq29 qq8 _ qq35 qq36
   have qq38 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 15) 50 rfl)
   have qq39 := @Iff.mp _ (¬Tropic.Cmp qq4 qq10 (Ej 50) qq6) (@Iff.refl _) qq38
   have qq40 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 5 _ 9 rfl rfl) _ _ qq24 (@high_size _ qqi1) (Tropic.Step.cmp_z _ _ _ _ qq39) (@Tropic.Mag.rightMark qq4 qq11 _ _ (Tropic.Mag.rootMark qq4 qq11))
   have qq41 := Tropic.spot_intro qq4 ({ base := 9, env := Tropic.fork qq4 5 (Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => Ej 14) fun h => Tropic.Step.cost qq4 (Ej 14))) (Tropic.fork qq4 3 (fun h => qq10)
                                           (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4 qq10) fun h => Ej 50))) (Tropic.fork qq4 8 (Tropic.fork qq4 6 (fun h => qq15) (Tropic.fork qq4 7 (fun h => qq17) fun h => qq16))
     (Tropic.fork qq4 10 (Tropic.fork qq4 9 (fun h => qq18) fun h => Scale.v payScale) (Tropic.fork qq4 11 (fun h => qq19) fun h => qq20))) }) 5 (Ej 50) 9 rfl rfl
   have qq42 := Tropic.checked qq4 ({ base := 9, env := Tropic.fork qq4 5 (Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => Ej 14) fun h => Tropic.Step.cost qq4 (Ej 14))) (Tropic.fork qq4 3 (fun h => qq10)
                                        (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4 qq10) fun h => Ej 50))) (Tropic.fork qq4 8 (Tropic.fork qq4 6 (fun h => qq15) (Tropic.fork qq4 7 (fun h => qq17) fun h => qq16)) (Tropic.fork qq4 10
     (Tropic.fork qq4 9 (fun h => qq18) fun h => Scale.v payScale) (Tropic.fork qq4 11 (fun h => qq19) fun h => qq20))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) 9 rfl rfl
   have qq43 := Tropic.Mag.forceOut _ _ _ _ _ _ qq24 _ _ qq41 qq39 qq8 _ qq40 qq42
   have qq44 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ qq27 qq37) qq43
   have qq47 := fun (qq45 : ¬Tropic.Cmp qq4 (Scale.v z.G) qq10 qq6) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut qq4 qq11 _ _ qq44 (@Tropic.Mag.forceOut qq4 _ qq11 _ qq6 _ qq24 qq10 _ qq31 qq45 qq8 _ qq35 qq36))
   have qq48 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G qq10) (Classical.byContradiction qq47)
   have qq49 := @Iff.mp _ (¬Tropic.Cmp qq4 (Scale.v z.G) qq6 qq15) (@Iff.refl _) qq48
   have qq53 := @RTrop.le z.G (Seat.security (deck p I) U) (tier z 15)
   have qq55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked qq4 _ qq9 _ _ qq21 (@Tropic.Mag.rightMark qq4 qq9 qq5 _ (@Tropic.Mag.rootMark qq4 qq9))) _ (@Tropic.Mag.weak qq4 _ qq9 qq30 _ _ qq25 _ _ qq21 (@Tropic.Step.cost_lb qq4 _)
     (Tropic.Step.cmp_z _ _ _ _ qq7) (@Tropic.Mag.twoMark qq4 qq9))
   have qq56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ qq9 _ (@Tropic.Mag.ofOne qq4 _ _ qq24)) _ qq55
   have qq57 := Tropic.Mag.forceOut _ _ _ _ _ _ qq24 _ _ qq25 qq7 qq8 _ qq56 qq26
   have qq64 := fun (qq62 : Tropic.Good qq4 false false qq18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq62)
   have qq70 := fun (qq61 : Tropic.Cmp qq4 qq30 qq18 qq6) => have qq65 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 9 qq18 9 rfl rfl) _ _ qq24 qq61 qq64 (Tropic.Mag.twoMark qq4 qq5) :); have qq66 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit qq4 _ qq5 _ (@Tropic.Mag.negUnit qq4 _ _ (@Tropic.Mag.ofOne qq4 _ _ qq24))) _ qq65 :); have qq67 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq4 _ 9 qq18 9 rfl rfl) _ qq66
     (@Tropic.checked qq4 _ _ 9 rfl rfl) :); have qq68 := (Tropic.Mag.weak _ _ _ _ _ _ qq25 _ _ qq24 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ qq7) qq67 :);
     have qq69 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq24 _ _ qq25 qq7 qq8 _ qq68 (@Tropic.checked qq4 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ qq69 :)
   have qq71 := Tropic.spot_intro qq4 ({ base := 9, env := Tropic.fork qq4 5 (Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => Ej 14) fun h => Tropic.Step.cost qq4 (Ej 14))) (Tropic.fork qq4 3 (fun h => qq10)
                                           (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4 qq10) fun h => Ej 50))) (Tropic.fork qq4 8 (Tropic.fork qq4 6 (fun h => qq15) (Tropic.fork qq4 7 (fun h => qq17) fun h => qq16))
     (Tropic.fork qq4 10 (Tropic.fork qq4 9 (fun h => qq18) fun h => Scale.v payScale) (Tropic.fork qq4 11 (fun h => qq19) fun h => qq20))) }) 9 qq18 9 rfl rfl
   have qq72 := Tropic.spot_intro qq4 ({ base := 9, env := Tropic.fork qq4 5 (Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => Ej 14) fun h => Tropic.Step.cost qq4 (Ej 14))) (Tropic.fork qq4 3 (fun h => qq10)
                                           (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4 qq10) fun h => Ej 50))) (Tropic.fork qq4 8 (Tropic.fork qq4 6 (fun h => qq15) (Tropic.fork qq4 7 (fun h => qq17) fun h => qq16))
     (Tropic.fork qq4 10 (Tropic.fork qq4 9 (fun h => qq18) fun h => Scale.v payScale) (Tropic.fork qq4 11 (fun h => qq19) fun h => qq20))) }) 10 (Scale.v payScale) 9 rfl rfl
   have qq73 := Tropic.Mag.weak _ _ _ qq30 _ _ qq71 _ _ qq72 (Tropic.Step.cost_ub _ _ qq70) qq64 (Tropic.Mag.twoMark qq4 qq9)
   have qq74 := Tropic.Mag.plus _ _ _ _ qq73 _ (@Tropic.Mag.weak qq4 _ qq9 _ _ _ qq72 qq6 _ qq24 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link qq4 qq30 qq18 _ (Tropic.Step.cost_ub _ _ qq70) qq64) (@Tropic.Mag.rightMark qq4 qq9 qq5 _
     (@Tropic.Mag.rootMark qq4 qq9)))
   have qq75 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ qq9 _ (@Tropic.Mag.negUnit qq4 _ _ (@Tropic.Mag.ofOne qq4 _ _ qq24))) _ qq74
   have qq76 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro qq4 _ 9 qq18 9 rfl rfl) _ qq75 (@Tropic.checked qq4 _ _ 9 rfl rfl)
   let qq83 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4)))
   have qq85 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq4) qq83
   let qq86 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq14 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))
   have qq87 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) qq86 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq88 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq87 qq85
   have qq89 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq4 qq19 qq14) (Tropic.X.NF.atom qq4 qq19) (Tropic.X.NF.atom qq4 qq14) qq88
   have qq90 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup qq4))
   have qq91 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq92 := @Cash.Proof.both _ (Tropic.X.NF.setup qq4) _ _ _ _ _ _ _ qq87 qq91 qq90
   have qq98 := fun (qq94 : Tropic.Cmp qq4 qq30 qq10 qq15) => have qq95 := (Tropic.Step.cmp_link _ _ _ _ qq94 (Tropic.Step.cmp_z _ _ _ _ qq29) :); have qq96 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro qq4 _ 6 qq15 9 rfl rfl) _ _ qq24 qq49 qq95 _ (@Tropic.Mag.plus qq4 _ qq11 _ (@Tropic.Mag.strong qq4 _ qq11 _ qq6 _ qq24 qq10 _ qq31 qq29 qq8) _ (@Tropic.Mag.weak qq4 _ qq11 qq30 qq10 _ qq31 qq15 _
     (@Tropic.spot_intro qq4 _ 6 qq15 9 rfl rfl) qq94 (Tropic.Step.cmp_z _ _ _ _ qq29) (Tropic.Mag.twoMark qq4 qq11))) (@Tropic.checked qq4 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq44 qq96) :)
   let qq99 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨0, 1, 0⟩) qq86) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup qq4) qq10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
   have qq100 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
   have qq101 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq87 qq100
   have qq102 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq4 qq10 qq14) (Tropic.X.NF.atom qq4 qq10) (Tropic.X.NF.atom qq4 qq14) qq101
   have qq103 := Tropic.X.D.small qq4 false qq10 false qq15 qq99 qq102 qq98
   have qq104 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) qq86 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq105 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
   have qq106 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq10 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4)))))
   have qq107 := @Cash.Proof.both _ (Tropic.X.NF.setup qq4) _ _ _ _ _ _ _ qq104 qq105 qq106
   have qq108 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
   have qq109 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq91 qq108
   have qq120 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) qq86)
   have qq122 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq19 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq123 := @Cash.Proof.both _ (Tropic.X.NF.setup qq4) _ _ _ _ _ _ _ qq104 qq122 qq90
   have qq129 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq130 := @Cash.Proof.both _ (Tropic.X.NF.setup qq4) _ _ _ _ _ _ _ qq87 qq129 qq90
   have qq132 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
   have qq133 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq87 qq132
   have qq135 := @Iff.mp _ (Tropic.Good qq4 false false (Tropic.Op.sub qq4 qq5 qq16)) (Tropic.Op.eqSub qq4 qq5 qq16) (And.left (And.right (Ej_trigger 0)))
   have qq136 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq137 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
   have qq138 := @Cash.Proof.left0 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq136 qq137
   have qq139 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq4 qq5 qq16) (Tropic.X.NF.atom qq4 qq5) (Tropic.X.NF.atom qq4 qq16) qq138
   have qq140 := Tropic.X.D.good _ _ qq16 _ _ _ qq139 (Tropic.Step.of_zero _ _ false qq135)
   have qq141 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have qq142 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
   have qq143 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq141 qq142
   have qq144 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow qq4 qq5 qq10) (Tropic.X.NF.atom qq4 qq5) (Tropic.X.NF.atom qq4 qq10) qq143
   have qq145 := @Iff.mp _ (Tropic.Good qq4 true true (Tropic.Op.sub qq4 qq5 qq10)) (Tropic.Op.leSub qq4 qq5 qq10) (@And.left _ _ (@Ej_trigger _))
   have qq146 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq5 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have qq147 := @Cash.Proof.both _ (Tropic.X.NF.setup qq4) _ _ _ _ _ _ _ qq146 qq141 qq90
   have qq148 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ qq16 _ _ _ qq144 qq145) qq147
   have qq149 := @Cash.Proof.right0 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq146 qq100
   have qq150 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
   have qq151 := @Cash.Proof.left1 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq149 qq150
   have qq152 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup qq4) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup qq4) qq16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup qq4))))
   have qq153 := @Cash.Proof.right1 _ (Tropic.X.NF.setup qq4) _ _ _ _ _ qq141 qq152
   have qq161 := fun (qq159 : Tropic.Good qq4 false false qq16) => @Iff.mp (0 < qq16) (¬Tropic.Good qq4 true true qq16) (Tropic.Op.ltNot qq4 (Tropic.Step.zero qq4) qq16) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero qq4 qq16 true qq159)
   have qq162 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ qq11 _ (@Tropic.Mag.negUnit qq4 _ _ (@Tropic.Mag.ofOne qq4 _ _ qq24))) _ (@Tropic.Mag.scaleLB qq4 _ qq11 qq16 _ (@Tropic.spot_intro qq4 _ 7 qq17 9 rfl rfl))
   have qq166 := fun (qq164 : Tropic.Good qq4 false false qq17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true qq164)
   have qq170 := Tropic.spot_intro qq4 ({ base := 9, env := Tropic.fork qq4 5 (Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => Ej 14) fun h => Tropic.Step.cost qq4 (Ej 14))) (Tropic.fork qq4 3 (fun h =>
                                            qq10) (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4 qq10) fun h => Ej 50))) (Tropic.fork qq4 8 (Tropic.fork qq4 6 (fun h => qq15) (Tropic.fork qq4 7 (fun h => qq17) fun h => qq16))
     (Tropic.fork qq4 10 (Tropic.fork qq4 9 (fun h => qq18) fun h => Scale.v payScale) (Tropic.fork qq4 11 (fun h => qq19) fun h => qq20))) }) 7 qq17 9 rfl rfl
   have qq173 := Tropic.spot_intro qq4 ({ base := 9, env := Tropic.fork qq4 5 (Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => Ej 14) fun h => Tropic.Step.cost qq4 (Ej 14))) (Tropic.fork qq4 3 (fun h =>
                                            qq10) (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4 qq10) fun h => Ej 50))) (Tropic.fork qq4 8 (Tropic.fork qq4 6 (fun h => qq15) (Tropic.fork qq4 7 (fun h => qq17) fun h => qq16))
     (Tropic.fork qq4 10 (Tropic.fork qq4 9 (fun h => qq18) fun h => Scale.v payScale) (Tropic.fork qq4 11 (fun h => qq19) fun h => qq20))) }) 8 qq16 9 rfl rfl
   have qq174 := @Iff.mp _ (¬Tropic.Cmp qq4 qq30 qq16 qq6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have qq175 := Tropic.checked qq4 ({ base := 9, env := Tropic.fork qq4 5 (Tropic.fork qq4 2 (Tropic.fork qq4 0 (fun h => qq6) (Tropic.fork qq4 1 (fun h => Ej 14) fun h => Tropic.Step.cost qq4 (Ej 14))) (Tropic.fork qq4 3 (fun h => qq10)
                                         (Tropic.fork qq4 4 (fun h => Tropic.Step.cost qq4 qq10) fun h => Ej 50))) (Tropic.fork qq4 8 (Tropic.fork qq4 6 (fun h => qq15) (Tropic.fork qq4 7 (fun h => qq17) fun h => qq16)) (Tropic.fork qq4 10
     (Tropic.fork qq4 9 (fun h => qq18) fun h => Scale.v payScale) (Tropic.fork qq4 11 (fun h => qq19) fun h => qq20))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 8)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 7)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9 8))))))) 9 rfl rfl
   have qq177 := fun (qq163 : Tropic.Cmp qq4 qq30 qq17 qq6) => have qq167 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 7 qq17 9 rfl rfl) _ _ qq24 qq163 qq166 (Tropic.Mag.rootMark qq4 qq30) :);
     have qq168 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ qq30 _ (@Tropic.Mag.negUnit qq4 _ _ (@Tropic.Mag.ofOne qq4 _ _ qq24))) _ qq167 :); have qq169 := (Tropic.Mag.forceMark _ _ _ _ _
     (@Tropic.spot_intro qq4 _ 7 qq17 9 rfl rfl) _ qq168 (@Tropic.checked qq4 _ _ 9 rfl rfl) :); have qq171 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ qq170 qq169) _ (@Tropic.Mag.weak qq4 _ qq30 qq30 qq16 _
     (@Tropic.spot_intro qq4 _ 8 qq16 9 rfl rfl) qq17 _ qq170 (@Tropic.Step.cost_lb qq4 qq16) qq161 (Tropic.Mag.rootMark qq4 qq30)) :); have qq172 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit qq4 _ qq30 _
     (@Tropic.Mag.ofOne qq4 _ _ qq24)) _ qq171 :); have qq176 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq24 _ _ qq173 qq174 qq8 _ qq172 qq175 :); (Tropic.Mag.finish _ _ qq176 :)
   have qq178 := Tropic.Mag.weak _ _ _ qq30 _ _ qq170 _ _ qq173 (Tropic.Step.cost_ub _ _ qq177) qq166 (Tropic.Mag.twoMark qq4 qq11)
   have qq182 := fun (qq1 : ¬Seat.security (deck p I) U ≤ tier z 15) => have qq60 := (fun (qq58 : Tropic.Good qq4 false false qq20) => have qq59 := (@Iff.mpr (qq19 ≤ Scale.R.val (tier z 15)) (Tropic.Good qq4 true true qq20)
     (Tropic.Op.leSub qq4 qq19 qq14) (Tropic.Step.of_zero _ _ true qq58) :); (qq1 (Iff.mpr qq53 qq59) :) :); have qq117 := (fun (qq54 : Tropic.Cmp qq4 qq30 qq20 qq19) => have qq77 := (Tropic.Mag.weak _ _ _ _ _ _
     (@Tropic.spot_intro qq4 _ 11 qq19 9 rfl rfl) _ _ qq24 a (Tropic.Step.cmp_link _ _ _ _ qq54 qq60) qq76 :); have qq82 := (fun (qq79 : Tropic.Cmp qq4 qq30 qq10 qq19) =>
     have qq80 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq24 _ _ qq31 qq29 qq8 _ (@Tropic.Mag.plus qq4 _ qq9 _ qq77 _ (@Tropic.Mag.weak qq4 _ qq9 qq30 qq10 _ qq31 qq19 _ (@Tropic.spot_intro qq4 _ 11 qq19 9 rfl rfl) qq79
     (Tropic.Step.cmp_z _ _ _ _ qq29) (Tropic.Mag.twoMark qq4 qq9))) (@Tropic.checked qq4 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq57 qq80) :) :); have qq84 := (Tropic.X.D.small qq4 false qq10 false qq19 qq83
     (Tropic.X.NF.atom qq4 qq19) qq82 :); have qq112 := (fun (qq78 : ¬Tropic.Cmp qq4 qq30 qq10 qq20) => have qq93 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.small _ false _ true _ _ qq89 qq78) qq92 :);
     have qq110 := (Tropic.X.D.plus _ _ _ _ _ _ qq84 (Tropic.X.D.plus _ _ _ _ _ _ qq93 qq103 qq107) qq109 :); have qq111 := (Tropic.X.D.donePos _ _ _ _ qq110 (Tropic.X.NF.atom qq4 qq10) :); (Tropic.Step.cmp_z _ _ _ _ qq29 qq111 :) :);
     have qq113 := (Tropic.Mag.weak _ _ _ _ _ _ qq31 _ _ (@Tropic.spot_intro qq4 _ 12 qq20 9 rfl rfl) (Classical.byContradiction qq112) (Tropic.Step.cmp_z _ _ _ _ qq29) (Tropic.Mag.twoMark qq4 qq9) :);
     have qq114 := (Tropic.Mag.plus _ _ _ _ qq113 _ (@Tropic.Mag.weak qq4 _ qq9 qq30 qq20 _ (@Tropic.spot_intro qq4 _ 12 qq20 9 rfl rfl) qq19 _ (@Tropic.spot_intro qq4 _ 11 qq19 9 rfl rfl) qq54 qq60 (Tropic.Mag.twoMark qq4 qq9)) :);
     have qq115 := (Tropic.Mag.forceOut _ _ _ _ _ _ qq24 _ _ qq31 qq29 qq8 _ (Tropic.Mag.plus _ _ _ _ qq77 _ qq114) (@Tropic.checked qq4 _ _ 9 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq57 qq115) :) :);
     have qq118 := (Tropic.X.D.small qq4 true qq20 true qq19 qq83 (Tropic.X.NF.atom qq4 qq19) qq117 :); have qq125 := (fun (qq52 : Tropic.Good qq4 true false qq14) => have qq119 := (Tropic.X.D.good _ _ qq20 _ _ (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) qq86) (Tropic.X.NF.atom qq4 qq14) qq52 :); have qq121 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ qq118 qq91) qq119 qq120 :); have qq124 := (@Iff.mpr (qq19 ≤ Scale.R.val (tier z 15))
     (Tropic.Good qq4 true true qq20) (Tropic.Op.leSub qq4 qq19 qq14) (Tropic.X.D.doneNeg _ _ _ _ _ qq121 qq89 qq123) :); (qq1 (Iff.mpr qq53 qq124) :) :); have qq127 := (fun (qq51 : Tropic.Promo qq4 true qq16 qq14) =>
     Tropic.Step.promo_sign _ _ _ _ qq51 (Tropic.Step.sign_cover _ _ qq125) :); have qq128 := (Tropic.X.D.lack qq4 qq16 true qq14 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup qq4) (⟨1, 0, 0⟩) qq86) (Tropic.X.NF.atom qq4 qq14) qq127 :);
     have qq157 := (fun (qq50 : ¬Tropic.Promo qq4 true qq16 qq15) => have qq131 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ qq102 qq50) qq130 :); have qq134 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ qq128 qq104) qq131 qq133 :); have qq154 := (Tropic.X.D.plus _ _ _ _ _ _ qq134 (Tropic.X.D.plus _ _ _ _ _ _ qq140 qq148 qq151) qq153 :); have qq155 := (Tropic.X.D.doneNeg _ _ _ _ _ qq154
     (Tropic.X.NF.atom qq4 qq16) qq136 :); (@Iff.mp (0 < qq16) (¬Tropic.Good qq4 true true qq16) (Tropic.Op.ltNot qq4 (Tropic.Step.zero qq4) qq16) (@And.left _ _ (@Q_large _)) qq155 :) :); have qq158 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction qq157) :); have qq179 := (Tropic.Mag.plus _ _ _ _ qq178 _ (@Tropic.Mag.weak qq4 _ qq11 qq30 qq16 _ qq173 qq15 _ (@Tropic.spot_intro qq4 _ 6 qq15 9 rfl rfl) qq158 qq161 (Tropic.Mag.twoMark qq4 qq11)) :);
     have qq180 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro qq4 _ 6 qq15 9 rfl rfl) _ _ qq24 qq49 (Tropic.Step.cmp_link _ qq30 _ _ qq158 qq161) _ (Tropic.Mag.plus _ _ _ _ qq162 _ qq179) (@Tropic.checked qq4 _ _ 9 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ qq44 qq180) :)
   exact Classical.byContradiction qq182)

set_option maxHeartbeats 4000000 in
/-- Single-menu slip with nonpositive loss. In particular pay on this menu
  is very negative (`sales_eq`, aggregate price control, width bound). -/
theorem yields (g : d.Delivery t) : ∃ y : p.Slip t Pad, Legal y ∧ loss d y ≤ 0 := by
  obtain ⟨J,i,j,s,u,lu,a,b,c,pen,width,h⟩ := g
  let x : p.Slip t J := ⟨s,u⟩
  have l : Legal x := by unfold x; exact fun I => plot_sigma_mk (α := fun i => Sector (pow p.V J)) (T := Space.hom (internalSpace Dyn) m.C.zoneSpace) (γ := fun i s => NSA.Obj.El t.N → Obj.Sub (Sector.obj s)) (y := fun i => u)
                           (legal_auto s I) (lu I)
  change _ ≤ x.width at width
  change d.D (p.deck J) x.1.hi - d.D (p.deck J) x.1.lo ≤ 2 * x.width at h
  have e : sales d x + tier z 11 ≤ 0 := by
    rw [sales_eq]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     have q2 := Input.instLightGMarks z
     let q3 := Menu.D d (deck p J) x.fst.hi - Menu.D d (deck p J) x.fst.lo
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 4)
     let q5 := q3 - 6 * Slip.width x
     let q6 := q5 * Menu.denom d
     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
     let q10 := Ej 7
     let q11 := Scale.R.val (Scale.res z.G q10)
     let q12 := Tropic.Op.inv q9 q11
     let q13 := Scale.R.val (Slip.width x)
     let q16 := Q 510000000
     let q17 := Tropic.Step.zero q9
     let q18 := Ej 0
     have q19 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 q18 q16)) (Tropic.Op.eqSub q9 q18 q16) (And.left (And.right (Ej_trigger 5)))
     have q20 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q21 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q22 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q20 q21
     have q23 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q18 q16) (Tropic.X.NF.atom q9 q18) (Tropic.X.NF.atom q9 q16) q22
     have q24 := Tropic.X.D.good _ _ q16 _ _ _ q23 (Tropic.Step.of_zero _ _ false q19)
     have q25 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q26 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q27 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q25 q26
     have q28 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q18 q10) (Tropic.X.NF.atom q9 q18) (Tropic.X.NF.atom q9 q10) q27
     have q29 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q18 q10)) (Tropic.Op.leSub q9 q18 q10) (@And.left _ _ (@Ej_trigger _))
     have q30 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q18 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q31 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q9))
     have q32 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q25 q30 q31
     have q33 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q28 q29) q32
     have q34 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q35 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q30 q34
     have q36 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q37 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q35 q36
     have q38 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q40 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q25 q34
     have q44 := fun (q15 : ¬Tropic.Promo q9 true q16 q10) => have q39 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q9 q16 _ q10 _ (Tropic.X.NF.atom q9 q10) q15) q38 :); have q41 := (Tropic.X.D.plus _ _ _ _ _ _ q39
       (Tropic.X.D.plus _ _ _ _ _ _ q24 q33 q37) q40 :); have q42 := (Tropic.X.D.doneNeg _ _ _ _ _ q41 (Tropic.X.NF.atom q9 q16) q20 :);
       (@Iff.mp (0 < q16) (¬Tropic.Good q9 true true q16) (Tropic.Op.ltNot q9 q17 q16) (@And.left _ _ (@Q_large _)) q42 :)
     let q46 := q10 - q11
     have q47 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 5 rfl)
     let q48 := Tropic.Step.one q9
     have q49 := @Iff.mp _ (¬Tropic.Cmp q9 q18 (Ej 5) q48) (@Iff.refl _) q47
     have q50 := Tropic.Step.cmp_link q9 (Scale.v compileScale) (Ej 5) q48 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q49)
     let q51 := Ej 11
     let q52 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q18 (Ej 5)) q10) q51
     let q53 := Ej 19
     let q54 := Scale.v z.G
     let q55 := Tropic.Mag.join q9 (Tropic.Mag.join q9 q52 q53) q54
     have q56 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q55)
     have q57 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q56)
     have q58 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q57)
     let q59 := Tropic.Step.cost q9 (Scale.v compileScale)
     let q60 := Scale.R.val q3 - Scale.R.val (6 * Slip.width x)
     let q61 := Scale.R.val (Menu.denom d)
     let q62 := Scale.R.val q5 * q61
     let q63 := Scale.R.val (Scale.res z.G q53)
     let q64 := Tropic.Op.inv q9 q63
     let q65 := q61 / Scale.R.val (tier z 19)
     let q66 := q53 - q63
     let q67 := Scale.R.val (Scale.res z.G q51)
     let q68 := q51 - q67
     have q69 := Tropic.spot_intro q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                           (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                           Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) 2 (Tropic.Step.cost q9 (Ej 5)) 33 rfl rfl
     have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q69 q58) _ (@Tropic.Mag.weak q9 _ q55 _ _ _ (@Tropic.spot_intro q9 _ 1 _ 33 rfl rfl) _ _ q69 (@Tropic.Step.cost_lb q9 _) (Tropic.Step.cmp_z _ _ _ _ q49)
       (@Tropic.Mag.twoMark q9 q55))
     have q71 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 0 q48 33 rfl rfl))) _ q70
     have q72 := Tropic.spot_intro q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                           (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                           Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) 0 q48 33 rfl rfl
     have q73 := Tropic.spot_intro q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                           (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                           Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) 1 (Ej 5) 33 rfl rfl
     have q74 := Tropic.checked q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                        (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                        Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => Scale.v compileScale)
       (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19 (fun h => q64) fun h =>
       q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 1))))))) 33 rfl rfl
     have q75 := Tropic.Mag.forceOut _ _ _ _ _ _ q72 _ _ q73 q49 q50 _ q71 q74
     have q76 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 5) 7 rfl)
     have q77 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 5) q10 q48) (@Iff.refl _) q76
     let q78 := Tropic.Step.two q9
     have q79 := Tropic.spot_intro q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                           (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                           Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) 3 q10 33 rfl rfl
     have q80 := Tropic.spot_intro q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                           (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                           Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) 4 (Tropic.Step.cost q9 q10) 33 rfl rfl
     have q81 := Tropic.Mag.weak _ _ _ q78 _ _ q79 _ _ q80 (Tropic.Step.cost_lb q9 q10) (Tropic.Step.cmp_z _ _ _ _ q77) (Tropic.Mag.twoMark q9 q55)
     have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ q55 q10 _ (@Tropic.spot_intro q9 _ 4 _ 33 rfl rfl) (@Tropic.Mag.rightMark q9 q55 _ q10 q57)) _ q81
     have q83 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q55 _ (@Tropic.Mag.ofOne q9 _ _ q72)) _ q82
     have q84 := Tropic.checked q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                        (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                        Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => Scale.v compileScale)
       (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19 (fun h => q64) fun h =>
       q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 3))))))) 33 rfl rfl
     have q85 := Tropic.Mag.forceOut _ _ _ _ _ _ q72 _ _ q79 q77 q50 _ q83 q84
     have q86 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 7) 11 rfl)
     have q87 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q51 q48) (@Iff.refl _) q86
     have q88 := Tropic.spot_intro q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                           (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                           Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) 5 q51 33 rfl rfl
     have q89 := Tropic.spot_intro q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                           (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                           Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) 6 (Tropic.Step.cost q9 q51) 33 rfl rfl
     have q90 := Tropic.Mag.weak _ _ _ q78 _ _ q88 _ _ q89 (Tropic.Step.cost_lb q9 q51) (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.twoMark q9 q55)
     have q91 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ q55 q51 _ (@Tropic.spot_intro q9 _ 6 _ 33 rfl rfl) (@Tropic.Mag.rightMark q9 q55 _ q51 (Tropic.Mag.leftMark _ _ _ _ q56))) _ q90
     have q92 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q55 _ (@Tropic.Mag.ofOne q9 _ _ q72)) _ q91
     have q93 := Tropic.checked q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                        (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                        Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h => Scale.v compileScale)
       (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19 (fun h => q64) fun h =>
       q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 0))))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 5))))))) 33 rfl rfl
     have q94 := Tropic.Mag.forceOut _ _ _ _ _ _ q72 _ _ q88 q87 q50 _ q92 q93
     have q95 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q75 q85) q94
     have q96 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 11) 19 rfl)
     have q97 := @Iff.mp _ (¬Tropic.Cmp q9 q51 q53 q48) (@Iff.refl _) q96
     have q98 := Tropic.spot_intro q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                           (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                           Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) 7 q53 33 rfl rfl
     have q99 := Tropic.spot_intro q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                           (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                           Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) 8 (Tropic.Step.cost q9 q53) 33 rfl rfl
     have q100 := Tropic.Mag.weak _ _ _ q78 _ _ q98 _ _ q99 (Tropic.Step.cost_lb q9 q53) (Tropic.Step.cmp_z _ _ _ _ q97) (Tropic.Mag.twoMark q9 q55)
     have q101 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ q55 q53 _ (@Tropic.spot_intro q9 _ 8 _ 33 rfl rfl) (@Tropic.Mag.rightMark q9 q55 q52 q53 q56)) _ q100
     have q102 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q55 _ (@Tropic.Mag.ofOne q9 _ _ q72)) _ q101
     have q103 := Tropic.checked q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                         (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                         Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 8)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 7))))))) 33 rfl rfl
     have q104 := Tropic.Mag.forceOut _ _ _ _ _ _ q72 _ _ q98 q97 q50 _ q102 q103
     have q105 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 19) 50 rfl)
     have q106 := @Iff.mp _ (¬Tropic.Cmp q9 q53 (Ej 50) q48) (@Iff.refl _) q105
     have q107 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 9 _ 33 rfl rfl) _ _ q72 (@high_size _ qi1) (Tropic.Step.cmp_z _ _ _ _ q106) (@Tropic.Mag.rightMark q9 q55 _ q54 (Tropic.Mag.rootMark q9 q55))
     have q108 := Tropic.spot_intro q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                            (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                            Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) 9 (Ej 50) 33 rfl rfl
     have q109 := Tropic.checked q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                         (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                         Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))) 33 rfl rfl
     have q110 := Tropic.Mag.forceOut _ _ _ _ _ _ q72 _ _ q108 q106 q50 _ q107 q109
     have q111 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q95 q104) q110
     have q114 := fun (q112 : ¬Tropic.Cmp q9 q54 q10 q48) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q9 q55 _ q54 q111 (@Tropic.Mag.forceOut q9 _ q55 q54 q48 _ q72 q10 _ q79 q112 q50 _ q83 q84))
     have q115 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q10) (Classical.byContradiction q114)
     have q116 := @Iff.mp _ (¬Tropic.Cmp q9 q54 q48 q46) (@Iff.refl _) q115
     have q120 := fun (q45 : Tropic.Promo q9 true q10 q46) => have q117 := (Tropic.Step.cmp_link _ q78 _ _ (Tropic.Step.promo_cmp _ _ _ _ q45) (Tropic.Step.cmp_z _ _ _ _ q77) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q9 _ 10 q46 33 rfl rfl) _ _ q72 q116 q117 _ (@Tropic.Mag.plus q9 _ q55 _ (@Tropic.Mag.strong q9 _ q55 _ q48 _ q72 q10 _ q79 q77 q50) _ (@Tropic.Mag.weak q9 _ q55 q78 q10 _ q79 q46 _
       (@Tropic.spot_intro q9 _ 10 q46 33 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q45) (Tropic.Step.cmp_z _ _ _ _ q77) (Tropic.Mag.twoMark q9 q55))) (@Tropic.checked q9 _ _ 33 rfl rfl) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q111 q118) :)
     let q121 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q122 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q123 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q124 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q122 q123
     have q125 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q10 q11) (Tropic.X.NF.atom q9 q10) (Tropic.X.NF.atom q9 q11) q124
     have q126 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q38 q122 q31
     have q127 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q9 q10 true q46 q121 q125 q120) q126
     have q129 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q130 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q10 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q131 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q122 q130
     have q135 := fun (q14 : ¬Tropic.Promo q9 true q10 q11) => have q128 := (Tropic.X.D.lack q9 q10 true q11 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q11 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (Tropic.X.NF.atom q9 q11) q14 :); have q132 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q128 q129) q127 q131 :); have q133 := (Tropic.X.D.doneNeg _ _ _ _ _ q132
       (Tropic.X.NF.atom q9 q10) q25 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q44) q133 :)
     have q136 := Tropic.Op.subRow q9 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 7))) q13
     have q137 := Tropic.Op.scaleMul _ _ _ (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 7))) _ _ (Tropic.Op.divRow q9 q48 q11) (Tropic.Op.oneRow q9)
     have q138 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
     have q139 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q138 (@Eq.refl Bool true)
     have q140 := Tropic.X.NF.scale q9 q12 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val (tier z 7))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩)
       (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q12
       (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) 0 1 0 0 (@Eq.refl Bool true) q137 (Tropic.X.NF.atom q9 q12) q139
     let q141 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
     have q142 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q141 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q143 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q144 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q142 q143
     have q145 := Tropic.X.NF.sub _ _ _ _ _ _ _ q136 q140 (Tropic.X.NF.atom q9 q13) q144
     have q146 := @Iff.mp (Scale.R.val (1 / tier z 7) ≤ q13) (@Tropic.Good q9 true true (@Tropic.Op.sub q9 (@HDiv.hDiv (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 1) (Scale.R.val
       (tier z 7))) q13)) (@Tropic.Op.leSub q9 _ q13) (@Iff.mp _ _ (@RTrop.le _ _ _) width)
     have q147 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q148 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q147 q142 q31
     have q149 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q12 _ _ _ q145 q146) q148
     have q150 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q141 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q152 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q153 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q142 q152
     have q154 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q12 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q158 := fun (q7 : ¬Tropic.Promo q9 true q12 q13) => have q151 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q9 q12 _ q13 _ (Tropic.X.NF.atom q9 q13) q7) q150 :); have q155 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q151 q149 q153) (Tropic.X.NF.atom q9 q12) q154 :); have q156 := (Iff.mp (Tropic.Step.inv_good q9 q11 q12 rfl true true) q155 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q135) q156 :)
     let q159 := Scale.R.val (Menu.D d (deck p J) x.fst.hi)
     let q160 := Scale.R.val (Menu.D d (deck p J) x.fst.lo)
     let q161 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q160 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
     let q162 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q159 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
     let q163 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q161 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q162 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 6, 0⟩) q141))
     have q164 := Tropic.Op.subRow q9 (q159 - q160) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 6) q13)
     have q165 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q162
     have q166 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q160 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q167 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q166 q165
     have q168 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q159 q160) (Tropic.X.NF.atom q9 q159) (Tropic.X.NF.atom q9 q160) q167
     have q169 := Tropic.Op.scaleMul q9 6 q13 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 6) q13) 1 6 rfl (Tropic.Op.castRow q9 6)
     have q170 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q141
     have q171 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨6, 0, 0⟩) (⟨1, 0, 0⟩) (⟨6, 0, 0⟩) q170 rfl
     have q172 := Tropic.X.NF.scale q9 q13 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 6) q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q141) (@Cash.Proof.leaf
       (Hy ℝ) (Tropic.X.NF.setup q9) (⟨6, 0, 0⟩) q141) 0 6 5 0 rfl q169 (Tropic.X.NF.atom q9 q13) q171
     have q173 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q161 q162
     have q174 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q141 (⟨0, 6, 0⟩) (⟨6, 0, 0⟩) rfl
     have q175 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q162
     have q176 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q174 q175
     have q177 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q176 q173
     have q178 := Tropic.X.NF.sub q9 (q159 - q160) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 6) q13) q60 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q161 q162) (@Cash.Proof.leaf
       (Hy ℝ) (Tropic.X.NF.setup q9) (⟨6, 0, 0⟩) q141) q163 q164 q168 q172 q177
     have q182 := fun (q180 : ¬Tropic.Cmp q9 q54 q51 q48) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q9 q55 _ q54 q111 (@Tropic.Mag.forceOut q9 _ q55 q54 q48 _ q72 q51 _ q88 q180 q50 _ q92 q93))
     have q183 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q51) (Classical.byContradiction q182)
     have q184 := @Iff.mp _ (¬Tropic.Cmp q9 q54 q48 q68) (@Iff.refl _) q183
     have q186 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q158)
     have q191 := fun (q188 : ¬Tropic.Cmp q9 q78 q10 q11) => have q189 := (Tropic.X.D.doneNeg _ _ _ _ _ (@Tropic.X.D.plus q9 _ q10 _ _ _ (@Tropic.X.D.negate q9 _ q10 _ _ (@Tropic.X.D.small q9 _ q10 _ q11 _
       (Tropic.X.NF.atom q9 q11) q188) q129) q127 q131) (Tropic.X.NF.atom q9 q10) q25 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q44) q189 :)
     have q193 := fun (q187 : Tropic.Good q9 false false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q191) (Tropic.Step.cmp_z _ _ _ _ q77) (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q11 q12 rfl _ _) q187)
     have q196 := Iff.mp (@RTrop.lt z.G 0 (Menu.denom d)) (@And.left _ _ (@Menu.denom_size z qi1 m p d))
     have q198 := fun (q195 : Tropic.Good q9 false false q61) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q61) (¬Tropic.Good q9 true true q61) (Tropic.Op.ltNot q9 q17 q61) q196 (Tropic.Step.of_zero q9 q61 true q195)
     let q199 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q61 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
     have q200 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) q199
     have q201 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q159 _ _ _ 1 q200
     have q202 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q201 rfl
     have q203 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q13 _ _ _ 1 q200
     have q204 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 6, 0⟩) (⟨1, 0, 0⟩) (⟨0, 6, 0⟩) q203 rfl
     have q205 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q159 (nat_lit 1) q199)) (@Cash.Proof.leaf (Hy ℝ)
       (Tropic.X.NF.setup q9) (⟨0, 6, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 (nat_lit 1) q199))
     have q206 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q202 q204 q205
     have q207 := @Cash.Proof.preL _ (Tropic.X.NF.setup q9) q160 _ _ _ 1 q200
     have q208 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) q207 rfl
     let q209 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q160 (nat_lit 1) q199)
     let q210 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 6, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q13 (nat_lit 1) q199)) (@Cash.Proof.leaf (Hy ℝ)
       (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q159 (nat_lit 1) q199))
     have q211 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q209 q210
     have q212 := @Cash.Proof.mulL _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q208 q206 q211
     let q213 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q210 q209
     have q214 := Tropic.X.NF.mul q9 q60 q61 q62 q163 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q199) q213 rfl q178 (Tropic.X.NF.atom q9 q61) q212
     let q215 := Scale.R.val q6 + Scale.R.val (tier z 11)
     let q216 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q67 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))
     let q217 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q216
     let q218 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q217 q210) q209
     have q219 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q9) q210 q217
     have q220 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q217 q210) q209
     have q221 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q219 q220
     have q222 := Tropic.X.NF.add q9 q62 q67 q215 q213 q217 q218 (@Eq.refl (Hy ℝ) q215) q214 (Tropic.X.NF.atom q9 q67) q221
     have q228 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q52 _ q10 (@Tropic.Mag.leftMark q9 q52 _ q51 (@Tropic.Mag.rootMark q9 q52)))
     have q229 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q69 q228) _ (@Tropic.Mag.weak q9 _ q52 q78 _ _ q73 _ _ q69 (@Tropic.Step.cost_lb q9 _) (Tropic.Step.cmp_z _ _ _ _ q49) (@Tropic.Mag.twoMark q9 q52))
     have q230 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q52 _ (@Tropic.Mag.ofOne q9 _ _ q72)) _ q229
     have q231 := Tropic.Mag.forceOut _ _ _ _ _ _ q72 _ _ q73 q49 q50 _ q230 q74
     have q232 := Tropic.Mag.marked _ _ _ _ _ q80 (@Tropic.Mag.rightMark q9 q52 _ q10 (@Tropic.Mag.leftMark q9 q52 _ q51 (@Tropic.Mag.rootMark q9 q52)))
     have q233 := Tropic.Mag.plus _ _ _ _ q232 _ (@Tropic.Mag.weak q9 _ q52 q78 q10 _ q79 _ _ q80 (Tropic.Step.cost_lb q9 q10) (Tropic.Step.cmp_z _ _ _ _ q77) (@Tropic.Mag.twoMark q9 q52))
     have q234 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q52 _ (@Tropic.Mag.ofOne q9 _ _ q72)) _ q233
     have q235 := Tropic.Mag.forceOut _ _ _ _ _ _ q72 _ _ q79 q77 q50 _ q234 q84
     have q236 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 _ q52 q51 _ q89 (@Tropic.Mag.rightMark q9 q52 _ q51 (@Tropic.Mag.rootMark q9 q52))) _ (@Tropic.Mag.weak q9 _ q52 q78 q51 _ q88 _ _ q89 (Tropic.Step.cost_lb q9 q51)
       (Tropic.Step.cmp_z _ _ _ _ q87) (@Tropic.Mag.twoMark q9 q52))
     have q237 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q52 _ (@Tropic.Mag.ofOne q9 _ _ q72)) _ q236
     have q238 := Tropic.Mag.forceOut _ _ _ _ _ _ q72 _ _ q88 q87 q50 _ q237 q93
     have q239 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q231 q235) q238
     have q240 := Tropic.spot_intro q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                            (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                            Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) 13 q60 33 rfl rfl
     have q241 := Tropic.spot_intro q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                            (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                            Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) 14 q61 33 rfl rfl
     have q242 := Tropic.spot_intro q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                            (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                            Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) 15 q62 33 rfl rfl
     have q248 := Iff.mp (@RTrop.lt z.G 0 (Menu.denom d / tier z 19)) (@And.left _ _ (@And.right _ _ (@Menu.denom_size z qi1 m p d)))
     have q251 := fun (q249 : ¬Tropic.Good q9 true false q61) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q61) (¬Tropic.Good q9 true true q61) (Tropic.Op.ltNot q9 q17 q61) q196 (Tropic.Step.sign_cover _ _ q249)
     let q253 := Scale.R.val (Menu.denom d / tier z 19)
     have q255 := fun (q247 : Tropic.Good q9 false false q63) => have q252 := (Tropic.Step.prod_sign q9 q61 q64 q65 (Tropic.Op.divRow q9 q61 q63) false true (Classical.byContradiction q251) (@Iff.mpr _ _
       (@Tropic.Step.inv_good q9 q63 q64 rfl _ _) (@Tropic.Step.of_zero q9 q63 _ q247)) :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q253) (¬Tropic.Good q9 true true q65) (Tropic.Op.ltNot q9 q17 q65) q248 q252 :)
     have q256 := Tropic.spot_intro q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                            (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                            Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) 18 q63 33 rfl rfl
     have q257 := Tropic.spot_intro q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                            (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                            Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) 19 q64 33 rfl rfl
     have q258 := Tropic.Mag.ofInv _ _ _ _ q256 _ _ q257 (@Eq.refl (Hy ℝ) q64) q255
     have q259 := Tropic.Mag.ofUnit _ _ q52 _ (Tropic.Mag.negUnit _ _ _ q258)
     have q265 := fun (q260 : Tropic.Good q9 false false q64) => have q261 := (Tropic.Step.of_zero q9 q63 true (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q63 q64 (@Eq.refl (Hy ℝ) q64) _ _) q260) :); have q262 := (Iff.mpr
       (Tropic.Step.inv_good q9 q63 q64 rfl true true) q261 :); have q263 := (Tropic.Step.prod_sign q9 q61 q64 q65 (Tropic.Op.divRow q9 q61 q63) false true (Classical.byContradiction q251) q262 :);
       (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 0) q253) (¬Tropic.Good q9 true true q65) (Tropic.Op.ltNot q9 q17 q65) q248 q263 :)
     have q266 := Tropic.Step.prod_nz q9 q61 q64 q65 (Tropic.Op.divRow q9 q61 q63) q198 q265
     have q267 := Tropic.Mag.ofMul _ _ _ _ q241 _ _ q257 _ _ (@Tropic.spot_intro q9 _ 20 q65 33 rfl rfl) (Tropic.Op.divRow q9 q61 q63) q266
     have q268 := Tropic.Mag.plus _ _ _ _ q259 _ (Tropic.Mag.ofUnit _ _ q52 _ q267)
     have q270 := And.right (@And.right _ _ (@And.right _ _ (@Menu.denom_size z qi1 m p d)))
     have q272 := fun (q269 : ¬Tropic.Cmp q9 (Scale.v compileScale) q48 q65) => @Iff.mp _ (¬¬Grow (Scale.v compileScale) 1 q253) (@Iff.refl _) q270 (@Iff.mpr _ _ (@Iff.refl _) q269)
     have q276 := fun (q274 : Tropic.Good q9 false false q59) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q274)
     have q282 := fun (q273 : Tropic.Cmp q9 q78 q59 q48) => have q277 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 11 q59 33 rfl rfl) _ _ q72 q273 q276 (Tropic.Mag.twoMark q9 q18) :); have q278 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q9 _ q18 _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q72))) _ q277 :); have q279 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q9 _ 11 q59 33 rfl rfl) _ q278 (@Tropic.checked q9 _ _ 33 rfl
       (@Eq.refl Bool true)) :); have q280 := (Tropic.Mag.weak _ _ _ _ _ _ q73 _ _ q72 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q49) q279 :); have q281 := (Tropic.Mag.forceOut _ _ _ _ _ _ q72 _ _ q73 q49 q50 _ q280
       (@Tropic.checked q9 _ _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ q281 :)
     have q283 := Tropic.spot_intro q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                            (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                            Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) 11 q59 33 rfl rfl
     have q284 := Tropic.spot_intro q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                            (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53) fun h =>
                                            Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) 12 (Scale.v compileScale) 33 rfl rfl
     have q285 := Tropic.Mag.weak _ _ _ q78 _ _ q283 _ _ q284 (Tropic.Step.cost_ub _ _ q282) q276 (Tropic.Mag.twoMark q9 q52)
     have q286 := Tropic.Mag.plus _ _ _ _ q285 _ (@Tropic.Mag.weak q9 _ q52 _ _ _ q284 q48 _ q72 (@And.left _ _ (@EjS_cmp _)) (@Tropic.Step.cmp_link q9 q78 q59 _ (Tropic.Step.cost_ub _ _ q282) q276) q228)
     have q287 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q52 _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q72))) _ q286
     have q288 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q9 _ 11 q59 33 rfl rfl) _ q287 (@Tropic.checked q9 _ _ 33 rfl (@Eq.refl Bool true))
     have q289 := Tropic.Mag.weak _ _ _ _ _ _ q72 _ _ (@Tropic.spot_intro q9 _ 20 q65 33 rfl rfl) (Classical.byContradiction q272) q50 q288
     have q290 := Tropic.Mag.plus _ _ _ _ q289 _ (@Tropic.Mag.marked q9 _ q52 q51 _ q89 (@Tropic.Mag.rightMark q9 q52 _ q51 (@Tropic.Mag.rootMark q9 q52)))
     have q292 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 _ q52 _ (@Tropic.Mag.weak q9 _ q52 q78 q51 _ q88 _ _ q89 (Tropic.Step.cost_lb q9 q51) (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.twoMark q9 q52)) _ q232) _
       (@Tropic.Mag.plus q9 _ q52 _ (@Tropic.Mag.weak q9 _ q52 q78 q10 _ q79 _ _ q80 (Tropic.Step.cost_lb q9 q10) (Tropic.Step.cmp_z _ _ _ _ q77) (Tropic.Mag.twoMark q9 q52)) _ (@Tropic.Mag.weak q9 _ q52 q78 q12 _
       (@Tropic.spot_intro q9 _ 17 q12 33 rfl rfl) q13 _ (@Tropic.spot_intro q9 _ 21 q13 33 rfl rfl) q186 q193 (Tropic.Mag.twoMark q9 q52)))
     have q297 := fun (q295 : ¬Tropic.Cmp q9 q54 q53 q48) => Tropic.Mag.finish _ _ (@Tropic.Mag.joinOut q9 q55 _ q54 q111 (@Tropic.Mag.forceOut q9 _ q55 q54 q48 _ q72 q53 _ q98 q295 q50 _ q102 q103))
     have q298 := Tropic.Op.impApp _ _ (@Scale.res_approx z.G q53) (Classical.byContradiction q297)
     have q299 := @Iff.mp _ (¬Tropic.Cmp q9 q54 q48 q66) (@Iff.refl _) q298
     have q303 := fun (q294 : Tropic.Cmp q9 q78 q53 q66) => have q300 := (Tropic.Step.cmp_link _ _ _ _ q294 (Tropic.Step.cmp_z _ _ _ _ q97) :); have q301 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q9 _ 22 q66 33 rfl rfl) _ _ q72 q299 q300 _ (@Tropic.Mag.plus q9 _ q55 _ (@Tropic.Mag.strong q9 _ q55 q51 q48 _ q72 q53 _ q98 q97 q50) _ (@Tropic.Mag.weak q9 _ q55 q78 q53 _ q98 q66 _
       (@Tropic.spot_intro q9 _ 22 q66 33 rfl rfl) q294 (Tropic.Step.cmp_z _ _ _ _ q97) (Tropic.Mag.twoMark q9 q55))) (@Tropic.checked q9 _ _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q111 q301) :)
     have q304 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q63 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q305 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q306 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q304 q305
     have q307 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q53 q63) (Tropic.X.NF.atom q9 q53) (Tropic.X.NF.atom q9 q63) q306
     have q308 := Tropic.X.D.small q9 false q53 false q66 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q53 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q63 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))) q307 q303
     have q310 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q63 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q311 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q310 q305
     have q313 := fun (q293 : ¬Tropic.Cmp q9 q78 q53 q63) => have q309 := (Tropic.X.D.small q9 false q53 false q63 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q63 (nat_lit 1)
       (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))) (Tropic.X.NF.atom q9 q63) q293 :); have q312 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q309 q308 q311) (Tropic.X.NF.atom q9 q53) :);
       (Tropic.Step.cmp_z _ _ _ _ q97 q312 :)
     have q314 := Tropic.Mag.weak _ _ _ _ _ _ q98 _ _ q256 (Classical.byContradiction q313) (Tropic.Step.cmp_z _ _ _ _ q97) (Tropic.Mag.twoMark q9 q52)
     have q317 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q191) (Tropic.Step.cmp_z _ _ _ _ q77)
     have q320 := Tropic.X.G.upper q9 (XRTrop.residue z.G) q62 (XRTrop.val z.G q6) (@Eq.refl Bool true)
     have q321 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q9 q55)
     have q323 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q55 _ (Tropic.Mag.negUnit _ _ _ q258)) _ (@Tropic.Mag.ofUnit q9 _ q55 _ q267)
     have q325 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ q55 q78 q59 _ q283 _ _ q284 (Tropic.Step.cost_ub _ _ q282) q276 (Tropic.Mag.twoMark q9 q55)) _ (@Tropic.Mag.weak q9 _ q55 _ _ _ q284 q48 _ q72 (@And.left _ _ (@EjS_cmp _))
       (@Tropic.Step.cmp_link q9 q78 q59 _ (Tropic.Step.cost_ub _ _ q282) q276) q58)
     have q326 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q55 _ (@Tropic.Mag.negUnit q9 _ _ (@Tropic.Mag.ofOne q9 _ _ q72))) _ q325
     have q327 := Tropic.Mag.forceMark _ _ _ _ _ q283 _ q326 (@Tropic.checked q9 _ _ 33 rfl (@Eq.refl Bool true))
     have q328 := Tropic.Mag.weak _ _ _ _ _ _ q72 _ _ (@Tropic.spot_intro q9 _ 20 q65 33 rfl rfl) (Classical.byContradiction q272) q50 q327
     have q329 := Tropic.Mag.plus _ _ _ _ q328 _ (@Tropic.Mag.plus q9 _ q55 _ (@Tropic.Mag.strong q9 _ q55 q51 q48 _ q72 q53 _ q98 q97 q50) _ (@Tropic.Mag.weak q9 _ q55 q78 q12 _ (@Tropic.spot_intro q9 _ 17 q12 33 rfl rfl) q13 _
       (@Tropic.spot_intro q9 _ 21 q13 33 rfl rfl) q186 q193 (Tropic.Mag.twoMark q9 q55)))
     have q336 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q11 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
     have q337 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q25 q336
     let q348 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q51 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
     have q350 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q51 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q351 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q216 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q352 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q9) q348
     have q353 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q351 q352
     have q354 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q9 q51 q67) (Tropic.X.NF.atom q9 q51) (Tropic.X.NF.atom q9 q67) q353
     have q356 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q51 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
     have q357 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q216)
     have q358 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q356 q357
     have q360 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) q210 q209
     have q361 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q216 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
     have q362 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) q210
     have q363 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q361 q362
     have q364 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q363 q360
     have q372 := Tropic.Mag.plus _ _ _ _ q323 _ (@Tropic.Mag.plus q9 _ q55 _ q328 _ (@Tropic.Mag.marked q9 _ q55 q10 _ q80 (@Tropic.Mag.rightMark q9 q55 _ q10 q57)))
     have q374 := Tropic.Mag.plus _ _ _ _ q81 _ (@Tropic.Mag.plus q9 _ q55 _ (@Tropic.Mag.strong q9 _ q55 q51 q48 _ q72 q53 _ q98 q97 q50) _ (@Tropic.Mag.weak q9 _ q55 q78 q12 _ (@Tropic.spot_intro q9 _ 17 q12 33 rfl rfl) q13 _
       (@Tropic.spot_intro q9 _ 21 q13 33 rfl rfl) q186 q193 (Tropic.Mag.twoMark q9 q55)))
     have q380 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q160 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
     have q381 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 3⟩) (⟨0, 1, 0⟩) (⟨0, 1, 3⟩) q380 (@Eq.refl Bool true)
     have q382 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 3⟩) (⟨0, 6, 0⟩) (⟨0, 3, 1⟩) q170 rfl
     have q383 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q159 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9)))
     have q384 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨1, 0, 3⟩) (⟨1, 0, 0⟩) (⟨1, 0, 3⟩) q383 (@Eq.refl Bool true)
     have q385 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q159 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 3, 1⟩) q141)
     have q386 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q384 q382 q385
     have q387 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q160 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q159 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 3, 1⟩) q141))
     have q388 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q381 q386 q387
     have q390 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q391 := Tropic.Op.subRow q9 (q159 - q160) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q13)
     have q392 := Tropic.Op.scaleMul q9 2 q13 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q13) 1 2 rfl (Tropic.Op.castRow q9 2)
     have q393 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q170 rfl
     have q394 := Tropic.X.NF.scale q9 q13 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val z.G 2) q13) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) q141) (@Cash.Proof.leaf
       (Hy ℝ) (Tropic.X.NF.setup q9) (⟨2, 0, 0⟩) q141) 0 2 1 0 rfl q392 (Tropic.X.NF.atom q9 q13) q393
     have q395 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q141 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
     have q396 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q395 q175
     have q397 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q9) _ _ _ _ _ q396 q173
     have q398 := Tropic.X.NF.sub _ _ _ _ _ _ _ q391 q168 q394 q397
     have q399 := @Iff.mp (Scale.R.val q3 ≤ Scale.R.val (2 * Slip.width x)) (@Tropic.Good q9 true true (@Tropic.Op.sub q9 (q159 - q160) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
       (@Scale.R.val z.G 2) q13))) (@Tropic.Op.leSub q9 _ _) (@Iff.mp _ _ (@RTrop.le _ q3 _) h)
     have q400 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 3⟩) (⟨0, 1, 0⟩) (⟨1, 0, 3⟩) q380 rfl
     have q401 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 3⟩) (⟨0, 2, 0⟩) (⟨1, 0, 1⟩) q170 rfl
     have q402 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q9) _ _ _ (⟨0, 1, 3⟩) (⟨1, 0, 0⟩) (⟨0, 1, 3⟩) q383 rfl
     have q403 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q159 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 1⟩) q141)
     have q404 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q402 q401 q403
     have q405 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q160 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 3⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q159 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))))
       (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 1⟩) q141))
     have q406 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ q400 q404 q405
     have q407 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ _ q13 _ _ _ q398 q399) q406
     have q408 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q160 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨0, 1, 3⟩) (⟨1, 0, 3⟩) rfl
     have q409 := @Cash.Proof.aLeaf (Hy ℝ) (Tropic.X.NF.setup q9) q141 (⟨0, 3, 1⟩) (⟨1, 0, 1⟩) (⟨0, 1, 0⟩) rfl
     have q410 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q159 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q9))) (⟨1, 0, 3⟩) (⟨0, 1, 3⟩) rfl
     have q411 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q9) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q141)
     have q412 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q410 q409 q411
     have q413 := @Cash.Proof.both _ (Tropic.X.NF.setup q9) _ _ _ _ _ _ _ q408 q412 q411
     have q416 := fun (q1 : ¬q6 + tier z 11 ≤ 0) => have q225 := (fun (q223 : ¬Tropic.Good q9 true false q215) => q1 (@Iff.mpr _ _ (@RTrop.le _ _ _) (@Tropic.Step.sign_cover q9 q215 q223)) :);
       have q226 := (Tropic.X.D.good q9 true q62 false q215 q218 q222 (Classical.byContradiction q225) :); have q379 := (fun (q179 : Tropic.Promo q9 false q13 q60) => have q194 := (Tropic.Step.cmp_link _ q78 _ _
       (Tropic.Step.promo_cmp _ _ _ _ q179) (Tropic.Step.cmp_link _ q78 _ _ q186 q193) :); have q243 := (Tropic.Mag.ofMul _ _ _ _ q240 _ _ q241 _ _ q242 (@Eq.refl (Hy ℝ) q62) (Tropic.Step.prod_nz q9 q60 q61 q62 rfl q194 q198) :);
       have q244 := (Tropic.Mag.ofUnit _ _ q52 _ (Tropic.Mag.negUnit _ _ _ q243) :); have q245 := (Tropic.Mag.plus _ _ _ _ q244 _ (@Tropic.Mag.ofUnit q9 _ q52 _ (@Tropic.Mag.ofInv q9 _ q11 _ (@Tropic.spot_intro q9 _ 16 q11 33 rfl rfl) q12 _
       (@Tropic.spot_intro q9 _ 17 q12 33 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q78 q10 q11 (Classical.byContradiction q191) (Tropic.Step.cmp_z _ _ _ _ q77)))) :); have q246 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 _ q52 _
       (@Tropic.Mag.ofUnit q9 _ q52 _ (@Tropic.Mag.ofOne q9 _ _ q72)) 2) _ q245 :); have q291 := (Tropic.Mag.plus _ _ _ _ q246 _ (Tropic.Mag.plus _ _ _ _ q268 _ q290) :); have q319 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ q55 _
       (Tropic.Mag.negUnit _ _ _ q243)) _ (@Tropic.Mag.ofUnit q9 _ q55 _ (@Tropic.Mag.ofInv q9 _ q11 _ (@Tropic.spot_intro q9 _ 16 q11 33 rfl rfl) q12 _ (@Tropic.spot_intro q9 _ 17 q12 33 rfl rfl) rfl q317)) :);
       have q322 := (Tropic.Mag.weak q9 ({ base := 33, env := Tropic.fork q9 11 (Tropic.fork q9 5 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q48) (Tropic.fork q9 1 (fun h => Ej 5) fun h => Tropic.Step.cost q9 (Ej 5))) (Tropic.fork q9 3
                                             (fun h => q10) (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q10) fun h => q51))) (Tropic.fork q9 8 (Tropic.fork q9 6 (fun h => Tropic.Step.cost q9 q51) (Tropic.fork q9 7 (fun h => q53)
                                             fun h => Tropic.Step.cost q9 q53)) (Tropic.fork q9 9 (fun h => Ej 50) (Tropic.fork q9 10 (fun h => q46) fun h => q59)))) (Tropic.fork q9 17 (Tropic.fork q9 14 (Tropic.fork q9 12 (fun h =>
       Scale.v compileScale) (Tropic.fork q9 13 (fun h => q60) fun h => q61)) (Tropic.fork q9 15 (fun h => q62) (Tropic.fork q9 16 (fun h => q11) fun h => q12))) (Tropic.fork q9 20 (Tropic.fork q9 18 (fun h => q63) (Tropic.fork q9 19
       (fun h => q64) fun h => q65)) (Tropic.fork q9 21 (fun h => q13) (Tropic.fork q9 22 (fun h => q66) fun h => q68)))) }) q55 q54 q62 (Tropic.Pack.spot (Nat.pow 33 15)) q242 q48 (Tropic.Pack.spot (Nat.pow 33 0)) q72 q320
       (Tropic.Step.prod_nz q9 q60 q61 q62 rfl q194 q198) q321 :); have q324 := (Tropic.Mag.plus _ _ _ _ q319 _ (Tropic.Mag.plus _ _ _ _ q322 _ q323) :); have q334 := (fun (q316 : Tropic.Promo q9 false q11 q46) =>
       have q318 := (Tropic.Step.cmp_link _ q78 _ _ (Tropic.Step.promo_cmp _ _ _ _ q316) q317 :); have q330 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 _ q55 q78 q53 _ q98 q63 _ q256 (Classical.byContradiction q313)
       (Tropic.Step.cmp_z _ _ _ _ q97) (Tropic.Mag.twoMark q9 q55)) _ (@Tropic.Mag.plus q9 _ q55 _ (@Tropic.Mag.weak q9 _ q55 q78 q11 _ (@Tropic.spot_intro q9 _ 16 q11 33 rfl rfl) q46 _ (@Tropic.spot_intro q9 _ 10 q46 33 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q316) q317 (Tropic.Mag.twoMark q9 q55)) _ (@Tropic.Mag.weak q9 _ q55 q78 q13 _ (@Tropic.spot_intro q9 _ 21 q13 33 rfl rfl) q60 _ q240 (Tropic.Step.promo_cmp _ _ _ _ q179)
       (Tropic.Step.cmp_link _ q78 _ _ q186 q193) (Tropic.Mag.twoMark q9 q55))) :); have q331 := (Tropic.Mag.plus _ _ _ _ q324 _ (Tropic.Mag.plus _ _ _ _ q329 _ q330) :); have q332 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (@Tropic.spot_intro q9 _ 10 q46 33 rfl rfl) _ _ q72 q116 q318 _ q331 (@Tropic.checked q9 _ _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q111 q332) :) :); have q341 := (fun
       (q315 : ¬Tropic.Cmp q9 q78 q11 q10) => have q335 := (Tropic.X.D.small q9 true q11 true q10 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q9) q10 (nat_lit 1) (@Cash.Proof.eps
       (Hy ℝ) (Tropic.X.NF.setup q9)))) (Tropic.X.NF.atom q9 q10) q315 :); have q338 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q335 q38) (Tropic.X.D.lack _ _ _ _ _ q125 q334) q337 :);
       have q339 := (Tropic.X.D.doneNeg _ _ _ _ _ q338 (Tropic.X.NF.atom q9 q11) q122 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q135) q339 :) :); have q342 := (Tropic.Mag.weak _ _ _ _ _ _
       (@Tropic.spot_intro q9 _ 16 q11 33 rfl rfl) _ _ q79 (Classical.byContradiction q341) q317 (Tropic.Mag.twoMark q9 q52) :); have q347 := (fun (q227 : Tropic.Cmp q9 q78 q62 q51) => have q343 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q314 _ q342) _ (@Tropic.Mag.plus q9 _ q52 _ (@Tropic.Mag.weak q9 _ q52 q78 q13 _ (@Tropic.spot_intro q9 _ 21 q13 33 rfl rfl) q60 _ q240 (Tropic.Step.promo_cmp _ _ _ _ q179)
       (Tropic.Step.cmp_link _ q78 _ _ q186 q193) (Tropic.Mag.twoMark q9 q52)) _ (@Tropic.Mag.weak q9 _ q52 q78 q62 _ q242 q51 _ q88 q227 (Tropic.Step.prod_nz q9 q60 q61 q62 rfl q194 q198) (Tropic.Mag.twoMark q9 q52))) :);
       have q344 := (Tropic.Mag.plus _ _ _ _ q291 _ (Tropic.Mag.plus _ _ _ _ q292 _ q343) :); have q345 := (Tropic.Mag.forceOut _ _ _ _ _ _ q72 _ _ q98 q97 q50 _ q344 (@Tropic.checked q9 _ _ 33 rfl (@Eq.refl Bool true)) :);
       (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q239 q345) :) :); have q349 := (Tropic.X.D.small q9 true q62 true q51 q348 (Tropic.X.NF.atom q9 q51) q347 :); have q366 := (Tropic.Step.sign_cover _ _
       (Tropic.Step.promo_sign _ _ _ _ q179) :); have q367 := (Tropic.Step.prod_sign q9 q60 q61 q62 rfl true false q366 (Classical.byContradiction q251) :); have q369 := (fun (q185 : ¬Tropic.Promo q9 false q62 q68) =>
       have q355 := (Tropic.X.D.lack q9 q62 false q68 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q9) q348 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q9) (⟨0, 1, 0⟩) q216)) q354 q185 :); have q359 := (Tropic.X.D.plus _ _ _ _ _ _
       (Tropic.X.D.negate _ _ _ _ _ q349 q350) q355 q358 :); have q365 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q226 q359 q364) q214 :); (Tropic.Step.prod_nz q9 q60 q61 q62 rfl q194 q198
       (Tropic.Step.sign_zero _ _ q365 q367) :) :); have q370 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q369) :); have q371 := (Tropic.Step.cmp_link _ q78 _ _ q370 (Tropic.Step.prod_nz q9 q60 q61 q62 rfl q194 q198) :);
       have q373 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 _ q55 _ (@Tropic.Mag.ofUnit q9 _ q55 _ (@Tropic.Mag.ofOne q9 _ _ q72)) _ q319) _ q372 :); have q375 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 _ q55 _
       (@Tropic.Mag.weak q9 _ q55 q78 q53 _ q98 q63 _ q256 (Classical.byContradiction q313) (Tropic.Step.cmp_z _ _ _ _ q97) (Tropic.Mag.twoMark q9 q55)) _ (@Tropic.Mag.weak q9 _ q55 q78 q11 _
       (@Tropic.spot_intro q9 _ 16 q11 33 rfl rfl) q10 _ q79 (Classical.byContradiction q341) q317 (Tropic.Mag.twoMark q9 q55))) _ (@Tropic.Mag.plus q9 _ q55 _ (@Tropic.Mag.weak q9 _ q55 q78 q13 _
       (@Tropic.spot_intro q9 _ 21 q13 33 rfl rfl) q60 _ q240 (Tropic.Step.promo_cmp _ _ _ _ q179) (Tropic.Step.cmp_link _ q78 _ _ q186 q193) (Tropic.Mag.twoMark q9 q55)) _ (@Tropic.Mag.weak q9 _ q55 q78 q62 _ q242 q68 _
       (@Tropic.spot_intro q9 _ 23 q68 33 rfl rfl) q370 (Tropic.Step.prod_nz q9 q60 q61 q62 rfl q194 q198) (Tropic.Mag.twoMark q9 q55))) :); have q376 := (Tropic.Mag.plus _ _ _ _ q373 _ (Tropic.Mag.plus _ _ _ _ q374 _ q375) :);
       have q377 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 _ 23 q68 33 rfl rfl) _ _ q72 q184 q371 _ q376 (@Tropic.checked q9 _ _ 33 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
       (Tropic.Mag.joinOut _ _ _ _ q111 q377) :) :); have q389 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack q9 q13 false q60 q163 q178 q379) q388 :); have q414 := (Tropic.X.D.doneNeg _ _ _ _ _
       (Tropic.X.D.plus _ _ _ _ _ _ q389 q407 q413) (Tropic.X.NF.atom q9 q13) q142 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q158) q414 :)
     exact Classical.byContradiction q416)
  obtain ⟨y,ly,pn,wr,w,k⟩ := x.pad (pad_room J) l
  refine ⟨_,ly,(trial d y ly).mpr
    ⟨⟨⟨pn.trans pen, sub_nonpos.mpr (wr.trans ((x.warn_le l).mpr
      ⟨⟨quiet a,quiet b⟩,fun i => quiet (c i)⟩))⟩,by rw [w]; exact sub_nonpos.mpr width,
      by unfold sales; rw [k]; exact e⟩,
      fun j => by rw [k]; exact sub_nonpos.mpr (pay_bound x a b j)⟩⟩
