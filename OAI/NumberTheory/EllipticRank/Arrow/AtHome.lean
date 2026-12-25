-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Arrow.Home

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting.Playhouse
open OAI.NumberTheory.RankCircuits NSA Growth
open Performance Arrow Square
set_option synthInstance.maxSize 4096

open HX Obj
attribute [local implicit_reducible] Knobs.prod Knobs.pi

variable (z : Playhouse) (v : View) (r : Rack)

/-- Housing action on `home`: recital on booth for solo rack,
repeat for big. We'll use solo for jams. -/
def band : Housing.Action (z.showing v).env (z.showing v).stock (z.home v r) :=
  let a := (z.showing v).recital (z.fuel v).toMill
  match r with
  | .solo => a
  | .big => a.many Chorus

abbrev beat := (z.band v r).atKey

abbrev boxBeat := (z.showing v).act (z.fuel v).toMill

theorem beat_big (k) : z.beat v .big k = Hom.many Chorus (z.boxBeat v k) :=
  Housing.Action.atKey_many ((z.showing v).recital (z.fuel v).toMill) Chorus k

theorem ht_beat (k) :
    letI : (z.raw v).G.Light (z.raw v).primes := (z.raw v).g_small
    (z.gauge v).ht (z.beat v r k).graph.zone = 0 := by
  have := (z.raw v).g_small
  have h : (z.gauge v).ht (z.boxBeat v k).graph.zone = 0 :=
    (z.showing v).ht_act (z.fuel v).toMill k
  cases r
  · exact h
  · rw [beat_big]
    exact Hom.weight_many Chorus (z.boxBeat v k) (z.gauge v).ht_isWeight h

theorem beat_active {a tol} (h : (z.showing v).Ready tol a) (nn : 0 ≤ tol)
    (mod : v.level.Mod tol) :
    (z.beat v r (.inr a)).ker.dim ≤ v.level.res tol * (z.home v r).dim := by
  have k : (z.boxBeat v (.inr a)).ker.dim ≤ v.level.res tol * (z.box v).dim :=
    (z.showing v).recital_active (z.fuel v).toMill h nn mod
  cases r
  · exact k
  · rw [beat_big]
    change (Hom.many Chorus _).ker.dim ≤ v.level.res tol * (z.tower v).dim

    rw [Hom.kernel_many,HX.Obj.dim_pi (hA := by exact fun I => plot_fun fun J r x a => legal_auto (box z v) J) (fun _ : Chorus => z.box v),Scale.sum_const,
      mul_left_comm (v.level.res tol)]
    apply mul_le_mul_of_nonneg_left k
    change 0 ≤ v.level.res (hcard Chorus)
    simp only [Chorus, hcard_hFin, ScaleSeq.EjN_cast]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := ScaleSeq.Ej 12
     let q3 := Scale.res (View.level v) q2
     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q6 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q5 }
     let q7 := Tropic.Step.one q6
     have q8 := ScaleSeq.Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 50 rfl)
     have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (ScaleSeq.Ej 17) (ScaleSeq.Ej 50) q7) (@Iff.refl _) q8
     have q10 := Tropic.Step.cmp_link q6 (Scale.v (ScaleSeq.EjS 50)) (ScaleSeq.Ej 50) q7 (@And.right _ _ (@ScaleSeq.EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q9)
     have q11 := ScaleSeq.Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 12) 17 rfl)
     have q12 := @Iff.mp _ (¬Tropic.Cmp q6 q2 (ScaleSeq.Ej 17) q7) (@Iff.refl _) q11
     let q13 := q2 - Scale.R.val q3
     let q14 := Tropic.Step.cost q6 (Scale.v (ScaleSeq.EjS 17))
     have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q16 := ScaleSeq.Q 510000000
     let q17 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q13) (Tropic.fork q6 1 (fun h => q7) fun h => q2)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q14) fun h => Scale.v
                                        (ScaleSeq.EjS 17)) (Tropic.fork q6 5 (fun h => ScaleSeq.Ej 17) fun h => Tropic.Step.cost q6 q2))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7 (fun h => 2) fun h => Tropic.Op.sub q6 2
       (Scale.v (ScaleSeq.EjS 17))) (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 (ScaleSeq.Ej 17)) fun h => q16)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Tropic.Op.sub q6 (ScaleSeq.Ej 0) q2) fun h => ScaleSeq.Ej 0)
       (Tropic.fork q6 13 (fun h => Tropic.Op.sub q6 (ScaleSeq.Ej 0) q16) fun h => Scale.R.val q3))) }
     have q18 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q17 1 q7 11 rfl rfl)
     have q19 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 q2 (Scale.v (View.level v))) _ (Tropic.Mag.negUnit _ _ _ q18)
     have q20 := Tropic.spot_intro q6 q17 4 (Scale.v (ScaleSeq.EjS 17)) 11 rfl rfl
     have q22 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q17 _ (@Tropic.Lin.rscale q6 q17 _ _ (@Tropic.spot_intro q6 q17 7 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q6 q17 1 q7 11 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
       (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 8 _ 11 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q6 q17 7 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
     have q23 := Tropic.spot_intro q6 q17 8 (Tropic.Op.sub q6 2 (Scale.v (ScaleSeq.EjS 17))) 11 rfl rfl
     have q24 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v (ScaleSeq.EjS 17)))) (Tropic.Op.leSub q6 2 (Scale.v (ScaleSeq.EjS 17))) (Scale.two_le (ScaleSeq.EjS 17))
     have q27 := fun (q21 : ¬Tropic.Promo q6 true q7 (Scale.v (ScaleSeq.EjS 17))) => have q25 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q20 q21) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 8))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q23 q24) :); (Tropic.Lin.finish q6 q17 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q17 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                            (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 8)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap
                                                                                            (Tropic.Pack.spot (Nat.pow 11 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                            (Nat.pow 11 8))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q25) 1 (@Tropic.checked q6 q17 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
     have q28 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27)
     let q29 := Tropic.Step.two q6
     have q30 := Tropic.Mag.weak _ _ _ _ _ _ q20 _ _ (Tropic.spot_intro q6 q17 1 q7 11 rfl rfl) (And.left (View.range v)) (Tropic.Step.cmp_link _ q29 _ _ q28 q10) (@Tropic.Mag.rightMark q6 _ q2 _ (@Tropic.Mag.rootMark q6 _))
     have q32 := Tropic.spot_intro q6 q17 9 (Tropic.Step.cost q6 (ScaleSeq.Ej 17)) 11 rfl rfl
     have q34 := Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q18)
     have q35 := Tropic.Step.cmp_link _ q29 _ _ (Tropic.Step.cost_lb q6 (ScaleSeq.Ej 17)) (Tropic.Step.cmp_z _ _ _ _ q12)
     have q39 := Tropic.spot_intro q6 q17 5 (ScaleSeq.Ej 17) 11 rfl rfl
     have q40 := Tropic.Mag.weak _ _ _ q29 _ _ q39 _ _ q32 (Tropic.Step.cost_lb q6 (ScaleSeq.Ej 17)) (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.rootMark q6 q29)
     have q42 := Tropic.spot_intro q6 q17 6 (Tropic.Step.cost q6 q2) 11 rfl rfl
     have q43 := Tropic.Mag.marked _ _ _ _ _ q42 (Tropic.Mag.rootMark q6 q2)
     have q44 := Tropic.Mag.ofUnit _ _ q2 _ q18
     have q45 := ScaleSeq.Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 12 rfl)
     have q46 := @Iff.mp _ (¬Tropic.Cmp q6 (ScaleSeq.Ej 0) q2 q7) (@Iff.refl _) q45
     have q47 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q17 2 q2 11 rfl rfl) _ _ q42 (Tropic.Step.cost_lb q6 q2) (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q6 q2)
     have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 11 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q6 q17 2 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 12 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ q2)) _
       (@Tropic.Lin.rzNeg q6 q17 _ (@Tropic.Lin.radd q6 q17 _ _ (@Tropic.spot_intro q6 q17 13 _ 11 rfl rfl) q16 _ (Tropic.spot_intro q6 q17 10 q16 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 12 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ q16)))
     have q52 := Tropic.spot_intro q6 q17 11 (Tropic.Op.sub q6 (ScaleSeq.Ej 0) q2) 11 rfl rfl
     have q53 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (ScaleSeq.Ej 0) q2)) (Tropic.Op.leSub q6 (ScaleSeq.Ej 0) q2) (@And.left _ _ (@ScaleSeq.Ej_trigger _))
     have q54 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 (ScaleSeq.Ej 0) q16)) (Tropic.Op.eqSub q6 (ScaleSeq.Ej 0) q16) (And.left (And.right (ScaleSeq.Ej_trigger 0)))
     have q55 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q6 q17 13 _ 11 rfl rfl) (Tropic.Step.of_zero _ _ false q54)
     have q56 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q52 q53) (Tropic.Pack.spot (Nat.pow 11 13)) q55
     have q58 := fun (q48 : ¬Tropic.Promo q6 true q16 q2) => have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 2 q2 11 rfl rfl) q48 :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q49)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q50 :); (Tropic.Lin.finish q6 q17 true q16 true (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.spot_intro q6 q17 10 q16 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 11 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 13)) (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 11 12)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11)))
                                                                       (Tropic.Pack.spot (Nat.pow 11 13)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q56) 0 (@Tropic.checked q6 q17 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q16)
       (@And.left _ _ (@ScaleSeq.Q_large _))) :)
     have q59 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q58)
     have q62 := fun (q60 : Tropic.Good q6 false false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q6 true true q16) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q16) (@And.left _ _ (@ScaleSeq.Q_large _)) (Tropic.Step.of_zero q6 q16 true q60)
     have q63 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q17 10 q16 11 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q2 11 rfl rfl) q59 q62 (Tropic.Mag.twoMark q6 q2)
     have q68 := fun (q41 : Tropic.Cmp q6 q29 (ScaleSeq.Ej 17) q16) => have q64 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q6 q17 10 q16 11 rfl rfl) q41 (Tropic.Step.cmp_z _ _ _ _ q12) (Tropic.Mag.twoMark q6 q2) :);
       have q65 := (Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.plus _ _ _ _ q63 _ q64) :); have q66 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q43) _ q65 :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q6 q17 1 q7 11 rfl rfl) _ _ q39 q12 q10 _ q66 (@Tropic.checked q6 q17 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :)
     have q69 := Tropic.Mag.strong _ _ q29 _ _ _ (Tropic.spot_intro q6 q17 10 q16 11 rfl rfl) _ _ q39 q68 q62
     have q71 := @Iff.mp _ (¬Tropic.Cmp q6 q29 q16 q7) (@Iff.refl _) (@And.right _ _ (@ScaleSeq.Q_large _))
     have q72 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))))))) 11 rfl rfl
     have q74 := fun (q33 : Tropic.Cmp q6 q29 (Tropic.Step.cost q6 (ScaleSeq.Ej 17)) q7) => have q36 := (Tropic.Mag.weak _ _ _ _ _ _ q32 _ _ (Tropic.spot_intro q6 q17 1 q7 11 rfl rfl) q33 q35 (Tropic.Mag.rootMark q6 q29) :);
       have q37 := (Tropic.Mag.forceMark _ _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q34 _ q36) (@Tropic.checked q6 q17 _ 11 rfl rfl) :); have q38 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q18) _
       (Tropic.Mag.marked _ _ _ _ _ q32 q37) :); have q70 := (Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.plus _ _ _ _ q40 _ q69) :); have q73 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q7 11 rfl rfl) _ _
       (Tropic.spot_intro q6 q17 10 q16 11 rfl rfl) q71 q10 _ q70 q72 :); (Tropic.Mag.finish _ _ q73 :)
     have q75 := Tropic.Mag.weak _ _ _ q29 _ _ q32 _ _ q39 (Tropic.Step.cost_ub _ _ q74) q35 (Tropic.Mag.rootMark q6 q29)
     have q78 := fun (q76 : Tropic.Good q6 false false q14) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q76)
     have q86 := fun (q31 : Tropic.Cmp q6 q29 q14 q7) => have q79 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 3 q14 11 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 11 rfl rfl) q31 q78 (Tropic.Mag.rootMark q6 q29) :);
       have q80 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q17 3 q14 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q34 _ q79) (@Tropic.checked q6 q17 _ 11 rfl rfl) :); have q81 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _
       (Tropic.spot_intro q6 q17 1 q7 11 rfl rfl) (@And.right _ _ (@ScaleSeq.EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q12) q80 :); have q82 := (Tropic.Mag.plus _ _ _ _ q34 _ (Tropic.Mag.plus _ _ _ _ q75 _ q81) :);
       have q83 := (Tropic.Mag.forceMark _ _ _ _ _ q32 _ q82 (@Tropic.checked q6 q17 _ 11 rfl rfl) :); have q84 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q18) _ (Tropic.Mag.marked _ _ _ _ _ q32 q83) :);
       have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q7 11 rfl rfl) _ _ q32 q74 q10 _ q84 (@Tropic.checked q6 q17 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q85 :)
     have q87 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 q2 (Scale.v (View.level v)))
     have q88 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q17 3 q14 11 rfl rfl) _ _ q20 (Tropic.Step.cost_ub _ _ q86) q78 q87
     have q89 := Tropic.Mag.plus _ _ _ _ q19 _ (Tropic.Mag.plus _ _ _ _ q30 _ q88)
     have q90 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q6 _ 3 _ 11 rfl rfl) _ q89 (@Tropic.checked q6 q17 _ 11 rfl rfl)
     have q91 := Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q6 q17 1 q7 11 rfl rfl) (And.right (ScaleSeq.EjS_cmp 17)) (Tropic.Step.cmp_z _ _ _ _ q12) q90
     have q92 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl
     have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q7 11 rfl rfl) _ _ q39 q12 q10 _ q91 q92
     have q94 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q17 _ q2 _ q42 (@Tropic.Mag.leftMark q6 _ q2 _ (@Tropic.Mag.rootMark q6 _))) _ (@Tropic.Mag.weak q6 q17 _ q29 q2 _ (Tropic.spot_intro q6 q17 2 q2 11 rfl rfl) _ _ q42
       (Tropic.Step.cost_lb q6 q2) (Tropic.Step.cmp_z _ _ _ _ q46) q87)
     have q95 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q17 _ _ q18) _ q94
     have q98 := fun (q4 : ¬Tropic.Cmp q6 (Scale.v (View.level v)) q2 q7) => have q96 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q2 11 rfl rfl) q4 q10 _ q95
       (@Tropic.checked q6 q17 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q93 q96) :)
     have q99 := Tropic.Op.impApp _ _ (@Scale.res_approx (View.level v) q2) (Classical.byContradiction q98)
     have q100 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (View.level v)) q7 q13) (@Iff.refl _) q99
     have q102 := Tropic.spot_intro q6 q17 14 (Scale.R.val q3) 11 rfl rfl
     have q109 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q58)
     have q114 := Tropic.Mag.strong _ _ (Scale.v (View.level v)) _ _ _ (Tropic.spot_intro q6 q17 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q2 11 rfl rfl) q46 q10
     have q116 := Tropic.checked q6 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))))) 11 rfl rfl
     have q118 := fun (q1 : ¬0 ≤ q3) => have q104 := (fun (q103 : Tropic.Good q6 true false (Scale.R.val q3)) => q1 (@Iff.mpr _ _ (@RTrop.le _ _ q3) q103) :); have q105 := (Tropic.Lin.ofGood _ _ true q2 true _ _ q102
       (Tropic.Step.sign_cover _ _ q104) :); have q111 := (fun (q101 : ¬Tropic.Promo q6 true q2 q13) => have q106 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q13 11 rfl rfl) q101 :);
       have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14))) q105 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q17 _ q2 _
       (@Tropic.Lin.radd q6 q17 q13 _ (@Tropic.spot_intro q6 q17 0 q13 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 14 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q6 q17 2 q2 11 rfl rfl) (@Tropic.Op.subRow q6 q2 _))) _ q107 :);
       (Tropic.Lin.finish q6 q17 true q2 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q6 q17 2 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot
       (Nat.pow 11 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))))) q108 0
       (@Tropic.checked q6 q17 _ 11 rfl rfl) q109 :) :); have q112 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q111) :); have q113 := (Tropic.Step.cmp_link _ q29 _ _ q112 (Tropic.Step.cmp_z _ _ _ _ q46) :);
       have q115 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q6 q17 2 q2 11 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q13 11 rfl rfl) q112 (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q6 (Scale.v (View.level v))) :);
       have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q6 q17 1 q7 11 rfl rfl) q100 q113 _ (Tropic.Mag.plus _ _ _ _ q114 _ q115) q116 :); (Tropic.Mag.finish _ _ q117 :)
     exact Classical.byContradiction q118)

theorem beat_bank (k M) :
    ((z.home v r).byMap (z.home v r) (z.bank v r M)).Links (z.beat v r k) (z.beat v r k) := by
  have h : ((z.box v).byMap (z.box v) (z.strut v M)).Links (z.boxBeat v k) (z.boxBeat v k) :=
    (z.showing v).link_strut (z.fuel v).toMill (z.beam v M) k
  cases r
  · exact h
  · rw [beat_big]
    change ((z.tower v).byMap (z.tower v) (Knobs.block fun _ => z.strut v M)).Links _ _
    rw [Hom.byMap_many]
    exact h.many_maps Chorus

theorem beat_eval (k) (i : Chorus) :
    (Hom.eval (fun _ => z.box v) i).Links (z.beat v .big k) (z.boxBeat v k) := by
  rw [beat_big]; unfold Hom.Links
  ext; simp

end OAI.NumberTheory.EllipticRank.Casting.Playhouse
