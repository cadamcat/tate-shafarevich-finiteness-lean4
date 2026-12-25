-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Showpiece

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open NSA HX Growth ScaleSeq
set_option synthInstance.maxSize 4096

theorem Playhouse.mesh (z : Playhouse) (v : View) : MeshParameters (z.raw v) :=
  ⟨le_trans (by norm_num) z.size.bound_K0.1, by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 := (raw z v).toSettings
                                                 have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                 let q5 := Tropic.Step.one q4
                                                 have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v q2.G) q5) (@Iff.refl _) (@And.left _ _ (@Settings.on_sharp q2))
                                                 have q7 := Tropic.Step.cmp_link q4 (Scale.v q2.G) (Scale.v q2.G) q5 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                 have q8 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v StageSize.R) (Scale.v q2.h) q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q2))
                                                 have q9 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v StageSize.R) (Q 400000000)) (Q 509999999)) (Scale.v (SlackS 600000000)))
                                                 have q10 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)
                                                 let q11 := Slack 600000000
                                                 have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.v q2.h) fun h => Q 509999999)) (Tropic.fork q4 3
                                                   (fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 4 (fun h => q11) fun h => q2.bar)) }) 1 (Scale.v q2.h) 7 rfl rfl
                                                 have q13 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.v q2.h) fun h => Q 509999999)) (Tropic.fork q4 3
                                                   (fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 4 (fun h => q11) fun h => q2.bar)) }) 0 q5 7 rfl rfl
                                                 have q14 := Tropic.Mag.weak _ _ _ _ _ _ q12 _ _ q13 (And.left (QS_cmp 400000000)) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.rightMark _ _ _ _ q10)
                                                 have q15 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                   (@Settings.on_h q2))) q7 _ q14 (@Tropic.checked q4 _ _ 7 rfl rfl)
                                                 have q16 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 509999999 rfl
                                                 have q17 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 400000000) (Q 509999999) q5) (@Iff.refl _) (Q_gap q16)
                                                 have q18 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.v q2.h) fun h => Q 509999999)) (Tropic.fork q4 3
                                                   (fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 4 (fun h => q11) fun h => q2.bar)) }) 2 (Q 509999999) 7 rfl rfl
                                                 have q19 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.v q2.h) fun h => Q 509999999)) (Tropic.fork q4 3
                                                   (fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 4 (fun h => q11) fun h => q2.bar)) }) 3 (Tropic.Step.cost q4 (Q 509999999)) 7 rfl rfl
                                                 have q20 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Scale.v StageSize.R) (Q 400000000)) (Q 509999999)) (Scale.v (SlackS 600000000)))
                                                 have q21 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q4) _ _ q18 _ _ q19 (Tropic.Step.cost_lb q4 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q17) q20
                                                 have q22 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q4 _ _ _ _ (@Tropic.spot_intro q4 _ 3 _ 7 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9))) _ q21
                                                 have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ q13)) _ q22
                                                 have q24 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q5) (Tropic.fork q4 1 (fun h => Scale.v q2.h) fun h => Q 509999999)) (Tropic.fork q4 3
                                                   (fun h => Tropic.Step.cost q4 (Q 509999999)) (Tropic.fork q4 4 (fun h => q11) fun h => q2.bar)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 3))) (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 7 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))))) 7 rfl rfl
                                                 have q25 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q18 q17 q7 _ q23 q24
                                                 have q26 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 509999999) q11 q5) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                 have q29 := fun (q27 : Tropic.Good q4 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q4 true true q11) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q11) (@And.left _ _ (@Slack_growth _))
                                                   (Tropic.Step.of_zero q4 q11 true q27)
                                                 have q30 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 4 q11 7 rfl rfl) _ _ q13 (@And.right _ _ (@SlackS_cmp _)) q29 (@Tropic.Mag.rightMark q4 _ _ _ q9)
                                                 have q31 := Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q4 _ 4 q11 7 rfl rfl) q26 q7 _ q30 (@Tropic.checked q4 _ _ 7 rfl rfl)
                                                 have q32 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q15 q25) q31
                                                 have q33 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v q2.u) q2.bar q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q2))
                                                 have q34 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) _ _ q13 (@And.right _ _ (@Settings.on_r q2)) (Tropic.Step.cmp_z _ _ _ _ q33)
                                                   (@Tropic.Mag.leftMark q4 _ _ _ q10)
                                                 have q37 := fun (q1 : ¬Scale.Mod (SlackS 600000000) q2.bar) => have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q4 _ 5 _ 7 rfl rfl) q1 q7 _ q34
                                                   (@Tropic.checked q4 _ _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q32 q35) :)
                                                 exact Classical.byContradiction q37)⟩

theorem Playhouse.mesh_finish (z : Playhouse) : MeshParameters z.finish :=
  ⟨(z.mesh .mid).large,(z.mesh .mid).low_bar⟩

theorem Playhouse.rebate (z : Playhouse) (v : View) :
    letI : (z.raw v).G.Light (z.raw v).primes := (z.raw v).g_small
    (z.gauge v).δ.val ≺ₐ[Ej 12] 1 := by
  have := (z.raw v).g_small
  rw [δ]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Ej 12
   let q3 := (raw z v).toSettings
   let q4 := Ej 15
   let q5 := q4⁻¹
   let q6 := Scale.R.val (Scale.res (View.level v) q5)
   have q7 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
   have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
   let q10 := Tropic.Step.one q9
   have q11 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 300000000) (Q 400000000) q10) (@Iff.refl _) (Q_gap q7)
   have q12 := Tropic.Step.cmp_link q9 (Scale.v q3.h) (Q 400000000) q10 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11)
   let q13 := Tropic.Step.cost q9 (Scale.v (EjS 17))
   let q14 := q5 - Scale.R.val (Scale.res q3.G q5)
   have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q16 := Q 510000000
   let q17 : (Tropic.Basis q9) := { base := 11, env := Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q13) fun h => q10) (Tropic.fork q9 2 (fun h => Scale.v (EjS 17)) fun h => q4)) (Tropic.fork q9 5
                                      (Tropic.fork q9 4 (fun h => Tropic.Step.cost q9 q4) fun h => Ej 17) (Tropic.fork q9 6 (fun h => q14) fun h => q6))) (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => 2) fun h =>
     Tropic.Op.sub q9 2 (Scale.v (EjS 17))) (Tropic.fork q9 10 (fun h => q5) fun h => q16)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => Tropic.Step.cost q9 q2) fun h => q2) (Tropic.fork q9 14 (fun h => Tropic.Op.sub q9 (Ej 0) q2)
     (Tropic.fork q9 15 (fun h => Ej 0) fun h => Tropic.Op.sub q9 (Ej 0) q16)))) }
   have q18 := Tropic.spot_intro q9 q17 4 (Tropic.Step.cost q9 q4) 11 rfl rfl
   let q19 := Scale.v (View.level v)
   have q20 := Tropic.Mag.rootMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q2 q4) q19)
   have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
   have q22 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 12) 15 rfl)
   have q23 := @Iff.mp _ (¬Tropic.Cmp q9 q2 q4 q10) (@Iff.refl _) q22
   let q24 := Tropic.Step.two q9
   have q25 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q2 q4) q19)
   have q26 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q9 q17 3 q4 11 rfl rfl) _ _ q18 (Tropic.Step.cost_lb q9 q4) (Tropic.Step.cmp_z _ _ _ _ q23) q25
   have q27 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q18 q21) _ q26
   have q28 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 1 q10 11 rfl rfl))) _ q27
   have q29 := Tropic.checked q9 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
   have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q9 q17 3 q4 11 rfl rfl) q23 q12 _ q28 q29
   have q31 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 15) 17 rfl)
   have q32 := @Iff.mp _ (¬Tropic.Cmp q9 q4 (Ej 17) q10) (@Iff.refl _) q31
   have q33 := Tropic.spot_intro q9 q17 2 (Scale.v (EjS 17)) 11 rfl rfl
   have q35 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q9 q17 _ (@Tropic.Lin.rscale q9 q17 _ _ (@Tropic.spot_intro q9 q17 8 _ 11 rfl rfl) q10 _ (Tropic.spot_intro q9 q17 1 q10 11 rfl rfl) 1 2 (@Tropic.Op.castRow q9 2)) _
     (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 9 _ 11 rfl rfl) _ _ q33 _ _ (@Tropic.spot_intro q9 q17 8 _ 11 rfl rfl) (@Tropic.Op.subRow q9 _ _)))
   have q36 := Tropic.spot_intro q9 q17 9 (Tropic.Op.sub q9 2 (Scale.v (EjS 17))) 11 rfl rfl
   have q37 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 2 (Scale.v (EjS 17)))) (Tropic.Op.leSub q9 2 (Scale.v (EjS 17))) (Scale.two_le (EjS 17))
   have q40 := fun (q34 : ¬Tropic.Promo q9 true q10 (Scale.v (EjS 17))) => have q38 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q33 q34) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q36 q37) :); (Tropic.Lin.finish q9 q17 true q10 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q9 q17 1 q10 11 rfl rfl) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                           (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 9)) (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 11 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 11 9))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q38) 1 (@Tropic.checked q9 q17 _ 11 rfl rfl) (Tropic.Step.pos_one q9) :)
   have q41 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q40)
   have q42 := Tropic.Mag.weak _ _ _ _ _ _ q33 _ _ (Tropic.spot_intro q9 q17 1 q10 11 rfl rfl) (And.left (View.range v)) (Tropic.Step.cmp_link _ q24 _ _ q41 q12) (@Tropic.Mag.rightMark q9 _ _ q19 q20)
   have q44 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q17 1 q10 11 rfl rfl)
   have q45 := Tropic.Mag.ofUnit _ _ q4 _ (Tropic.Mag.negUnit _ _ _ q44)
   have q48 := fun (q46 : Tropic.Good q9 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q46)
   have q53 := fun (q43 : Tropic.Cmp q9 q24 q13 q10) => have q49 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q10 11 rfl rfl) q43 q48 (Tropic.Mag.twoMark q9 q4) :);
     have q50 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q13 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q45 _ q49) (@Tropic.checked q9 q17 _ 11 rfl rfl) :); have q51 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q9 q17 5 (Ej 17) 11 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q10 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q32) q50 :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q9 q17 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q9 q17 5 (Ej 17) 11 rfl rfl) q32 q12 _ q51 (@Tropic.checked q9 q17 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :)
   have q54 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q9 q17 0 q13 11 rfl rfl) _ _ q33 (Tropic.Step.cost_ub _ _ q53) q48 q25
   have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q17 _ _ (@Tropic.Mag.negUnit q9 q17 _ (@Tropic.Mag.ofOne q9 q17 _ (Tropic.spot_intro q9 q17 1 q10 11 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q42 _ q54)
   have q56 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q17 0 q13 11 rfl rfl) _ q55 (@Tropic.checked q9 q17 _ 11 rfl rfl)
   have q57 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 5 (Ej 17) 11 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q10 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q32) q56
   have q58 := Tropic.checked q9 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 5))))) 11 rfl rfl
   have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q9 q17 5 (Ej 17) 11 rfl rfl) q32 q12 _ q57 q58
   have q61 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q19 _ q44) 2
   have q62 := Tropic.Mag.plus _ _ _ _ q61 _ (@Tropic.Mag.ofUnit q9 q17 q19 _ (@Tropic.Mag.negUnit q9 q17 _ (@Tropic.Mag.ofInv q9 q17 q4 _ (Tropic.spot_intro q9 q17 3 q4 11 rfl rfl) q5 _ (Tropic.spot_intro q9 q17 10 q5 11 rfl rfl) rfl
     (Tropic.Step.cmp_z _ _ _ _ q23))))
   have q63 := Tropic.Mag.strong _ _ q19 _ _ _ (Tropic.spot_intro q9 q17 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q9 q17 11 q16 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q12
   have q65 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q17 12 _ 11 rfl rfl) (Tropic.Mag.rootMark q9 q2)
   have q66 := Tropic.Mag.ofUnit _ _ q2 _ q44
   have q67 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 12 rfl)
   have q68 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 0) q2 q10) (@Iff.refl _) q67
   have q69 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q9 q17 13 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 12 _ 11 rfl rfl) (Tropic.Step.cost_lb q9 q2) (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.twoMark q9 q2)
   have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 14 _ 11 rfl rfl) q2 _ (Tropic.spot_intro q9 q17 13 q2 11 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 15 _ 11 rfl rfl) (@Tropic.Op.subRow q9 _ q2)) _
     (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 _ _ (@Tropic.spot_intro q9 q17 16 _ 11 rfl rfl) q16 _ (Tropic.spot_intro q9 q17 11 q16 11 rfl rfl) _ _ (@Tropic.spot_intro q9 q17 15 _ 11 rfl rfl) (@Tropic.Op.subRow q9 _ q16)))
   have q74 := Tropic.spot_intro q9 q17 14 (Tropic.Op.sub q9 (Ej 0) q2) 11 rfl rfl
   have q75 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Ej 0) q2)) (Tropic.Op.leSub q9 (Ej 0) q2) (@And.left _ _ (@Ej_trigger _))
   have q76 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 (Ej 0) q16)) (Tropic.Op.eqSub q9 (Ej 0) q16) (And.left (And.right (Ej_trigger 50)))
   have q77 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q9 q17 16 _ 11 rfl rfl) (Tropic.Step.of_zero _ _ false q76)
   have q78 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q74 q75) (Tropic.Pack.spot (Nat.pow 11 16)) q77
   have q80 := fun (q70 : ¬Tropic.Promo q9 true q16 q2) => have q72 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q17 13 q2 11 rfl rfl) q70 :); have q73 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q71)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))) q72 :); (Tropic.Lin.finish q9 q17 true q16 true (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.spot_intro q9 q17 11 q16 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 14)) (Tropic.Pack.spot (Nat.pow 11 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15))))
                                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 16)) (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 11 15)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 14))) (Tropic.Pack.spot
                                                                      (Nat.pow 11 16)))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q78) 0 (@Tropic.checked q9 q17 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 _ q16) (@And.left _ _ (@Q_large _))) :)
   have q81 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q80)
   have q82 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
   have q83 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 400000000) q16 q10) (@Iff.refl _) (Q_gap q82)
   have q84 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q9 q17 11 q16 11 rfl rfl) _ _ (Tropic.spot_intro q9 q17 13 q2 11 rfl rfl) q81 (Tropic.Step.cmp_z _ _ _ _ q83) (Tropic.Mag.twoMark q9 q2)
   have q89 := fun (q64 : Tropic.Cmp q9 q24 q4 q16) => have q85 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 3 q4 11 rfl rfl) _ _ (Tropic.spot_intro q9 q17 11 q16 11 rfl rfl) q64 (Tropic.Step.cmp_z _ _ _ _ q23)
     (Tropic.Mag.twoMark q9 q2) :); have q86 := (Tropic.Mag.plus _ _ _ _ q69 _ (Tropic.Mag.plus _ _ _ _ q84 _ q85) :); have q87 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q66 _ q65) _ q86 :);
     have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q9 q17 3 q4 11 rfl rfl) q23 q12 _ q87 (@Tropic.checked q9 q17 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q88 :)
   have q90 := Tropic.Mag.strong _ _ q19 _ _ _ (Tropic.spot_intro q9 q17 11 q16 11 rfl rfl) _ _ (Tropic.spot_intro q9 q17 3 q4 11 rfl rfl) q89 (Tropic.Step.cmp_z _ _ _ _ q83)
   have q91 := Tropic.Mag.plus _ _ _ _ q62 _ (Tropic.Mag.plus _ _ _ _ q63 _ q90)
   have q93 := fun (q60 : ¬Tropic.Cmp q9 q19 q5 q10) => have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q10 11 rfl rfl) _ _ (Tropic.spot_intro q9 q17 10 q5 11 rfl rfl) q60 q12 _ q91
     (@Tropic.checked q9 q17 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q92 :)
   have q94 := Tropic.Op.impApp _ _ (@Scale.res_approx q3.G q5) (Classical.byContradiction q93)
   have q95 := @Iff.mp _ (¬Tropic.Cmp q9 q19 q10 q14) (@Iff.refl _) q94
   have q97 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzNeg q9 q17 _ (@Tropic.Lin.radd q9 q17 q14 _ (Tropic.spot_intro q9 q17 6 q14 11 rfl rfl) q6 _ (Tropic.spot_intro q9 q17 7 q6 11 rfl rfl) q5 _
     (Tropic.spot_intro q9 q17 10 q5 11 rfl rfl) (@Tropic.Op.subRow q9 q5 q6)))
   have q116 := fun (q1 : ¬Much q2 q6 1) => have q100 := (fun (q99 : ¬Tropic.Cmp q9 q2 q10 q6) => q1 (@Iff.mpr _ _ (@Iff.refl _) q99) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q10 11 rfl rfl) _ _
     (Tropic.spot_intro q9 q17 7 q6 11 rfl rfl) (Classical.byContradiction q100) q12 (Tropic.Mag.rootMark q9 q2) :); have q102 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q66 2) _ q101 :);
     have q103 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q100) q12 :); have q107 := (fun (q98 : Tropic.Cmp q9 q24 q6 q5) => have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q17 7 q6 11 rfl rfl) _ _
     (Tropic.spot_intro q9 q17 10 q5 11 rfl rfl) q98 q103 (Tropic.Mag.twoMark q9 q2) :); have q105 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q17 q2 _ (@Tropic.Mag.negUnit q9 q17 _ (@Tropic.Mag.ofInv q9 q17 q4 _
     (Tropic.spot_intro q9 q17 3 q4 11 rfl rfl) q5 _ (Tropic.spot_intro q9 q17 10 q5 11 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q23)))) _ q104 :); have q106 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 1 q10 11 rfl rfl) _ _
     (Tropic.spot_intro q9 q17 3 q4 11 rfl rfl) q23 q12 _ (Tropic.Mag.plus _ _ _ _ q102 _ q105) (@Tropic.checked q9 q17 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q106 :) :); have q108 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q9 q17 10 q5 11 rfl rfl) q107 :); have q112 := (fun (q96 : ¬Tropic.Cmp q9 q24 q6 q14) => have q109 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q17 6 q14 11 rfl rfl) q96 :);
     have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) q108 (Tropic.Pack.spot (Nat.pow 11 6)) q109 :); (Tropic.Lin.finish q9 q17 false q6 true (Tropic.Pack.spot (Nat.pow 11 7))
     (Tropic.spot_intro q9 q17 7 q6 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q110) 0 (@Tropic.checked q9 q17 _ 11 rfl rfl) q103 :) :);
     have q113 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q112) q103 :); have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q17 6 q14 11 rfl rfl) _ _ (Tropic.spot_intro q9 q17 1 q10 11 rfl rfl) q95 q113 _
     (@Tropic.Mag.plus q9 q17 _ _ (@Tropic.Mag.weak q9 q17 _ q2 q10 _ (Tropic.spot_intro q9 q17 1 q10 11 rfl rfl) q6 _ (Tropic.spot_intro q9 q17 7 q6 11 rfl rfl) (Classical.byContradiction q100) q12 (@Tropic.Mag.leftMark q9 _ q2 q4
     (Tropic.Mag.leftMark _ _ _ _ q20))) _ (@Tropic.Mag.weak q9 q17 _ q24 q6 _ (Tropic.spot_intro q9 q17 7 q6 11 rfl rfl) q14 _ (Tropic.spot_intro q9 q17 6 q14 11 rfl rfl) (Classical.byContradiction q112) q103 q25))
     (@Tropic.checked q9 q17 _ 11 rfl rfl) :); have q115 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q59) q114 :); (Tropic.Mag.finish _ _ q115 :)
   exact Classical.byContradiction q116)

theorem Playhouse.width_mod (z : Playhouse) :
    z.finish.G.Mod (StageSize.rolls : ℝˢ) := by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 := (finish z).G
                                                 let q3 : (Hy ℝ) := hnatCast StageSize.rolls
                                                 have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                 let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                 let q7 := Q 300000000
                                                 let q8 := Tropic.Step.zero q6
                                                 have q10 := fun (q4 : Tropic.Good q6 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q6 true true q7) (Tropic.Op.ltNot q6 q8 q7) (@And.left _ _ (@Q_large _))
                                                   (Tropic.Step.of_zero q6 q7 true q4)
                                                 let q11 := Tropic.Step.one q6
                                                 have q12 := Tropic.Step.cmp_link q6 (Scale.v (finish z).r) q7 q11 (@And.right _ _ (@QS_cmp _)) q10
                                                 let q13 := Slack 600000000
                                                 have q14 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q11) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6
                                                                                       (Q 500000000)) fun h => Q 500000000)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q6 (Q 509999999))
                                                   (Tropic.fork q6 6 (fun h => q13) fun h => Tropic.Op.sub q6 q3 (Q 500000000))) }) 2 (Tropic.Step.cost q6 (Q 500000000)) 9 rfl rfl
                                                 have q15 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q2) (Q 500000000)) (Q 509999999))
                                                 have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                                 have q17 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q11 9 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q14 q16)
                                                 have q18 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 500000000 rfl
                                                 have q19 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 400000000) (Q 500000000) q11) (@Iff.refl _) (Q_gap q18)
                                                 let q20 := Tropic.Step.two q6
                                                 have q21 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q11) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6
                                                                                       (Q 500000000)) fun h => Q 500000000)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q6 (Q 509999999))
                                                   (Tropic.fork q6 6 (fun h => q13) fun h => Tropic.Op.sub q6 q3 (Q 500000000))) }) 3 (Q 500000000) 9 rfl rfl
                                                 have q22 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v q2) (Q 500000000)) (Q 509999999))
                                                 have q23 := Tropic.Mag.weak _ _ _ q20 _ _ q21 _ _ q14 (Tropic.Step.cost_lb q6 (Q 500000000)) (Tropic.Step.cmp_z _ _ _ _ q19) q22
                                                 have q25 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q11) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6
                                                                                       (Q 500000000)) fun h => Q 500000000)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q6 (Q 509999999))
                                                   (Tropic.fork q6 6 (fun h => q13) fun h => Tropic.Op.sub q6 q3 (Q 500000000))) }) 7 (Tropic.Op.sub q6 q3 (Q 500000000)) 9 rfl rfl
                                                 have q26 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q3 _) (@QN_cast _))
                                                 have q36 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q11) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6
                                                                                       (Q 500000000)) fun h => Q 500000000)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q6 (Q 509999999))
                                                   (Tropic.fork q6 6 (fun h => q13) fun h => Tropic.Op.sub q6 q3 (Q 500000000))) }) 0 q11 9 rfl rfl
                                                 have q37 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q11) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6
                                                                                       (Q 500000000)) fun h => Q 500000000)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q6 (Q 509999999))
                                                   (Tropic.fork q6 6 (fun h => q13) fun h => Tropic.Op.sub q6 q3 (Q 500000000))) }) 1 q3 9 rfl rfl
                                                 have q38 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q11) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6
                                                                                    (Q 500000000)) fun h => Q 500000000)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q6 (Q 509999999))
                                                   (Tropic.fork q6 6 (fun h => q13) fun h => Tropic.Op.sub q6 q3 (Q 500000000))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                   (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 9 1))))))) 9 rfl rfl
                                                 have q40 := @Nat.le_of_ble_eq_true (Nat.succ 500000000) 509999999 rfl
                                                 have q41 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 500000000) (Q 509999999) q11) (@Iff.refl _) (Q_gap q40)
                                                 have q42 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q11) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6
                                                                                       (Q 500000000)) fun h => Q 500000000)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q6 (Q 509999999))
                                                   (Tropic.fork q6 6 (fun h => q13) fun h => Tropic.Op.sub q6 q3 (Q 500000000))) }) 4 (Q 509999999) 9 rfl rfl
                                                 have q43 := Tropic.spot_intro q6 ({ base := 9, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q11) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6
                                                                                       (Q 500000000)) fun h => Q 500000000)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q6 (Q 509999999))
                                                   (Tropic.fork q6 6 (fun h => q13) fun h => Tropic.Op.sub q6 q3 (Q 500000000))) }) 5 (Tropic.Step.cost q6 (Q 509999999)) 9 rfl rfl
                                                 have q44 := Tropic.Mag.weak _ _ _ q20 _ _ q42 _ _ q43 (Tropic.Step.cost_lb q6 (Q 509999999)) (Tropic.Step.cmp_z _ _ _ _ q41) q22
                                                 have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 _ _ _ _ (@Tropic.spot_intro q6 _ 5 _ 9 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q15)) _ q44
                                                 have q46 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ q36)) _ q45
                                                 have q47 := Tropic.checked q6 ({ base := 9, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q11) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6
                                                                                    (Q 500000000)) fun h => Q 500000000)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q6 (Q 509999999))
                                                   (Tropic.fork q6 6 (fun h => q13) fun h => Tropic.Op.sub q6 q3 (Q 500000000))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                   (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5))
                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 4))))))) 9 rfl rfl
                                                 have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ q42 q41 q12 _ q46 q47
                                                 have q49 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 509999999) q13 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Slack_growth _)))
                                                 have q52 := fun (q50 : Tropic.Good q6 false false q13) => @Iff.mp (0 < q13) (¬Tropic.Good q6 true true q13) (Tropic.Op.ltNot q6 q8 q13) (@And.left _ _ (@Slack_growth _))
                                                   (Tropic.Step.of_zero q6 q13 true q50)
                                                 have q53 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 6 q13 9 rfl rfl) _ _ q36 (@And.right _ _ (@SlackS_cmp _)) q52 (@Tropic.Mag.leftMark q6 _ _ _
                                                   (Tropic.Mag.leftMark _ _ _ _ q15))
                                                 have q54 := Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ (@Tropic.spot_intro q6 _ 6 q13 9 rfl rfl) q49 q12 _ q53 (@Tropic.checked q6 _ _ 9 rfl rfl)
                                                 have q56 := fun (q1 : ¬Scale.Mod q2 q3) => have q31 := (fun (q29 : Tropic.Good q6 true true q3) => have q30 := (Tropic.Step.sign_zero q6 q3 (trop_hnatCast (QN 500000000)) q29 :);
                                                   (Tropic.Step.cmp_z q6 (Scale.v q2) q3 q11 q1 q30 :) :); have q33 := (fun (q24 : ¬Tropic.Cmp q6 q20 q3 (Q 500000000)) => have q27 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q21 q24) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 7))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q25 q26) :);
                                                   have q28 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 _ _ q3 _ (@Tropic.Lin.radd q6 _ _ _ (@Tropic.spot_intro q6 _ 7 _ 9 rfl rfl) _ _ q21 q3 _
                                                   (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) (@Tropic.Op.subRow q6 q3 _))) _ q27 :); (Tropic.Lin.finish q6
                                                   ({ base := 9, env := Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q11) fun h => q3) (Tropic.fork q6 2 (fun h => Tropic.Step.cost q6 (Q 500000000)) fun h => Q 500000000))
                                                        (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Q 509999999) fun h => Tropic.Step.cost q6 (Q 509999999)) (Tropic.fork q6 6 (fun h => q13) fun h => Tropic.Op.sub q6 q3
                                                   (Q 500000000))) }) true q3 true (Tropic.Pack.spot (Nat.pow 9 1)) (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 9 7)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 9 7))))) q28 0 (@Tropic.checked q6 _ _ 9 rfl rfl) q31 :) :); have q34 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 _ 1 q3 9 rfl rfl) _ _ q21
                                                   (Classical.byContradiction q33) (Tropic.Step.cmp_z q6 (Scale.v q2) q3 q11 q1) q22 :); have q35 := (Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q23 _ q34) :);
                                                   have q39 := (Tropic.Mag.forceOut _ _ _ _ _ _ q36 _ _ q37 q1 q12 _ q35 q38 :); have q55 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q39 q48) q54 :);
                                                   (Tropic.Mag.finish _ _ q55 :)
                                                 exact Classical.byContradiction q56)

end OAI.NumberTheory.EllipticRank.Casting
