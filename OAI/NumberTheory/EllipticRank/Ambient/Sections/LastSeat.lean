-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.EllipticRank.Ambient.Sections.NightSky

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square
set_option synthInstance.maxSize 4096

open NSA Growth HX ScaleSeq
open Gate Gems FQ
open scoped Performance
set_option allowUnsafeReducibility true
attribute [local reducible] HX.Knobs.prod HX.Knobs.pi FQ.Input.pair FQ.Input.pairShape FQ.Input.reg
  FQ.Input.many Performance.padWire Performance.rawWire snapshot
  Program.script Scenery.theater

namespace Run
variable (z : Run)

open StageSize (rolls)

lemma rolls_size : z.G.Mod rolls ∧ (1 ≺ₐ[z.cfg.d.v] (rolls : ℝˢ)) := by
  change z.v.level.Mod _ ∧ _
  have e : z.cfg.bar = StageSize.R.v := z.facts.1
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : (Hy ℝ) := hnatCast rolls
   have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
   let q5 := Tropic.Step.two q4
   let q6 := Scale.v (View.level z.v)
   let q7 := Tropic.Step.one q4
   have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q9 := And.left (Settings.on_sharp ((cfg z).toSettings))
   have q10 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q6 q7) (Iff.refl (¬Grow 2 (Scale.v (cfg z).sharp) 1)) q9
   have q11 := And.right (Settings.on_sharp ((cfg z).toSettings))
   have q12 := Tropic.Step.cmp_link q4 q6 q6 q7 q11 (Tropic.Step.cmp_z _ _ _ _ q10)
   let q15 := Q 500000000
   let q16 := (cfg z).bar
   let q17 := Tropic.Step.cost q4 (Scale.v (EjS 17))
   let q18 := Q 510000000
   let q19 := Ej 0
   let q20 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 8 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q7) fun h => q15) (Tropic.fork q4 2 (fun h => q2) fun h => q16)) (Tropic.fork q4 5 (Tropic.fork q4 4
                                      (fun h => Tropic.Step.cost q4 (Scale.v StageSize.R)) fun h => Scale.v StageSize.R) (Tropic.fork q4 6 (fun h => Scale.v (cfg z).h) (Tropic.fork q4 7 (fun h => Tropic.Op.sub q4 q2 q15) fun h => q17))))
                                      (Tropic.fork q4 13 (Tropic.fork q4 10 (Tropic.fork q4 9 (fun h => Scale.v (EjS 17)) fun h => Tropic.Step.cost q4 q15) (Tropic.fork q4 11 (fun h => q18) (Tropic.fork q4 12 (fun h =>
     Tropic.Step.cost q4 q19) fun h => q19))) (Tropic.fork q4 15 (Tropic.fork q4 14 (fun h => Ej 17) fun h => 2) (Tropic.fork q4 16 (fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 17))) (Tropic.fork q4 17 (fun h => Tropic.Op.sub q4 q19 q18)
     fun h => Tropic.Op.sub q4 q16 (Scale.v StageSize.R))))) }
   have q21 := Tropic.spot_intro q4 q20 10 (Tropic.Step.cost q4 q15) 11 rfl rfl
   have q22 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q6 q15) q19)
   have q23 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q22)
   have q24 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 0 q7 11 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q21 q23)
   have q25 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 500000000 rfl
   have q26 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 400000000) q15 q7) (@Iff.refl _) (Q_gap q25)
   have q27 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q6 q15) q19)
   have q28 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q20 1 q15 11 rfl rfl) _ _ q21 (Tropic.Step.cost_lb q4 q15) (Tropic.Step.cmp_z _ _ _ _ q26) q27
   have q31 := Tropic.spot_intro q4 q20 7 (Tropic.Op.sub q4 q2 q15) 11 rfl rfl
   have q32 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q2 q15) (@QN_cast _))
   have q37 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 _ _ q31 q15 _ (Tropic.spot_intro q4 q20 1 q15 11 rfl rfl) q2 _ (Tropic.spot_intro q4 q20 2 q2 11 rfl rfl) (@Tropic.Op.subRow q4 q2 q15)))
   have q39 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q2 q15) (@QN_cast _))
   have q42 := fun (q36 : ¬Tropic.Cmp q4 q5 q15 q2) => have q38 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q20 2 q2 11 rfl rfl) q36 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 2))) q38 (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q31 q39) :);
     (Tropic.Lin.finish q4 q20 true q15 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q20 1 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7))
        (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 7))))
        (Tropic.Lin.plus _ _ _ _ _ q37 _ q40) 0 (@Tropic.checked q4 q20 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q15) (@And.left _ _ (@Q_large _))) :)
   have q45 := fun (q35 : Tropic.Good q4 true true q2) => have q43 := (Tropic.Step.sign_zero q4 q2 (trop_hnatCast (QN 500000000)) q35 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q26) q43 :)
   have q47 := fun (q29 : ¬Tropic.Cmp q4 q5 q2 q15) => have q30 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q20 1 q15 11 rfl rfl) q29 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 1))) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q31 q32) :); have q34 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q20 _ q2 _ (@Tropic.Lin.radd q4 q20 _ _
     (@Tropic.spot_intro q4 q20 7 _ 11 rfl rfl) q15 _ (Tropic.spot_intro q4 q20 1 q15 11 rfl rfl) q2 _ (Tropic.spot_intro q4 q20 2 q2 11 rfl rfl) (@Tropic.Op.subRow q4 q2 q15))) _ q33 :);
     (Tropic.Lin.finish q4 q20 true q2 true (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q4 q20 2 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.Pack.spot
        (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 7))))) q34 0
        (@Tropic.checked q4 q20 _ 11 rfl rfl) q45 :)
   have q48 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q26)
   have q49 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 2 q2 11 rfl rfl) _ _ (Tropic.spot_intro q4 q20 1 q15 11 rfl rfl) (Classical.byContradiction q47) q48 q27
   have q50 := Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q28 _ q49)
   have q53 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q4 q20 _ (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 17 _ 11 rfl rfl) q18 _ (Tropic.spot_intro q4 q20 11 q18 11 rfl rfl) q19 _
     (Tropic.spot_intro q4 q20 13 q19 11 rfl rfl) (@Tropic.Op.subRow q4 q19 q18)))
   have q55 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q19 q18)) (Tropic.Op.eqSub q4 q19 q18) (And.left (And.right (Ej_trigger 0)))
   have q56 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q4 q20 17 _ 11 rfl rfl) (Tropic.Step.of_zero _ _ false q55)
   have q59 := fun (q52 : ¬Tropic.Promo q4 true q18 q19) => have q54 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q20 13 q19 11 rfl rfl) q52 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 13))) q54 (Tropic.Pack.spot (Nat.pow 11 17)) q56 :); (Tropic.Lin.finish q4 q20 true q18 true (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.spot_intro q4 q20 11 q18 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 17)) (Tropic.Pack.spot (Nat.pow 11 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13)))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))) (Tropic.Pack.spot (Nat.pow 11 17)))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q57) 0
                                                                         (@Tropic.checked q4 q20 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q18) (@And.left _ _ (@Q_large _))) :)
   have q60 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59)
   have q61 := @Nat.le_of_ble_eq_true (Nat.succ 500000000) 510000000 rfl
   have q62 := @Iff.mp _ (¬Tropic.Cmp q4 q15 q18 q7) (@Iff.refl _) (Q_gap q61)
   have q63 := Tropic.Step.cmp_link _ q5 _ _ q60 (Tropic.Step.cmp_z _ _ _ _ q62)
   have q64 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q20 13 q19 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q20 12 _ 11 rfl rfl) (Tropic.Step.cost_lb q4 q19) q63 q27
   have q65 := Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.weak q4 q20 _ q5 q18 _ (Tropic.spot_intro q4 q20 11 q18 11 rfl rfl) q19 _ (Tropic.spot_intro q4 q20 13 q19 11 rfl rfl) q60 (Tropic.Step.cmp_z _ _ _ _ q62) q27)
   have q66 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q20 _ _ (@Tropic.Mag.ofUnit q4 q20 _ _ (@Tropic.Mag.ofOne q4 q20 _ (Tropic.spot_intro q4 q20 0 q7 11 rfl rfl))) _ (@Tropic.Mag.marked q4 q20 _ q19 _
     (@Tropic.spot_intro q4 q20 12 _ 11 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ q19 q22))) _ q65
   have q67 := Tropic.checked q4 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 13))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))))))) 11 rfl rfl
   have q68 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q20 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q20 11 q18 11 rfl rfl) q62 q12 _ q66 q67
   have q69 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
   have q70 := @Iff.mp _ (¬Tropic.Cmp q4 q19 (Ej 17) q7) (@Iff.refl _) q69
   have q71 := Tropic.spot_intro q4 q20 9 (Scale.v (EjS 17)) 11 rfl rfl
   have q73 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q4 q20 _ (@Tropic.Lin.rscale q4 q20 _ _ (@Tropic.spot_intro q4 q20 15 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q4 q20 0 q7 11 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
     (@Tropic.Lin.radd q4 q20 _ _ (@Tropic.spot_intro q4 q20 16 _ 11 rfl rfl) _ _ q71 _ _ (@Tropic.spot_intro q4 q20 15 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
   have q74 := Tropic.spot_intro q4 q20 16 (Tropic.Op.sub q4 2 (Scale.v (EjS 17))) 11 rfl rfl
   have q75 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v (EjS 17)))) (Tropic.Op.leSub q4 2 (Scale.v (EjS 17))) (Scale.two_le (EjS 17))
   have q78 := fun (q72 : ¬Tropic.Promo q4 true q7 (Scale.v (EjS 17))) => have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q71 q72) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 16))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q74 q75) :); (Tropic.Lin.finish q4 q20 true q7 true (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q4 q20 0 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 15)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                           (Nat.pow 11 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 16)) (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 11 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 11 16))))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q76) 1 (@Tropic.checked q4 q20 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
   have q79 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q78)
   have q80 := Tropic.Mag.weak _ _ _ _ _ _ q71 _ _ (Tropic.spot_intro q4 q20 0 q7 11 rfl rfl) (And.left (View.range z.v)) (Tropic.Step.cmp_link _ q5 _ _ q79 q12) (@Tropic.Mag.leftMark q4 _ q6 q15 (Tropic.Mag.leftMark _ _ _ _ q22))
   have q82 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q20 0 q7 11 rfl rfl)
   have q83 := Tropic.Mag.ofUnit _ _ q19 _ (Tropic.Mag.negUnit _ _ _ q82)
   have q86 := fun (q84 : Tropic.Good q4 false false q17) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q84)
   have q91 := fun (q81 : Tropic.Cmp q4 q5 q17 q7) => have q87 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 8 q17 11 rfl rfl) _ _ (Tropic.spot_intro q4 q20 0 q7 11 rfl rfl) q81 q86 (Tropic.Mag.twoMark q4 q19) :);
     have q88 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q20 8 q17 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q83 _ q87) (@Tropic.checked q4 q20 _ 11 rfl rfl) :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q4 q20 14 (Ej 17) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q20 0 q7 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q70) q88 :); have q90 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q4 q20 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q20 14 (Ej 17) 11 rfl rfl) q70 q12 _ q89 (@Tropic.checked q4 q20 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q90 :)
   have q92 := Tropic.Mag.weak _ _ _ q5 _ _ (Tropic.spot_intro q4 q20 8 q17 11 rfl rfl) _ _ q71 (Tropic.Step.cost_ub _ _ q91) q86 q27
   have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q20 _ _ (@Tropic.Mag.negUnit q4 q20 _ (@Tropic.Mag.ofOne q4 q20 _ (Tropic.spot_intro q4 q20 0 q7 11 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q80 _ q92)
   have q94 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q20 8 q17 11 rfl rfl) _ q93 (@Tropic.checked q4 q20 _ 11 rfl rfl)
   have q95 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 14 (Ej 17) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q20 0 q7 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q70) q94
   have q96 := Tropic.checked q4 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 14))))) 11 rfl rfl
   have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q20 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q20 14 (Ej 17) 11 rfl rfl) q70 q12 _ q95 q96
   have q99 := fun (q14 : ¬Tropic.Cmp q4 q6 q2 q7) => have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q4 _ 2 q2 11 rfl rfl) q14 q12 _ q50
     (@Tropic.checked q4 q20 _ 11 rfl rfl) :); have q98 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q51 q68) q97 :); (Tropic.Mag.finish _ _ q98 :)
   have q102 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Q 400000000) (Scale.v (Params.d (cfg z)))) (Scale.v StageSize.R))
   have q103 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q102)
   have q106 := Tropic.checked q4 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
   have q108 := Tropic.spot_intro q4 q20 5 (Scale.v StageSize.R) 11 rfl rfl
   have q109 := Tropic.spot_intro q4 q20 4 (Tropic.Step.cost q4 (Scale.v StageSize.R)) 11 rfl rfl
   have q111 := Tropic.spot_intro q4 q20 18 (Tropic.Op.sub q4 q16 (Scale.v StageSize.R)) 11 rfl rfl
   have q112 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q16 _) e)
   have q115 := And.right (And.right (Settings.gaps ((cfg z).toSettings)))
   have q116 := @Iff.mp (0 < q16) (¬Tropic.Good q4 true true q16) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q16) (And.left q115)
   have q118 := fun (q110 : ¬Tropic.Promo q4 true q16 (Scale.v StageSize.R)) => have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q108 q110) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 18))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q111 q112) :); have q114 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q20 _ q16 _ (@Tropic.Lin.radd q4 q20 _ _
     (@Tropic.spot_intro q4 q20 18 _ 11 rfl rfl) _ _ q108 q16 _ (Tropic.spot_intro q4 q20 3 q16 11 rfl rfl) (@Tropic.Op.subRow q4 q16 _))) _ q113 :);
     (Tropic.Lin.finish q4 q20 true q16 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q4 q20 3 q16 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 18)) (Tropic.Pack.spot
        (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 18))))) q114 0
        (@Tropic.checked q4 q20 _ 11 rfl rfl) q116 :)
   have q119 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q118)
   have q120 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (cfg z).u) q16 q7) (@Iff.refl _) (@And.left _ _ (And.right (Settings.gaps ((cfg z).toSettings))))
   have q121 := Tropic.Step.cmp_link _ q5 _ _ q119 (Tropic.Step.cmp_z _ _ _ _ q120)
   have q122 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Q 400000000) (Scale.v (Params.d (cfg z)))) (Scale.v StageSize.R))
   have q123 := Tropic.Mag.weak _ _ _ q5 _ _ q108 _ _ q109 (Tropic.Step.cost_lb q4 (Scale.v StageSize.R)) q121 q122
   have q124 := Tropic.Mag.plus _ _ _ _ q123 _ (@Tropic.Mag.weak q4 q20 _ q5 q16 _ (Tropic.spot_intro q4 q20 3 q16 11 rfl rfl) _ _ q108 q119 (Tropic.Step.cmp_z _ _ _ _ q120) q122)
   have q125 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q20 _ _ (@Tropic.Mag.ofUnit q4 q20 _ _ q82) _ (@Tropic.Mag.marked q4 q20 _ _ _ (@Tropic.spot_intro q4 q20 4 _ 11 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ q102))) _ q124
   have q126 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q20 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q4 q20 3 q16 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Params.gaps_d _))) q12 _ q125
     (@Tropic.checked q4 q20 _ 11 rfl rfl)
   have q127 := Tropic.spot_intro q4 q20 6 (Scale.v (cfg z).h) 11 rfl rfl
   have q128 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v StageSize.R) (Scale.v (cfg z).h) q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
   have q129 := Tropic.Mag.weak _ _ _ _ _ _ q127 _ _ (Tropic.spot_intro q4 q20 0 q7 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q128) (@Tropic.Mag.leftMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q102))
   have q130 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q20 0 q7 11 rfl rfl) _ _ q127 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) q12 _ q129 (@Tropic.checked q4 q20 _ 11 rfl rfl)
   have q132 := fun (q1 : ¬(Scale.Mod (View.level z.v) q2 ∧ Much (Scale.v (Params.d (cfg z))) 1 q2)) => have q101 := (fun (q13 : ¬Tropic.Cmp q4 (Scale.v (Params.d (cfg z))) q2 q7) => have q100 := (@And.intro (Scale.Mod (View.level z.v) q2)
     (Much (Scale.v (Params.d (cfg z))) 1 q2) (Classical.byContradiction q99) (@Iff.mpr _ _ (@Iff.refl _) q13) :); (q1 q100 :) :); have q104 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q20 2 q2 11 rfl rfl) _ _
     (Tropic.spot_intro q4 q20 0 q7 11 rfl rfl) (Classical.byContradiction q101) q48 q103 :); have q105 := (Tropic.Mag.plus _ _ _ _ q104 _ (@Tropic.Mag.weak q4 q20 _ q5 q15 _ (Tropic.spot_intro q4 q20 1 q15 11 rfl rfl) q2 _
     (Tropic.spot_intro q4 q20 2 q2 11 rfl rfl) (Classical.byContradiction q42) (Tropic.Step.cmp_z _ _ _ _ q26) (@Tropic.Mag.twoMark q4 _)) :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q20 0 q7 11 rfl rfl) _ _
     (Tropic.spot_intro q4 q20 1 q15 11 rfl rfl) q26 q12 _ q105 q106 :); have q131 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q107 q126) q130 :); (Tropic.Mag.finish _ _ q131 :)
   exact Classical.byContradiction q132)

variable [z.toPlayhouse.OffBook]

/-- Wire dimension budget in terms of number of rolls. -/
lemma wire_cap (X : z.C.Zone z.String) :
    X.dim ≤ z.G.res rolls * z.base.unit := by
  rw [z.unit, ← Scale.res_mul z.rolls_size.1 z.strings_spec.2.2]
  refine (z.press.vol_bound X).trans ?_
  rw [z.gaugeVol]
  change z.G.res (z.strings * z.widthTape) ≤ _
  rw [mul_comm]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Playhouse.widthTape z.toPlayhouse
   let q3 := Scale.res (G z) (q2 * strings z)
   let q4 : (Hy ℝ) := hnatCast rolls
   let q5 := q4 * strings z
   let q6 := Scale.res (G z) q5
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q10 := Tropic.Op.inv q8 2
   have q11 := Tropic.Op.flipMul q8 q4 q10 (q4 / 2) (Tropic.Op.divRow q8 q4 2)
   have q12 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q8 2)
   let q13 := Tropic.Step.one q8
   let q14 := Scale.R.val q3
   let q15 := q2 * strings z - q14
   let q16 := Scale.R.val q6
   let q17 := Tropic.Op.sub q8 q14 q16
   let q18 := q5 - q16
   let q19 : (Tropic.Basis q8) := { base := 17, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q4 / 2) fun h => q4) (Tropic.fork q8 2 (fun h => Tropic.Op.sub q8 (q4 / 2) q2) fun h => q2))
                                      (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => Tropic.Op.sub q8 q2 q4) fun h => q13) (Tropic.fork q8 6 (fun h => q2 * strings z) fun h => strings z))) (Tropic.fork q8 11 (Tropic.fork q8 9
     (Tropic.fork q8 8 (fun h => q15) fun h => q17) (Tropic.fork q8 10 (fun h => q16) fun h => q14)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => Tropic.Op.sub q8 (q2 * strings z) q5) fun h => q5) (Tropic.fork q8 14 (fun h => q18)
     (Tropic.fork q8 15 (fun h => q10) fun h => Tropic.Op.sub q8 q13 (strings z))))) }
   have q20 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q8 q19 0 (q4 / 2) 17 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q4 17 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q11 q12)
   have q21 := Tropic.Lin.rzPlus _ _ _ q20 _ (@Tropic.Lin.rzTimes q8 q19 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 2 _ 17 rfl rfl) q2 _ (@Tropic.spot_intro q8 q19 3 q2 17 rfl rfl) _ _ (Tropic.spot_intro q8 q19 0
     (q4 / 2) 17 rfl rfl) (@Tropic.Op.subRow q8 _ q2)) 2)
   let q24 := Tropic.Step.two q8
   let q26 := Scale.v (G z)
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 q17 _ (Tropic.spot_intro q8 q19 9 q17 17 rfl rfl) q16 _ (@Tropic.spot_intro q8 q19 10 q16 17 rfl rfl) q14 _
     (@Tropic.spot_intro q8 q19 11 q14 17 rfl rfl) (@Tropic.Op.subRow q8 q14 q16))) _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 12 _ 17 rfl rfl) q5 _ (@Tropic.spot_intro q8 q19 13 q5 17 rfl rfl) _ _
     (@Tropic.spot_intro q8 q19 6 _ 17 rfl rfl) (@Tropic.Op.subRow q8 _ q5))
   have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q19 14 q18 17 rfl rfl) _ _ (Tropic.spot_intro q8 q19 10 q16 17 rfl rfl) _ _ (Tropic.spot_intro q8 q19 13 q5 17 rfl rfl) (Tropic.Op.subRow q8 q5 q16)
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.radd q8 q19 q15 _ (Tropic.spot_intro q8 q19 8 q15 17 rfl rfl) q14 _ (@Tropic.spot_intro q8 q19 11 q14 17 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 6 _ 17 rfl rfl)
     (@Tropic.Op.subRow q8 _ q14))) _ q30
   have q32 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q31)
   have q33 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   have q34 := @IsOrderedRing.toMulPosMono _ _ _ (@IsStrictOrderedRing.toIsOrderedRing _ _ _ q33)
   have q35 := @instZeroLEOneClassHy _ _ _ _ Real.instZeroLEOneClass
   have q36 := LE.le.trans (@zero_le_one _ _ _ _ q35) (@And.left _ _ (@strings_spec z))
   have q37 := @mul_le_mul_of_nonneg_right _ _ _ _ _ _ _ q34 (@And.right _ _ (@Playhouse.tape _ qi1)) q36
   have q38 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (q2 * strings z) q5)) (@Tropic.Op.leSub q8 _ q5) q37
   have q39 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q8 q19 12 _ 17 rfl rfl) q38
   have q40 := Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))) q39
   have q44 := And.left (Settings.on_sharp ((cfg z).toSettings))
   have q45 := @Iff.mp _ (¬Tropic.Cmp q8 q24 q26 q13) (Iff.refl (¬Grow 2 (Scale.v (cfg z).sharp) 1)) q44
   have q46 := And.right (Settings.on_sharp ((cfg z).toSettings))
   have q47 := Tropic.Step.cmp_link q8 q26 q26 q13 q46 (Tropic.Step.cmp_z _ _ _ _ q45)
   have q48 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q19 5 q13 17 rfl rfl)
   have q49 := Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q48)
   have q50 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v (Params.d (cfg z))) q4 q13) (@Iff.refl _) (@And.right _ _ (@rolls_size z))
   have q51 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 1 q4 17 rfl rfl) _ _ (Tropic.spot_intro q8 q19 5 q13 17 rfl rfl) (@And.left _ _ (@rolls_size z)) (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Mag.rootMark q8 q26)
   have q52 := Tropic.spot_intro q8 q19 7 (strings z) 17 rfl rfl
   have q54 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus q8 q19 _ (@Tropic.Lin.rzNeg q8 q19 _ (@Tropic.Lin.rscale q8 q19 q10 _ (Tropic.spot_intro q8 q19 15 q10 17 rfl rfl) q13 _
     (Tropic.spot_intro q8 q19 5 q13 17 rfl rfl) 2 1 q12)) _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 16 _ 17 rfl rfl) _ _ q52 q13 _ (Tropic.spot_intro q8 q19 5 q13 17 rfl rfl) (@Tropic.Op.subRow q8 q13 _)))
   have q55 := Tropic.spot_intro q8 q19 16 (Tropic.Op.sub q8 q13 (strings z)) 17 rfl rfl
   have q56 := @Iff.mp (1 ≤ strings z) (Tropic.Good q8 true true (Tropic.Op.sub q8 q13 (strings z))) (Tropic.Op.leSub q8 q13 (strings z)) (@And.left _ _ (@strings_spec z))
   have q59 := fun (q53 : ¬Tropic.Promo q8 true q10 (strings z)) => have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q52 q53) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 16))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q55 q56) :); (Tropic.Lin.finish q8 q19 true q10 true (Tropic.Pack.spot (Nat.pow 17 15)) (Tropic.spot_intro q8 q19 15 q10 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 15)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                          (Nat.pow 17 5)) 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 16)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                          (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16)))))
                                                                          (Tropic.Lin.plus _ _ _ _ _ q54 _ q57) 1 (@Tropic.checked q8 q19 _ 17 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q12) :)
   have q60 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q59)
   have q63 := fun (q61 : Tropic.Good q8 false false q10) => Tropic.Op.scalePos _ _ _ _ q12 (Tropic.Step.of_zero _ _ true q61)
   have q64 := Tropic.Mag.weak _ _ _ _ _ _ q52 _ _ (Tropic.spot_intro q8 q19 5 q13 17 rfl rfl) (And.right (@And.right _ _ (@strings_spec z))) (Tropic.Step.cmp_link _ q24 _ _ q60 q63) (Tropic.Mag.rootMark q8 q26)
   have q65 := Tropic.Mag.plus _ _ _ _ q64 _ (@Tropic.Mag.ofUnit q8 q19 q26 _ (@Tropic.Mag.ofMul q8 q19 q4 _ (Tropic.spot_intro q8 q19 1 q4 17 rfl rfl) _ _ q52 q5 _ (Tropic.spot_intro q8 q19 13 q5 17 rfl rfl) rfl
     (@Tropic.Step.prod_nz q8 q4 _ q5 rfl (Tropic.Step.cmp_z _ _ _ _ q50) (Tropic.Step.cmp_link _ q24 _ _ q60 q63))))
   have q66 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q51) _ q65
   have q68 := fun (q43 : ¬Tropic.Cmp q8 q26 q5 q13) => have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 5 q13 17 rfl rfl) _ _ (Tropic.spot_intro q8 q19 13 q5 17 rfl rfl) q43 q47 _ q66
     (@Tropic.checked q8 q19 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :)
   have q69 := Tropic.Op.impApp _ _ (@Scale.res_approx (G z) q5) (Classical.byContradiction q68)
   have q70 := @Iff.mp _ (¬Tropic.Cmp q8 q26 q13 q18) (@Iff.refl _) q69
   have q108 := Tropic.spot_intro q8 q19 4 (Tropic.Op.sub q8 q2 q4) 17 rfl rfl
   have q109 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 q2 q4)) (Tropic.Op.leSub q8 q2 q4) (@And.right _ _ (@Playhouse.tape _ qi1))
   have q116 := Tropic.spot_intro q8 q19 2 (Tropic.Op.sub q8 (q4 / 2) q2) 17 rfl rfl
   have q117 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 (q4 / 2) q2)) (Tropic.Op.leSub q8 (q4 / 2) q2) (@And.left _ _ (@Playhouse.tape _ qi1))
   have q118 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q116 q117) 2
   have q122 := fun (q120 : Tropic.Good q8 true true q4) => have q121 := (Tropic.Step.sign_zero q8 q4 (trop_hnatCast (QN 500000000)) q120 :); (Tropic.Step.cmp_z _ _ _ _ q50 q121 :)
   have q123 := Tropic.checked q8 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 17 1)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) 2)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) 2))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 1))) 1))) 17 rfl rfl
   have q125 := fun (q1 : ¬q3 ≤ q6) => have q73 := (fun (q71 : Tropic.Good q8 false false q17) => have q72 := (@Iff.mpr _ (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q14 q16) (Tropic.Step.of_zero _ _ true q71) :); (q1 (Iff.mpr
     (@RTrop.le (G z) q3 q6) q72) :) :); have q79 := (fun (q76 : q14 = q16) => have q77 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q14 q16) q76) :); have q78 := (@Iff.mpr _ (Tropic.Good q8 true true q17)
     (Tropic.Op.leSub q8 q14 q16) q77 :); (q1 (Iff.mpr (@RTrop.le (G z) q3 q6) q78) :) :); have q80 := (Tropic.Op.impApp _ _ (@Scale.R.gap (G z) q3 q6) (Iff.mpr (@Iff.refl _) q79) :); have q82 := (fun (q75 : ¬Tropic.Cmp q8 q26 q13 q17) =>
     @Iff.mp _ (¬¬Grow q26 1 (q14 - q16)) (@Iff.refl _) q80 (@Iff.mpr _ _ (@Iff.refl _) q75) :); have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 5 q13 17 rfl rfl) _ _ (Tropic.spot_intro q8 q19 9 q17 17 rfl rfl)
     (Classical.byContradiction q82) q47 (Tropic.Mag.rootMark q8 q26) :); have q86 := (fun (q42 : Tropic.Promo q8 true q17 q18) => have q74 := (Tropic.Step.cmp_link _ q24 _ _ (Tropic.Step.promo_cmp _ _ _ _ q42) q73 :);
     have q84 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q8 q19 9 q17 17 rfl rfl) _ _ (Tropic.spot_intro q8 q19 14 q18 17 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q42) q73 (Tropic.Mag.twoMark q8 q26) :);
     have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 14 q18 17 rfl rfl) _ _ (Tropic.spot_intro q8 q19 5 q13 17 rfl rfl) q70 q74 _ (Tropic.Mag.plus _ _ _ _ q83 _ q84) (@Tropic.checked q8 q19 _ 17 rfl rfl) :);
     (Tropic.Mag.finish _ _ q85 :) :); have q87 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q19 14 q18 17 rfl rfl) q86 :); have q91 := (fun (q89 : Tropic.Good q8 true true q17) => q1 (@Iff.mpr _ _ (@RTrop.le (G z) q3 q6)
     (@Iff.mpr _ _ (Tropic.Op.leSub q8 q14 q16) q89)) :); have q93 := (fun (q28 : ¬Tropic.Promo q8 false q17 q15) => have q41 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q19 8 q15 17 rfl rfl) q28 :);
     have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) q41 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))) q87 :); (Tropic.Lin.finish q8 q19 true q17 true (Tropic.Pack.spot (Nat.pow 17 9))
     (Tropic.spot_intro q8 q19 9 q17 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot
     (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q88) 0 (@Tropic.checked q8 q19 _ 17 rfl rfl) q91 :) :); have q94 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93) :);
     have q96 := (fun (q27 : ¬Tropic.Cmp q8 q26 q13 q15) => have q95 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q19 8 q15 17 rfl rfl) _ _ (Tropic.spot_intro q8 q19 5 q13 17 rfl rfl) q27
     (Tropic.Step.cmp_link _ q24 _ _ q94 q73) _ (@Tropic.Mag.plus q8 q19 q26 _ q83 _ (@Tropic.Mag.weak q8 q19 q26 q24 q17 _ (Tropic.spot_intro q8 q19 9 q17 17 rfl rfl) q15 _ (Tropic.spot_intro q8 q19 8 q15 17 rfl rfl) q94 q73
     (Tropic.Mag.twoMark q8 q26))) (@Tropic.checked q8 q19 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q95 :) :); have q98 := (fun (q25 : Tropic.Cmp q8 q26 (q2 * strings z) q13) => @Iff.mp _ (¬Tropic.Cmp q8 q26 q13 q15) (@Iff.refl _)
     (@Tropic.Op.impApp _ _ (@Scale.res_approx _ _) q25) (Classical.byContradiction q96) :); have q101 := (fun (q99 : Tropic.Good q8 false false q2) => Tropic.Step.cmp_z _ _ _ _ q98 (@Tropic.Step.prod_left q8 q2 _ _ rfl q99) :);
     have q106 := (fun (q23 : Tropic.Cmp q8 q24 q2 q4) => have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q19 3 q2 17 rfl rfl) _ _ (Tropic.spot_intro q8 q19 1 q4 17 rfl rfl) q23 q101 (Tropic.Mag.twoMark q8 q26) :);
     have q103 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q19 q26 _ (@Tropic.Mag.ofMul q8 q19 q2 _ (Tropic.spot_intro q8 q19 3 q2 17 rfl rfl) _ _ q52 _ _ (@Tropic.spot_intro q8 q19 6 _ 17 rfl rfl) rfl
     (@Tropic.Step.cmp_z q8 q26 _ q13 q98))) _ q102 :); have q104 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q49 _ q51) _ (Tropic.Mag.plus _ _ _ _ q64 _ q103) :); have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q8 q19 5 q13 17 rfl rfl) _ _ (@Tropic.spot_intro q8 q19 6 _ 17 rfl rfl) q98 q47 _ q104 (@Tropic.checked q8 q19 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q105 :) :); have q107 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q8 q19 1 q4 17 rfl rfl) q106 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) q107 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))
     (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q108 q109) :); have q111 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q19 _ q2 _ (@Tropic.Lin.radd q8 q19 _ _ (@Tropic.spot_intro q8 q19 4 _ 17 rfl rfl) q4 _
     (Tropic.spot_intro q8 q19 1 q4 17 rfl rfl) q2 _ (Tropic.spot_intro q8 q19 3 q2 17 rfl rfl) (@Tropic.Op.subRow q8 q2 q4))) _ q110 :); have q113 := (fun (q22 : ¬Tropic.Good q8 true true q2) => Tropic.Lin.finish q8 q19 true q2 true
     (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q8 q19 3 q2 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) q111 0 (@Tropic.checked q8 q19 _ 17 rfl rfl) q22 :);
     have q114 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro q8 q19 3 q2 17 rfl rfl) (Classical.byContradiction q113) :); have q115 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q114 2 :);
     have q119 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q21) _ (Tropic.Lin.plus _ _ _ _ _ q115 _ q118) :);
     (Tropic.Lin.finish q8 q19 true q4 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q8 q19 1 q4 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 2)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 17 0)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) 2))) q119 0 q123 q122 :)
   exact Classical.byContradiction q125)

lemma roll_pattern : (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => ℕ) (fun ρ => (delta% ρ.2).dial.k) (Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty (delta% z.toPlayhouse.1))
  (fixed ℕ) (by
                         (set_option backward.isDefEq.respectTransparency false in
                          have q8 := fun (q1 : ShelfModel.Stage) => have q6 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q4 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q2
                            (@Transfer.Prog.models_empty q1) q3 :); have q5 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.dial.k) _ (fixed ℕ) _ q4 (@Transfer.tr_std q1 Type ℕ) :); (Transfer.doneBase q1 _ q5 :) :);
                            (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q6 :)
                          exact Transfer.doneClose _ _ q8))) = logUnit z.cfg.n * rolls := by
  have n : z.cfg.n = Pitch.n := z.size.n
  rw [n]
  exact Eq.trans (by (suffices q0 : ∀ (P : Production), P.dial.k = P.dial.k from (by
                         set_option backward.isDefEq.respectTransparency false in
                         have q13 := fun (q6 : ShelfModel.Stage) => have q11 := (fun (q7 : ShelfModel.Sample → Production) (q8 : Rep q6 z.p q7) => have q9 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q7
                           (@Transfer.Prog.models_empty q6) q8 :); have q10 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.dial.k) _ (fixed ℕ) _ q9 (@Transfer.tr_std q6 Type ℕ) :); (Transfer.doneBase q6 _ q10 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q6 (Type 2) Production) q11 :)
                         let q19 := Transfer.Prog.push PUnit.{1} (fun ρ => Production) (fixed Production) Transfer.Prog.empty z.p
                         have q27 := fun (q20 : ShelfModel.Stage) => have q25 := (fun (q21 : ShelfModel.Sample → Production) (q22 : Rep q20 z.p q21) => have q23 := (Transfer.Prog.models_push _ (fun ρ => Production)
                           (fixed Production) _ z.p _ q21 (@Transfer.Prog.models_empty q20) q22 :); have q24 := (Transfer.Prog.fits _ (fun ρ => Dial) (fun ρ => ρ.2.dial) _ (fixed Dial) _ q23 (@Transfer.tr_std q20 Type Dial) :);
                           (Transfer.doneBase q20 _ q24 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q20 (Type 2) Production) q25 :)
                         have q28 := Transfer.doneClose _ _ q27
                         have q33 := fun (q16 : ShelfModel.Stage) => have q31 := (fun (q17 : ShelfModel.Sample → Dial) (q18 : Rep q16 (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Dial) (fun ρ => ρ.2.dial) q19
                           (fixed Dial) q28) q17) => have q29 := (Transfer.Prog.models_push _ (fun ρ => Dial) (fixed Dial) _ (Transfer.Prog.read ((_ : PUnit.{1}) × Production) (fun ρ => Dial) (fun ρ => ρ.2.dial) q19 (fixed Dial) q28) _ q17
                           (@Transfer.Prog.models_empty q16) q18 :); have q30 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.k) _ (fixed ℕ) _ q29 (@Transfer.tr_std q16 Type ℕ) :); (Transfer.doneBase q16 _ q30 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q16 Type Dial) q31 :)
                         have q42 := fun (q1 : ShelfModel.Stage) => have q40 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 z.p q2) => have q38 := (fun (q4 : Reidx q1) (q5 : ∀ (i : ShelfModel.Sample), q2 (q4.run i) = q2
                           (q4.run i)) => have q14 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q4.run i)) (@Transfer.Prog.models_empty q4.stage) (Rep.reidx q3 q4) :);
                           have q15 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q13) _ q14 :); have q34 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q33) _ (@Transfer.Prog.models_push _
                           (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q4.stage) (@Transfer.Prog.rep_read _ _ _ _ q19 _ q28 _ q14)) :); have q36 := (fun (q35 : ShelfModel.Sample) => q0 (q2 (q4.run q35)) :);
                           have q37 := (Transfer.finish _ _ (Transfer.tr_eq _ _ _ _ _ _ q15 q34) q36 :); (Transfer.doneBase q4.stage _ q37 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q38 :) :);
                           (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q40 :)
                         exact Transfer.doneClose _ _ q42); intro P); rfl) z.pitch.k

set_option maxHeartbeats 4000000 in
/-- End of physical register: shift by all rolls is zero. -/
lemma roll_end : z.motor.slide (Square.base z.cfg.n ^ rolls) = 0 := by
  rw [GridMotor.slide,z.panel_strut]
  have e := z.roll_pattern
  (suffices q0 : ∀ (P : Production), ∀ (S : Shape (Production.frame P).g), ∀ (F : Production.Panel P S), ∀ (capture : ℕ), (@Eq ℕ P.dial.k (@HMul.hMul ℕ ℕ ℕ _ (@Nat.floor ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (Nat.cast P.dial.n) (@Real.log
     (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ OAI.NumberTheory.RankCircuits.Square.base._proof_1))))) capture)) → @Eq (Shape.Hom S S) (@Production.Panel.strut P S F (@HSMul.hSMul ℕ (Matrix (P.L × Arch P.K)
     (P.L × Arch P.K) ℤ) (Matrix (P.L × Arch P.K) (P.L × Arch P.K) ℤ) _ (@HPow.hPow ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ (Nat.cast (nat_lit 2)) (@Nat.floor ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (Nat.cast P.dial.n) (@Real.log (@OfNat.ofNat ℝ (nat_lit 2)
     (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ OAI.NumberTheory.RankCircuits.Square.base._proof_1)))))) capture) (@OfNat.ofNat (Matrix (P.L × Arch P.K) (P.L × Arch P.K) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix (P.L × Arch P.K) (P.L × Arch P.K) ℤ)
     (@Matrix.one (P.L × Arch P.K) ℤ (fun (a : P.L × Arch P.K) => fun (b : P.L × Arch P.K) => @instDecidableEqProd P.L (Arch P.K) (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) a b) _ _))))) 0 from
     (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := fixed Production
      let q5 := z.toPlayhouse
      let q6 := q5.p
      let q15 := Input.shapes (Playhouse.input q5 z.v)
      let q24 := Transfer.Prog.readType ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape
        (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (Playhouse.wire q5 z.v z.r).val)
      have q25 := thePanel._proof_3 q5 z.v
      have q26 := piPresent q5 z.v
      have q27 := thePanel._proof_6 q5 z.v
      have q39 := fun (q32 : ShelfModel.Stage) => have q37 := (fun (q33 : ShelfModel.Sample → Production) (q34 : Rep q32 q6 q33) => have q35 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ q33
        (@Transfer.Prog.models_empty q32) q34 :); have q36 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.dial.k) _ (fixed ℕ) _ q35 (@Transfer.tr_std q32 Type ℕ) :); (Transfer.doneBase q32 _ q36 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q32 (Type 2) Production) q37 :)
      let q41 := (cfg z).n
      let q42 := logUnit q41
      let q43 := sceneOf q6
      let q78 := Playhouse.chassis q5 z.v z.r
      let q79 := q78.toParams
      let q80 := Square.base q41
      let q81 := q80 ^ rolls
      let q82 : (NSA.Obj.El (Params.intGrid q79)) := q81 • 1
      have q100 := fun (q54 : ShelfModel.Stage) => have q98 := (fun (q55 : ShelfModel.Sample → Production) (q56 : Rep q54 q6 q55) => have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _
        (@Transfer.Prog.models_push q54 (PUnit.{1}) _ q4 _ _ _ q55 (@Transfer.Prog.models_empty q54) q56) :); have q58 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q5 z.v).f) _ (fun i =>
        Production.frame (q55 i)) (@Transfer.Prog.models_empty q54) q57 :); have q59 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q58 :); have q97 := (fun (q60 : Reidx q54) (q61 : (i : ShelfModel.Sample) → Shape
        (Production.frame (q55 (q60.run i))).g) (q62 : Rep q60.stage (String z).val q61) => have q63 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q55 (q60.run i)) (@Transfer.Prog.models_empty q60.stage)
        (Rep.reidx q56 q60) :); have q64 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ ((Playhouse.wire q5 z.v z.r).val) _ q61 q63 q62 :); have q65 := (Transfer.Prog.rep_readType _ (fun ρ =>
        Production.Panel ρ.1.2 ρ.2) _ _ q64 :); have q96 := (fun (q66 : Reidx q60.stage) (q67 : (i : ShelfModel.Sample) → Production.Panel (q55 (q60.run (q66.run i))) (q61 (q66.run i))) (q68 : @Rep (@Reidx.stage (@Reidx.stage q54 q60) q66)
        (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production)
        (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active
        (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (fun (i : ShelfModel.Sample) => Production.Panel (q55 (@Reidx.run q54 q60 (@Reidx.run (@Reidx.stage q54 q60) q66 i))) (q61 (@Reidx.run
        (@Reidx.stage q54 q60) q66 i))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2)
        (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2)
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q25) fun
        (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat
        (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q26) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q27) q67) =>
        have q69 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q43 _ (fun i => (q55 (q60.run (q66.run i))).toScenery) (@Transfer.Prog.models_empty q66.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _
        (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q66.stage) (@Rep.reidx _ q4 _ _ _ (Rep.reidx q56 q60) q66))) :); have q70 := (Transfer.Prog.rep_readType _ (fun ρ =>
        ρ.2.L) _ _ q69 :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ ((cfg z).L) _ (fun i => (q55 (q60.run (q66.run i))).L) (@Transfer.Prog.models_empty q66.stage) q70 :);
        have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_1 q43) _ q69 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ ((cfg z).k) _ (fun i => (q55 (q60.run
        (q66.run i))).toStationField) q71 q72 :); have q74 := (Transfer.Prog.rep_readType _ (fun ρ => Matrix (ρ.1.2 × Arch ρ.2.K) (ρ.1.2 × Arch ρ.2.K) ℤ) _ _ q73 :); have q94 := (fun (q75 : Reidx q66.stage)
        (q76 : (i : ShelfModel.Sample) → Matrix ((q55 (q60.run (q66.run (q75.run i)))).L × Arch (q55 (q60.run (q66.run (q75.run i)))).K) ((q55 (q60.run (q66.run (q75.run i)))).L × Arch (q55 (q60.run (q66.run (q75.run i)))).K) ℤ)
        (q77 : Rep q75.stage q82 q76) => have q83 := (Rep.reidx (Rep.reidx (Rep.reidx q56 q60) q66) q75 :); have q84 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q55 (q60.run (q66.run (q75.run i))))
        (@Transfer.Prog.models_empty q75.stage) q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ ((String z).val) _ (fun i => q61 (q66.run (q75.run i))) q84 (@Rep.reidx _ q15 _ _ _
        (@Rep.reidx _ q15 _ _ q61 q62 q66) q75) :); have q86 := (Rep.reidx q68 q75 :); have q87 := (@Transfer.Prog.models_push.{2, 1} q75.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ =>
        Production.Panel ρ.1.2 ρ.2) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (String z).val)
        (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2)
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q25) fun
        (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat
        (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q26) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q27) (fun i =>
        ⟨⟨PUnit.unit, q55 (q60.run (q66.run (q75.run i)))⟩, q61 (q66.run (q75.run i))⟩) (fun i => q67 (q75.run i)) q85 (Rep.reidx q68 q75) :); have q88 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.2.L × Arch ρ.1.1.2.K)
        (ρ.1.1.2.L × Arch ρ.1.1.2.K) ℤ) (Params.intGrid (cfg z)) _ q82 _ q76 q87 q77 :); have q89 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((feed z).f) _ (fun i => Production.frame (q55 (q60.run (q66.run
        (q75.run i))))) (@Transfer.Prog.models_empty q75.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _
        (@Transfer.Prog.models_empty q75.stage) q83)) :); have q90 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) (Input.shapes (feed z)) _ ((String z).val) _ (fun i => q61 (q66.run (q75.run i))) q89 (Rep.reidx
        (@Rep.reidx _ q15 _ _ q61 q62 q66) q75) :); have q91 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) (Input.shapes (feed z)) _ ((String z).val) _ (fun i => q61 (q66.run (q75.run i))) q90 (Rep.reidx
        (@Rep.reidx _ q15 _ _ q61 q62 q66) q75) :); have q92 := (Transfer.Prog.rep_readType _ (fun ρ => Shape.Hom ρ.1.2 ρ.2) _ _ q91 :); have q93 := (@Transfer.Prog.fits.{2, 0} q75.stage ((ρ : (ρ : (ρ : (_ : PUnit.{1}) × Production) × Shape
        (Production.frame ρ.2).g) × Production.Panel ρ.1.2 ρ.2) × Matrix (ρ.1.1.2.L × Arch ρ.1.1.2.K) (ρ.1.1.2.L × Arch ρ.1.1.2.K) ℤ) (fun ρ => Shape.Hom ρ.1.1.2 ρ.1.1.2) (fun ρ => Production.Panel.strut ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) => Matrix (Prod ρ.1.1.2.L (@Arch ρ.1.1.2.K ρ.1.1.2.field)) (Prod ρ.1.1.2.L (@Arch ρ.1.1.2.K ρ.1.1.2.field)) Int) (Params.intGrid (cfg z)) (Transfer.Prog.push (@Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (String z))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r
        (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val
        (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q25) fun (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat
        (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q26) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q27)) (@HSMul.hSMul
        (NSA.Obj.El (fixed Nat)) (NSA.Obj.El (Params.intGrid (Playhouse.chassis z.toPlayhouse z.v z.r).toParams)) (NSA.Obj.El (Params.intGrid (Playhouse.chassis z.toPlayhouse z.v z.r).toParams)) (@instHSMul (NSA.Obj.El (fixed Nat))
        (NSA.Obj.El (Params.intGrid (Playhouse.chassis z.toPlayhouse z.v z.r).toParams)) (Params.instSMulElFixedNatIntGrid (Playhouse.chassis z.toPlayhouse z.v z.r).toParams)) (@HPow.hPow (NSA.Obj.El (fixed Nat)) (NSA.Obj.El (fixed Nat))
        (NSA.Obj.El (fixed Nat)) (@instHPow (NSA.Obj.El (fixed Nat)) (NSA.Obj.El (fixed Nat)) (@instPowHy Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))) (Square.base (cfg z).n) rolls) (@OfNat.ofNat (NSA.Obj.El
        (Params.intGrid (Playhouse.chassis z.toPlayhouse z.v z.r).toParams)) (nat_lit 1) (@One.toOfNat1 (NSA.Obj.El (Params.intGrid (Playhouse.chassis z.toPlayhouse z.v z.r).toParams)) (Params.instOneElIntGrid
        (Playhouse.chassis z.toPlayhouse z.v z.r).toParams))))) (Input.Map (feed z) (String z) (String z)) (fun i => ⟨⟨⟨⟨PUnit.unit, q55 (q60.run (q66.run (q75.run i)))⟩, q61 (q66.run (q75.run i))⟩, q67 (q75.run i)⟩, q76 i⟩) q88 q92 :);
        (Transfer.doneBase q75.stage _ q93 :) :); (Transfer.discharge _ _ (Params.intGrid (cfg z)) _ _ q74 q94 :) :); (Transfer.discharge _ _ _ _ _ q65 q96 :) :); (Transfer.discharge _ _ q15 _ _ q59 q97 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q54 (Type 2) Production) q98 :)
      have q106 := Params.instSMulElFixedNatIntGrid._proof_1 q79 q81 1
      have q125 := Input.instZeroElMap._proof_1 (Playhouse.input q5 z.v) (Chassis.w q78) (Chassis.w q78)
      have q150 := fun (q1 : ShelfModel.Stage) => have q148 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q6 q2) => have q146 := (fun (q7 : Reidx q1) (q8 : ∀ (i : ShelfModel.Sample), q2 (q7.run i) = q2 (q7.run i)) =>
        have q9 := (Transfer.Prog.rep_read _ _ _ _ _ (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty q7.stage) (@Rep.reidx q1 q4 _ _ q2 q3 q7)) :);
        have q10 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q5 z.v).f) _ (fun i => Production.frame (q2 (q7.run i))) (@Transfer.Prog.models_empty q7.stage) q9 :);
        have q11 := (Transfer.Prog.rep_readType _ (fun ρ => Shape ρ.2.g) _ _ q10 :); have q145 := (fun (q12 : Reidx q7.stage) (q13 : (i : ShelfModel.Sample) → Shape (Production.frame (q2 (q7.run (q12.run i)))).g) (q14 : Rep q12.stage
        (String z).val q13) => have q143 := (fun (q16 : Reidx q12.stage) (q17 : ∀ (i : ShelfModel.Sample), q13 (q16.run i) = q13 (q16.run i)) => have q18 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run
        (q12.run (q16.run i)))) (@Transfer.Prog.models_empty q16.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) :); have q19 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _
        ((Playhouse.wire q5 z.v z.r).val) _ (fun i => q13 (q16.run i)) q18 (@Rep.reidx _ q15 _ _ q13 q14 q16) :); have q20 := (Transfer.Prog.rep_readType _ (fun ρ => Production.Panel ρ.1.2 ρ.2) _ _ q19 :); have q142 := (fun
        (q21 : Reidx q16.stage) (q22 : (i : ShelfModel.Sample) → Production.Panel (q2 (q7.run (q12.run (q16.run (q21.run i))))) (q13 (q16.run (q21.run i)))) (q23 : @Rep (@Reidx.stage (@Reidx.stage (@Reidx.stage
        (@Reidx.stage q1 q7) q12) q16) q21) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v z.r)))) (fun (i : ShelfModel.Sample) => Production.Panel (q2 (@Reidx.run q1 q7 (@Reidx.run
        (@Reidx.stage q1 q7) q12 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q16 (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q16) q21 i))))) (q13 (@Reidx.run (@Reidx.stage (@Reidx.stage q1 q7) q12) q16
        (@Reidx.run (@Reidx.stage (@Reidx.stage (@Reidx.stage q1 q7) q12) q16) q21 i)))) (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) =>
        Transfer.Prog.read (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Production.soloPanel ρ.2) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) =>
        Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q25) fun
        (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat
        (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q26) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q27) q22) =>
        have q140 := (fun (q28 : Reidx q21.stage) (q29 : ∀ (i : ShelfModel.Sample), q22 (q28.run i) = q22 (q28.run i)) => have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (Transfer.doneClose _ _ q39) _ (@Transfer.Prog.models_push _
        (PUnit.{1}) _ q4 _ _ _ _ (@Transfer.Prog.models_empty _) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q21) q28)) :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _
        (sceneOf._proof_1 q6) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ q4 _ q6 _ _ (@Transfer.Prog.models_empty q28.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q21) q28)) :);
        have q45 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q43 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run i)))))).toScenery) (@Transfer.Prog.models_empty q28.stage) q44 :);
        have q46 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q43) _ q45 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q41 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run i)))))).dial.n)
        (@Transfer.Prog.models_empty q28.stage) q46 :); have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (logUnit._proof_2 q41) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q42 _ (fun i => ⌊Nat.cast (q2 (q7.run
        (q12.run (q16.run (q21.run (q28.run i)))))).dial.n / Real.log 2⌋₊) (@Transfer.Prog.models_empty q28.stage) q48 :); have q138 := (fun (q30 : ShelfModel.Sample → ℕ) (q31 : Rep q28.stage (QN 500000000) q30) =>
        have q50 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rolls _ q30 q49 q31 :); have q51 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q42 rolls) _ q50 :); have q136 := (fun (q52 : Reidx q28.stage)
        (q53 : ∀ (i : ShelfModel.Sample), (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).dial.k = ⌊Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).dial.n / Real.log 2⌋₊ * q30 (q52.run i)) =>
        have q101 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q5.p _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))) (@Transfer.Prog.models_empty q52.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q21) q28) q52) :); have q102 := (Rep.reidx (@Rep.reidx _ q15 _ _ _ (@Rep.reidx _ q15 _ _ _
        (@Rep.reidx _ q15 _ _ q13 q14 q16) q21) q28) q52 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => Shape (Production.frame ρ.2).g) q15 _ ((String z).val) _ (fun i => q13 (q16.run (q21.run (q28.run (q52.run i))))) q101 q102 :);
        have q104 := (Rep.reidx (@Rep.reidx _ q24 _ _ q22 q23 q28) q52 :); have q105 := (@Transfer.Prog.models_push.{2, 1} q52.stage ((ρ : (_ : PUnit.{1}) × Production) × Shape (Production.frame ρ.2).g) (fun ρ =>
        Production.Panel ρ.1.2 ρ.2) q24 (Transfer.Prog.push ((_ : PUnit.{1}) × Production) (fun ρ => Shape (Production.frame ρ.2).g) q15 (Transfer.Prog.push PUnit.{1} (fun ρ => Production) q4 Transfer.Prog.empty q6) (String z).val)
        (thePanel.match_1 (fun (x : Rack) => NSA.Obj.El (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v))
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Playhouse.wire z.toPlayhouse z.v x).1))) z.r (fun (_ : Unit) => Transfer.Prog.read (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.Panel ρ.2 (Production.Rim ρ.2)) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Production.soloPanel ρ.2)
        (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.solo)))) q25) fun
        (_ : Unit) => Transfer.Prog.read (@Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape
        (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun (x : Fin ρ.1.2) =>
        Production.Rim ρ.1.1.2)) => Production.Panel ρ.1.1.1.2 ρ.1.2) (fun (ρ : @Subtype (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun
        (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) => @Eq.rec (Shape (Production.frame ρ.1.1.1.2).g) (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun
        (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) (fun (x : Shape (Production.frame ρ.1.1.1.2).g) (h : @Eq (Shape (Stage.g (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2))) (@Shape.pi (Stage.g
        (Scenery.stage ρ.1.1.1.2.toScenery) (Production.shard ρ.1.1.1.2)) (Fin ρ.1.1.2) (thePanel._proof_1 ρ) fun (x : Fin ρ.1.1.2) => Production.Rim ρ.1.1.1.2) x) => Production.Panel ρ.1.1.1.2 x) (@Production.piPanel ρ.1.1.1.2
        (Fin ρ.1.1.2) (thePanel._proof_1 ρ)) ρ.1.2 (thePanel._proof_2 ρ)) (Transfer.Prog.assumeProof (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat)
        fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun
        (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) =>
        Nat) => Shape (Production.frame ρ.1.2).g) => ∃ (x : Finite (Fin ρ.1.2)), @Eq (Shape (Production.frame ρ.1.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.1.2.toScenery) (Production.shard ρ.1.1.2)) (Fin ρ.1.2) x fun
        (x : Fin ρ.1.2) => Production.Rim ρ.1.1.2)) (Transfer.Prog.readProp (@Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape
        (Production.frame ρ.2).g) => ∃ (x : Finite (Fin ρ.1.1.2)), @Eq (Shape (Production.frame ρ.1.2).g) ρ.2 (@Shape.pi (Stage.g (Scenery.stage ρ.1.2.toScenery) (Production.shard ρ.1.2)) (Fin ρ.1.1.2) x fun (x : Fin ρ.1.1.2) =>
        Production.Rim ρ.1.2)) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) => Shape (Production.frame ρ.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) (fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Nat) => Production) (fixed Production) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Nat) (fixed Nat) Transfer.Prog.empty (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat
        (nat_lit 12))))) z.p) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a)
        (Playhouse.wire z.toPlayhouse z.v Rack.big)))) (Transfer.Prog.push (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fun (ρ : @Sigma
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) => Shape (Production.frame ρ.1.2).g) (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push
        (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Nat) (fixed Nat) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production)
        (fixed Production) Transfer.Prog.empty z.p) (EjN (@OfNat.ofNat Nat (nat_lit 12) (instOfNatNat (nat_lit 12))))) (@Subtype.val (NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big))) q26) (Transfer.Prog.readType (@Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun
        (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g) (fun (ρ : @Sigma (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape
        (Production.frame ρ.2).g) => Production.Panel ρ.1.2 ρ.2) (Transfer.Prog.push (@Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) (fun (ρ : @Sigma PUnit.{1} fun (ρ : PUnit.{1}) => Production) => Shape (Production.frame ρ.2).g)
        (Input.shapes (Playhouse.input z.toPlayhouse z.v)) (Transfer.Prog.push PUnit.{1} (fun (ρ : PUnit.{1}) => Production) (fixed Production) Transfer.Prog.empty z.p) (@Subtype.val (NSA.Obj.El (Input.shapes
        (Playhouse.input z.toPlayhouse z.v))) (fun (a : NSA.Obj.El (Input.shapes (Playhouse.input z.toPlayhouse z.v))) => Input.Active (Playhouse.input z.toPlayhouse z.v) a) (Playhouse.wire z.toPlayhouse z.v Rack.big)))) q27) (fun i =>
        ⟨⟨PUnit.unit, q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))⟩, q13 (q16.run (q21.run (q28.run (q52.run i))))⟩) (fun i => q22 (q28.run (q52.run i))) q103 (Rep.reidx (@Rep.reidx _ q24 _ _ q22 q23 q28) q52) :);
        have q107 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ q6 _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))) (@Transfer.Prog.models_empty q52.stage) (@Rep.reidx _ q4 _ _ _
        (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q21) q28) q52) :); have q108 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q6) _ q107 :);
        have q109 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q43 _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).toScenery) (@Transfer.Prog.models_empty q52.stage) q108 :);
        have q110 := (Transfer.Prog.rep_readType _ (fun ρ => ρ.2.L) _ _ q109 :); have q111 := (Transfer.Prog.models_push _ (fun ρ => Type) (GermKit.U.standard Type) _ q79.L _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q52.run i))))))).L) (@Transfer.Prog.models_empty q52.stage) q110 :); have q112 := (Transfer.Prog.models_push _ (fun ρ => StationField) (fixed StationField) _ q79.k _ (fun i => (q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q52.run i))))))).toStationField) q111 (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_1 q43) _ q109) :); have q113 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2)
        (@Transfer.Prog.models_empty q52.stage) (@Transfer.tr_std q52.stage ℕ (Nat.cast 2)) :); have q114 := (Transfer.Prog.rep_read _ _ _ _ _ (logUnit._proof_2 q41) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q41 _ _
        (@Transfer.Prog.models_empty q52.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (snapshot._proof_5 q43) _ q109)) :); have q115 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q42 _ (fun i => ⌊Nat.cast (q2 (q7.run (q12.run
        (q16.run (q21.run (q28.run (q52.run i))))))).dial.n / Real.log 2⌋₊) q113 q114 :); have q116 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q42) _ q115 :); have q117 := (Transfer.Prog.models_push _
        (fun ρ => ℕ) (fixed ℕ) _ q80 _ ((fun i => Nat.cast 2 ^ ⌊Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).dial.n / Real.log 2⌋₊ : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q52.stage) q116 :);
        have q118 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rolls _ (fun i => q30 (q52.run i)) q117 (Rep.reidx q31 q52) :); have q119 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow q80 rolls) _ q118 :); have q120 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q81 _ ((fun i => (Nat.cast 2 ^ ⌊Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q52.run i))))))).dial.n / Real.log 2⌋₊) ^ q30 (q52.run i) : (ShelfModel.Sample → ℕ)) :) q112 q119 :); have q121 := (Transfer.Prog.rep_read _ _ _ _ _ (Params.instOneElIntGrid._proof_1 q79) _ q112 :);
        have q122 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.2 × Arch ρ.1.2.K) (ρ.1.1.2 × Arch ρ.1.2.K) ℤ) (Params.intGrid q79) _ 1 _ (fun (i : ShelfModel.Sample) => @OfNat.ofNat (Matrix ((q2 (q7.run (q12.run (q16.run (q21.run
        (q28.run (q52.run i))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).K) ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q52.run i))))))).K) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).K) ((q2 (q7.run (q12.run
        (q16.run (q21.run (q28.run (q52.run i))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).K) ℤ) (@Matrix.one ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).L × Arch (q2 (q7.run
        (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).K) ℤ (fun (a : (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).K) => fun (b : (q2
        (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).K) => @instDecidableEqProd ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q52.run i))))))).L) (Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).K) (fun a b => Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) a b) _ _))) q120 q121 :);
        have q123 := (Transfer.Prog.models_push _ (fun ρ => Matrix (ρ.1.1.2.L × Arch ρ.1.1.2.K) (ρ.1.1.2.L × Arch ρ.1.1.2.K) ℤ) (Params.intGrid (cfg z)) _ q82 _ (fun (i : ShelfModel.Sample) => @HSMul.hSMul ℕ (Matrix ((q2 (q7.run (q12.run
        (q16.run (q21.run (q28.run (q52.run i))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).K) ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).L × Arch (q2 (q7.run (q12.run (q16.run
        (q21.run (q28.run (q52.run i))))))).K) ℤ) (Matrix ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).K) ((q2 (q7.run (q12.run (q16.run
        (q21.run (q28.run (q52.run i))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).K) ℤ) _ ((Nat.cast 2 ^ ⌊Nat.cast (q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q52.run i))))))).dial.n / Real.log 2⌋₊) ^ q30 (q52.run i)) (@OfNat.ofNat (Matrix ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).K) ((q2
        (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).K) ℤ) (nat_lit 1) (@One.toOfNat1 (Matrix ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q52.run i))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).K) ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run
        (q52.run i))))))).K) ℤ) (@Matrix.one ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).K) ℤ (fun (a : (q2 (q7.run (q12.run (q16.run (q21.run
        (q28.run (q52.run i))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).K) => fun (b : (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).L × Arch (q2 (q7.run (q12.run (q16.run (q21.run
        (q28.run (q52.run i))))))).K) => @instDecidableEqProd ((q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).L) (Arch (q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i))))))).K) (fun a b =>
        Classical.propDecidable (a = b)) (fun a b => Classical.propDecidable (a = b)) a b) _ _))) :) q105 (Transfer.Prog.rep_read _ _ _ _ _ q106 _ q122) :); have q124 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q100) _ q123 :); have q126 := (Transfer.Prog.models_push _ (fun ρ => Production) q4 _ ((Playhouse.showing q5 z.v).p) _ (fun i => q2 (q7.run (q12.run (q16.run (q21.run (q28.run (q52.run i)))))))
        (@Transfer.Prog.models_empty q52.stage) (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (@Rep.reidx _ q4 _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q7) q12) q16) q21) q28) q52) :); have q127 := (Transfer.Prog.rep_read _ _ _ _ _
        (frameOf._proof_1 ((Playhouse.showing q5 z.v).p)) _ q126 :); have q128 := (Transfer.Prog.models_push _ (fun ρ => Frame) (fixed Frame) _ ((Playhouse.input q5 z.v).f) _ (fun i => Production.frame (q2 (q7.run (q12.run (q16.run (q21.run
        (q28.run (q52.run i)))))))) (@Transfer.Prog.models_empty q52.stage) q127 :); have q129 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.2.g) q15 _ ((Chassis.w q78).val) _ (fun i => q13 (q16.run (q21.run (q28.run
        (q52.run i))))) q128 q102 :); have q130 := (Transfer.Prog.models_push _ (fun ρ => Shape ρ.1.2.g) q15 _ ((Chassis.w q78).val) _ (fun i => q13 (q16.run (q21.run (q28.run (q52.run i))))) q129 q102 :);
        have q131 := (Transfer.tr_eq _ _ _ _ _ _ q124 (Transfer.Prog.rep_read _ _ _ _ _ q125 _ q130) :); have q134 := (fun (q132 : ShelfModel.Sample) => q0 _ (q13 (q16.run (q21.run (q28.run (q52.run q132))))) (q22 (q28.run
        (q52.run q132))) _ (q53 q132) :); (Transfer.doneBase q52.stage _ (Transfer.finish _ _ q131 q134) :) :); (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_eq _ _ _ _ _ _ q40 q51) q136 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q28.stage Type ℕ) q138 :) :); (Transfer.dischargeProof _ _ _ rfl _ (@Transfer.tr_eq _ _ _ _ _ q22 q22 q23 q23) q140 :) :); (Transfer.discharge _ _ _ _ _ q20 q142 :) :); (Transfer.dischargeProof _ _ _ rfl _
        (@Transfer.tr_eq _ q15 _ _ _ q13 q13 q14 q14) q143 :) :); (Transfer.discharge _ _ q15 _ _ q11 q145 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q146 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q148 :)
      exact Transfer.doneClose _ _ q150); clear e; intro P S F capture e)
  classical
  rw [← pow_mul,← e]
  exact F.strut_nil

/-- Can still place width one in last slot (tolerance 1/n). -/
lemma roll_tail :
    1 + z.cfg.logSize (Square.base z.cfg.n ^ (rolls-1)) ≤ z.widthTape + 1/z.n := by
  have e := z.roll_pattern
  have r : 1 ≤ rolls := by
    exact_mod_cast (show 1 ≤ (rolls : ℝˢ) by (set_option backward.isDefEq.respectTransparency false in
                                              have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q3 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                              have q4 := Tropic.Op.subRow q3 (Tropic.Step.one q3) (hnatCast rolls)
                                              let q5 := Q 500000000
                                              have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast rolls)) fun h => hnatCast rolls)
                                                                                   (Tropic.fork q3 2 (fun h => Tropic.Step.one q3) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (hnatCast rolls) q5) fun h => q5)) }) 0 (Tropic.Op.sub q3
                                                (Tropic.Step.one q3) (hnatCast rolls)) 11 rfl rfl
                                              have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast rolls)) fun h => hnatCast rolls)
                                                                                   (Tropic.fork q3 2 (fun h => Tropic.Step.one q3) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (hnatCast rolls) q5) fun h => q5)) }) 1
                                                (hnatCast rolls) 11 rfl rfl
                                              have q8 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast rolls)) fun h => hnatCast rolls)
                                                                                   (Tropic.fork q3 2 (fun h => Tropic.Step.one q3) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (hnatCast rolls) q5) fun h => q5)) }) 2
                                                (Tropic.Step.one q3) 11 rfl rfl
                                              have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 q4)
                                              have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) q5 _ (@Tropic.spot_intro q3 _ 4 q5 11 rfl rfl) _ _ q7 (@Tropic.Op.subRow q3 _ q5))
                                              have q11 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10)
                                              have q12 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) q5 (Tropic.Step.one q3)) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                                              have q13 := Tropic.Lin.plus _ _ _ _ _ q11 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q8 q12)
                                              have q18 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast rolls)) fun h => hnatCast rolls)
                                                                                    (Tropic.fork q3 2 (fun h => Tropic.Step.one q3) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (hnatCast rolls) q5) fun h => q5)) }) 3 (Tropic.Op.sub q3
                                                (hnatCast rolls) q5) 11 rfl rfl
                                              have q19 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q3 _ q5) (@QN_cast _))
                                              have q22 := fun (q1 : @Not (@LE.le (Hy ℝ) _ 1 (hnatCast rolls))) => have q16 := (fun (q14 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast rolls))) => q1
                                                (@Iff.mpr _ _ (@Tropic.Op.leSub q3 _ _) (@Tropic.Step.sign_cover q3 _ q14)) :); have q17 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q6 (Classical.byContradiction q16) :);
                                                have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 0)) q17 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q18 q19) :);
                                                (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 (Tropic.Step.one q3) (hnatCast rolls)) fun h => hnatCast rolls) (Tropic.fork q3 2
                                                   (fun h => Tropic.Step.one q3) (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 (hnatCast rolls) q5) fun h => q5)) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 4))
                                                   (@Tropic.spot_intro _ _ 4 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0))
                                                   (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                                                   (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                   (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q20) 0 (@Tropic.checked q3 _ _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q3 _ q5) (@And.left _ _
                                                (@Q_large _))) :)
                                              exact Classical.byContradiction q22))
  have w := (Pitch.log_unit z.cfg.n).1
  (suffices q0 : ∀ (P : Production), ∀ (capture : ℕ), (@Eq ℕ P.dial.k (@HMul.hMul ℕ ℕ ℕ _ (@Nat.floor ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (Nat.cast P.dial.n) (@Real.log (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ
     (nat_lit 2) _ OAI.NumberTheory.RankCircuits.Square.base._proof_1))))) capture)) → (@LE.le ℕ _ (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1) capture) → (@LE.le ℝ _ (Nat.cast P.dial.n - 1) (@HMul.hMul ℝ ℝ ℝ _ (@Nat.cast ℝ _
     (@Nat.floor ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (Nat.cast P.dial.n) (@Real.log (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ OAI.NumberTheory.RankCircuits.Square.base._proof_1)))))) (Real.log (Nat.cast
     (nat_lit 2))))) → @LE.le ℝ _ (@HAdd.hAdd ℝ ℝ ℝ _ 1 (@HDiv.hDiv ℝ ℝ ℝ _ (@Real.log (@Nat.cast ℝ _ (@HPow.hPow ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ (Nat.cast (nat_lit 2)) (@Nat.floor ℝ _ _ _ (@HDiv.hDiv ℝ ℝ ℝ _ (Nat.cast P.dial.n) (@Real.log
     (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ OAI.NumberTheory.RankCircuits.Square.base._proof_1)))))) (@HSub.hSub ℕ ℕ ℕ _ capture (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))))) (Nat.cast P.dial.n)))
     (Dial.width P.dial + 1 / Nat.cast P.dial.n) from (by
      set_option backward.isDefEq.respectTransparency false in
      let q4 := z.p
      have q16 := fun (q9 : ShelfModel.Stage) => have q14 := (fun (q10 : ShelfModel.Sample → Production) (q11 : Rep q9 q4 q10) => have q12 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ q10
        (@Transfer.Prog.models_empty q9) q11 :); have q13 := (Transfer.Prog.fits _ (fun ρ => ℕ) (fun ρ => ρ.2.dial.k) _ (fixed ℕ) _ q12 (@Transfer.tr_std q9 Type ℕ) :); (Transfer.doneBase q9 _ q13 :) :);
        (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q9 (Type 2) Production) q14 :)
      let q19 := (cfg z).n
      let q20 := logUnit q19
      let q21 := sceneOf q4
      let q38 : (Hy ℝ) := hnatCast q19
      let q45 := fixed ℝ
      let q50 : (Hy ℝ) := hnatCast q20
      have q51 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q62 := Square.base q19
      let q63 := rolls - 1
      let q64 := q62 ^ q63
      let q65 := Params.logSize (cfg z) q64
      let q67 : (Hy ℝ) := hnatCast q64
      let q68 := hlog q67
      have q69 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv q68 q38
      let q92 := Playhouse.widthTape z.toPlayhouse
      let q93 : (Hy ℝ) := hnatCast (Playhouse.n z.toPlayhouse)
      let q94 := 1 / q93
      have q97 := @instDivHy._proof_1 ℝ Real.instDivInvMonoid.toDiv 1 q93
      have q98 := @hnatCast._proof_1 ℝ Real.instNatCast (Playhouse.n z.toPlayhouse)
      have q119 := fun (q1 : ShelfModel.Stage) => have q117 := (fun (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q4 q2) => have q115 := (fun (q5 : Reidx q1) (q6 : ∀ (i : ShelfModel.Sample), q2 (q5.run i) = q2 (q5.run i)) =>
        have q17 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ z.p _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :); have q18 := (Transfer.Prog.rep_read _ _ _ _ _
        (Transfer.doneClose _ _ q16) _ q17 :); have q22 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q4 _ (fun i => q2 (q5.run i)) (@Transfer.Prog.models_empty q5.stage) (Rep.reidx q3 q5) :);
        have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q4) _ q22 :); have q24 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q21 _ (fun i => (q2 (q5.run i)).toScenery)
        (@Transfer.Prog.models_empty q5.stage) q23 :); have q25 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q21) _ q24 :); have q26 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q19 _ (fun i => (q2 (q5.run i)).dial.n)
        (@Transfer.Prog.models_empty q5.stage) q25 :); have q27 := (Transfer.Prog.rep_read _ _ _ _ _ (logUnit._proof_2 q19) _ q26 :); have q28 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => ⌊Nat.cast (q2
        (q5.run i)).dial.n / Real.log 2⌋₊) (@Transfer.Prog.models_empty q5.stage) q27 :); have q113 := (fun (q7 : ShelfModel.Sample → ℕ) (q8 : Rep q5.stage (QN 500000000) q7) => have q29 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ rolls _ q7 q28 q8 :); have q30 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℕ instMulNat q20 rolls) _ q29 :); have q111 := (fun (q31 : Reidx q5.stage) (q32 : ∀ (i : ShelfModel.Sample), (q2 (q5.run
        (q31.run i))).dial.k = ⌊Nat.cast (q2 (q5.run (q31.run i))).dial.n / Real.log 2⌋₊ * q7 (q31.run i)) => have q33 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q31.stage)
        (@Transfer.tr_std q31.stage ℕ 1) :); have q34 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rolls _ (fun i => q7 (q31.run i)) q33 (Rep.reidx q8 q31) :); have q35 := (Transfer.Prog.tr_readProp _ (fun ρ =>
        ρ.1.2 ≤ ρ.2) _ _ q34 :); have q110 := (fun (q36 : Reidx q31.stage) (q37 : ∀ (i : ShelfModel.Sample), 1 ≤ q7 (q31.run (q36.run i))) => have q39 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q4 _ (fun i =>
        q2 (q5.run (q31.run (q36.run i)))) (@Transfer.Prog.models_empty q36.stage) (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q31) q36) :); have q40 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q4) _ q39 :);
        have q41 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q21 _ (fun i => (q2 (q5.run (q31.run (q36.run i)))).toScenery) (@Transfer.Prog.models_empty q36.stage) q40 :);
        have q42 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q21) _ q41 :); have q43 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q19 _ (fun i => (q2 (q5.run (q31.run (q36.run i)))).dial.n)
        (@Transfer.Prog.models_empty q36.stage) q42 :); have q44 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q19) _ q43 :); have q46 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q45 _ q38 _ (fun i => Nat.cast
        (q2 (q5.run (q31.run (q36.run i)))).dial.n) (@Transfer.Prog.models_empty q36.stage) q44 :); have q47 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q45 _ 1 _ (fun i => 1) q46 (@Transfer.tr_std q36.stage ℝ 1) :);
        have q48 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℝ Real.instSub q38 1) _ q47 :); have q49 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q45 _ (q38 - 1) _ (fun i => Nat.cast (q2 (q5.run (q31.run
        (q36.run i)))).dial.n - 1) (@Transfer.Prog.models_empty q36.stage) q48 :); have q52 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q20) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q20 _ _
        (@Transfer.Prog.models_empty q36.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (logUnit._proof_2 q19) _ q43)) :); have q53 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q45 _ q50 _ (fun i => Nat.cast ⌊Nat.cast (q2 (q5.run (q31.run
        (q36.run i)))).dial.n / Real.log 2⌋₊) (@Transfer.Prog.models_empty q36.stage) q52 :); have q54 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q45 _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q36.stage)
        (@Transfer.tr_std q36.stage ℝ (Nat.cast 2)) :); have q55 := (Transfer.Prog.rep_read _ _ _ _ _ (hlog._proof_1 2) _ q54 :); have q56 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q45 _ (hlog 2) _ (fun i => Real.log
        (Nat.cast 2)) q53 q55 :); have q57 := (Transfer.Prog.rep_read _ _ _ _ _ (@instMulHy._proof_1 ℝ Real.instMul q50 (hlog 2)) _ q56 :); have q58 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q45 _ (q50 * hlog 2) _ (fun i =>
        Nat.cast ⌊Nat.cast (q2 (q5.run (q31.run (q36.run i)))).dial.n / Real.log 2⌋₊ * Real.log (Nat.cast 2)) q49 q57 :); have q59 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q58 :); have q109 := (fun (q60 : Reidx q36.stage)
        (q61 : ∀ (i : ShelfModel.Sample), Nat.cast (q2 (q5.run (q31.run (q36.run (q60.run i))))).dial.n - 1 ≤ Nat.cast ⌊Nat.cast (q2 (q5.run (q31.run (q36.run (q60.run i))))).dial.n / Real.log 2⌋₊ * Real.log (Nat.cast 2)) =>
        have q66 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q45 _ 1 _ (fun i => 1) (@Transfer.Prog.models_empty q60.stage) (@Transfer.tr_std q60.stage ℝ 1) :); have q70 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _
        (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q60.stage) (@Transfer.tr_std q60.stage ℕ (Nat.cast 2)) :); have q71 := (Transfer.Prog.models_push _ (fun ρ => Scenery) (fixed Scenery) _ q21 _ (fun i => (q2 (q5.run (q31.run
        (q36.run (q60.run i))))).toScenery) (@Transfer.Prog.models_empty q60.stage) (@Transfer.Prog.rep_read _ _ _ _ _ _ (sceneOf._proof_1 q4) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ q4 _ _ (@Transfer.Prog.models_empty q60.stage)
        (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx (Rep.reidx q3 q5) q31) q36) q60))) :); have q72 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5 q21) _ q71 :); have q73 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
        (fixed ℕ) _ q19 _ (fun i => (q2 (q5.run (q31.run (q36.run (q60.run i))))).dial.n) (@Transfer.Prog.models_empty q60.stage) q72 :); have q74 := (Transfer.Prog.rep_read _ _ _ _ _ (logUnit._proof_2 q19) _ q73 :);
        have q75 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q20 _ (fun i => ⌊Nat.cast (q2 (q5.run (q31.run (q36.run (q60.run i))))).dial.n / Real.log 2⌋₊) q70 q74 :); have q76 := (Transfer.Prog.rep_read _ _ _ _ _
        (@instPowHy._proof_1 ℕ ℕ NPow.toPow 2 q20) _ q75 :); have q77 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q62 _ ((fun i => Nat.cast 2 ^ ⌊Nat.cast (q2 (q5.run (q31.run (q36.run
        (q60.run i))))).dial.n / Real.log 2⌋₊ : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q60.stage) q76 :); have q78 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ rolls _ (fun i => q7 (q31.run (q36.run
        (q60.run i)))) (@Transfer.Prog.models_empty q60.stage) (Rep.reidx (Rep.reidx (Rep.reidx q8 q31) q36) q60) :); have q79 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 1 _ (fun i => 1) q78
        (@Transfer.tr_std q60.stage ℕ 1) :); have q80 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat rolls 1) _ q79 :); have q81 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q63 _ (fun i => q7 (q31.run
        (q36.run (q60.run i))) - 1) q77 q80 :); have q82 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow q62 q63) _ q81 :); have q83 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q64 _ ((fun i =>
        (Nat.cast 2 ^ ⌊Nat.cast (q2 (q5.run (q31.run (q36.run (q60.run i))))).dial.n / Real.log 2⌋₊) ^ (q7 (q31.run (q36.run (q60.run i))) - 1) : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q60.stage) q82 :);
        have q84 := (Transfer.Prog.rep_read _ _ _ _ _ (@hnatCast._proof_1 ℝ Real.instNatCast q64) _ q83 :); have q85 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q45 _ q67 _ ((fun i => Nat.cast ((Nat.cast 2 ^ ⌊Nat.cast (q2 (q5.run (q31.run
        (q36.run (q60.run i))))).dial.n / Real.log 2⌋₊) ^ (q7 (q31.run (q36.run (q60.run i))) - 1)) : (ShelfModel.Sample → ℝ)) :) (@Transfer.Prog.models_empty q60.stage) q84 :); have q86 := (Transfer.Prog.rep_read _ _ _ _ _
        (hlog._proof_1 q67) _ q85 :); have q87 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q45 _ q68 _ (fun i => Real.log (Nat.cast ((Nat.cast 2 ^ ⌊Nat.cast (q2 (q5.run (q31.run (q36.run (q60.run i))))).dial.n / Real.log 2⌋₊) ^ (q7
        (q31.run (q36.run (q60.run i))) - 1))) :) (@Transfer.Prog.models_empty q60.stage) q86 :); have q88 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q45 _ q38 _ (fun i => Nat.cast (q2 (q5.run (q31.run (q36.run (q60.run i))))).dial.n) q87
        (@Transfer.Prog.rep_read _ _ _ _ _ q45 (@hnatCast._proof_1 ℝ Real.instNatCast q19) _ q73) :); have q89 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q45 _ q65 _ (fun i => Real.log (Nat.cast ((Nat.cast 2 ^ ⌊Nat.cast (q2 (q5.run
        (q31.run (q36.run (q60.run i))))).dial.n / Real.log 2⌋₊) ^ (q7 (q31.run (q36.run (q60.run i))) - 1))) / Nat.cast (q2 (q5.run (q31.run (q36.run (q60.run i))))).dial.n :) q66 (Transfer.Prog.rep_read _ _ _ _ _ q69 _ q88) :);
        have q90 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd 1 q65) _ q89 :); have q91 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q45 _ (1 + q65) _ (fun i => 1 + Real.log (Nat.cast ((Nat.cast 2 ^ ⌊Nat.cast (q2
        (q5.run (q31.run (q36.run (q60.run i))))).dial.n / Real.log 2⌋₊) ^ (q7 (q31.run (q36.run (q60.run i))) - 1))) / Nat.cast (q2 (q5.run (q31.run (q36.run (q60.run i))))).dial.n :) (@Transfer.Prog.models_empty q60.stage) q90 :);
        have q95 := (Transfer.Prog.rep_read _ _ _ _ _ (Playhouse.widthTape._proof_1 z.toPlayhouse) _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q60.stage) (@Rep.reidx _ _ _ _ _ (Rep.reidx (Rep.reidx
        (Rep.reidx q3 q5) q31) q36) q60)) :); have q96 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q45 _ q92 _ (fun i => Dial.width (q2 (q5.run (q31.run (q36.run (q60.run i))))).dial) (@Transfer.Prog.models_empty q60.stage) q95 :);
        have q99 := (Transfer.Prog.rep_read _ _ _ _ _ q98 _ (@Transfer.Prog.models_push _ (PUnit.{1}) _ _ _ _ _ _ (@Transfer.Prog.models_empty q60.stage) q72) :); have q100 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q45 _ q93 _ (fun i =>
        Nat.cast (q2 (q5.run (q31.run (q36.run (q60.run i))))).dial.n) q66 q99 :); have q101 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q45 _ q94 _ (fun i => 1 / Nat.cast (q2 (q5.run (q31.run (q36.run (q60.run i))))).dial.n) q96
        (Transfer.Prog.rep_read _ _ _ _ _ q97 _ q100) :); have q102 := (Transfer.Prog.rep_read _ _ _ _ _ (@instAddHy._proof_1 ℝ Real.instAdd q92 q94) _ q101 :); have q103 := (Transfer.Prog.models_push _ (fun ρ => ℝ) q45 _ (q92 + q94) _
        (fun i => Dial.width (q2 (q5.run (q31.run (q36.run (q60.run i))))).dial + 1 / Nat.cast (q2 (q5.run (q31.run (q36.run (q60.run i))))).dial.n) q91 q102 :); have q104 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 ≤ ρ.2) _ _ q103 :);
        have q107 := (fun (q105 : ShelfModel.Sample) => q0 _ _ (q32 (q36.run (q60.run q105))) (q37 (q60.run q105)) (q61 q105) :); (Transfer.doneBase q60.stage _ (Transfer.finish _ _ q104 q107) :) :);
        (Transfer.dischargeProof _ _ _ w _ q59 q109 :) :); (Transfer.dischargeProof _ _ _ r _ q35 q110 :) :); (Transfer.dischargeProof _ _ _ e _ (Transfer.tr_eq _ _ _ _ _ _ q18 q30) q111 :) :); (Transfer.dischargeFixed _ _ _ _ _
        (@Transfer.tr_std q5.stage Type ℕ) q113 :) :); (Transfer.dischargeProof _ _ _ rfl _ (Transfer.tr_eq _ _ _ _ _ _ q3 q3) q115 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q117 :)
      exact Transfer.doneClose _ _ q119); clear e r w; intro P capture e r w)
  have n : 0 < (P.dial.n : ℝ) := P.stage.n_pos
  rw [Gate.Dial.width,e,← add_div,le_div_iff₀ n, add_mul, one_mul, div_mul_cancel₀ _ n.ne',
    Nat.cast_pow,Real.log_pow,Nat.cast_pow,Real.log_pow,Nat.cast_sub r]
  push_cast at *
  linarith only [w]

variable [PrismAPI]

/-- Thus width-one zone shifts to last slot with kernel zone bottom. -/
lemma last_slot :
    (z.axis 1).ker (z.motor.slide (Square.base z.cfg.n ^ (rolls-1))) = ⊥ := by
  have h1 : z.Size 1 := by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                            let q4 := Tropic.Step.one q3
                            let q5 := Playhouse.bar z.toPlayhouse ^ 2
                            have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            have q7 := Tropic.spot_intro q3 ({ base := 17, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => 2) fun h =>
                              Tropic.Op.sub q3 2 q5)) }) 0 (Tropic.Op.sub q3 q4 q5) 17 rfl rfl
                            have q8 := Tropic.spot_intro q3 ({ base := 17, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => 2) fun h =>
                              Tropic.Op.sub q3 2 q5)) }) 1 q5 17 rfl rfl
                            have q9 := Tropic.spot_intro q3 ({ base := 17, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => 2) fun h =>
                              Tropic.Op.sub q3 2 q5)) }) 2 q4 17 rfl rfl
                            have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Tropic.Op.subRow q3 q4 q5)
                            have q11 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q10) 2
                            have q12 := Tropic.Lin.rzPlus _ _ _ q11 _ (@Tropic.Lin.rzPlus q3 _ _ (@Tropic.Lin.rscale q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 17 rfl rfl) q4 _ q9 1 2 (@Tropic.Op.castRow q3 2)) _ (@Tropic.Lin.radd q3 _ _ _
                              (@Tropic.spot_intro q3 _ 4 _ 17 rfl rfl) q5 _ q8 _ _ (@Tropic.spot_intro q3 _ 3 _ 17 rfl rfl) (@Tropic.Op.subRow q3 _ q5)))
                            have q16 := fun (q14 : ¬Tropic.Good q3 true false q4) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q14)
                            have q22 := Tropic.spot_intro q3 ({ base := 17, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3 (fun h => 2) fun h =>
                              Tropic.Op.sub q3 2 q5)) }) 4 (Tropic.Op.sub q3 2 q5) 17 rfl rfl
                            have q23 := @Iff.mp (2 ≤ Playhouse.master z.toPlayhouse) (Tropic.Good q3 true true (Tropic.Op.sub q3 2 q5)) (Tropic.Op.leSub q3 2 q5) (Playhouse.master_min z.toPlayhouse)
                            have q28 := fun (q26 : Tropic.Good q3 true true q5) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q3 _ q5 1 rfl)
                              (@Tropic.Step.sign_zero q3 q5 (@Tropic.Step.pow_even q3 _ q5 1 rfl) q26))
                            have q30 := fun (q1 : ¬Playhouse.Size z.toPlayhouse 1) => have q19 := (fun (q13 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 q4 q5)) => have q17 := (@Iff.mpr (1 ≤ Playhouse.master z.toPlayhouse)
                              (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 q5)) (Tropic.Op.leSub q3 q4 q5) (@Tropic.Step.sign_cover q3 _ q13) :); have q18 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) _
                              (Classical.byContradiction q16) q17 :); (q1 q18 :) :); have q20 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q7 (Classical.byContradiction q19) :); have q21 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                              (Nat.pow 17 0)) q20 2 :); have q24 := (Tropic.Lin.plus _ _ _ _ _ q21 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q22 q23) :); have q25 := (Tropic.Lin.plus _ _ _ _ _
                              (Tropic.Lin.ofZero _ _ true q5 _ q12) _ q24 :); (Tropic.Lin.finish q3 ({ base := 17, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5) (Tropic.fork q3 2 (fun h => q4)
                                                                                 (Tropic.fork q3 3 (fun h => 2) fun h => Tropic.Op.sub q3 2 q5)) }) true q5 true (Tropic.Pack.spot (Nat.pow 17 1)) (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl)
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
                                                                                 (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                 (Tropic.Pack.spot (Nat.pow 17 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 2)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                 (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))))) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 0)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) q25 0 (@Tropic.checked q3 _ _ 17 rfl rfl) q28 :)
                            exact Classical.byContradiction q30)
  have h := z.pair_through z.size_zero h1 (by (suffices q0 : ∀ (capture : Production), ∀ (x6 : ℕ), @LT.lt ℕ _ (@OfNat.ofNat ℕ (nat_lit 0) Zero.toOfNat0) (@HPow.hPow ℕ ℕ ℕ _ (@HPow.hPow ℕ ℕ ℕ _ (Nat.cast (nat_lit 2)) (@Nat.floor ℝ _ _ _
                                                 (@HDiv.hDiv ℝ ℝ ℝ _ (Nat.cast capture.dial.n) (@Real.log (@OfNat.ofNat ℝ (nat_lit 2) (@instOfNatAtLeastTwo ℝ (nat_lit 2) _ OAI.NumberTheory.RankCircuits.Square.base._proof_1))))))
                                                 (@HSub.hSub ℕ ℕ ℕ _ x6 (@OfNat.ofNat ℕ (nat_lit 1) One.toOfNat1))) from (by
                                                  set_option backward.isDefEq.respectTransparency false in
                                                  let q4 := z.p
                                                  let q8 := (cfg z).n
                                                  let q9 := Square.base q8
                                                  let q10 := rolls - 1
                                                  have q11 := @instPowHy._proof_1 ℕ ℕ NPow.toPow 2 (logUnit q8)
                                                  have q33 := fun (q1 : ShelfModel.Stage) => have q7 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 0 _ (fun i => 0) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ 0) :);
                                                    have q12 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ 2 _ (fun i => Nat.cast 2) (@Transfer.Prog.models_empty q1) (@Transfer.tr_std q1 ℕ (Nat.cast 2)) :); have q31 := (fun
                                                    (q2 : ShelfModel.Sample → Production) (q3 : Rep q1 q4 q2) => have q13 := (Transfer.Prog.models_push _ (fun ρ => Production) (fixed Production) _ q4 _ q2
                                                    (@Transfer.Prog.models_empty q1) q3 :); have q14 := (Transfer.Prog.rep_read _ _ _ _ _ (sceneOf._proof_1 q4) _ q13 :); have q15 := (Transfer.Prog.models_push _ (fun ρ => Scenery)
                                                    (fixed Scenery) _ (sceneOf q4) _ (fun i => (q2 i).toScenery) (@Transfer.Prog.models_empty q1) q14 :); have q16 := (Transfer.Prog.rep_read _ _ _ _ _ (snapshot._proof_5
                                                    (sceneOf q4)) _ q15 :); have q17 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q8 _ (fun i => (q2 i).dial.n) (@Transfer.Prog.models_empty q1) q16 :);
                                                    have q18 := (Transfer.Prog.rep_read _ _ _ _ _ (logUnit._proof_2 q8) _ q17 :); have q19 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (logUnit q8) _ (fun i => ⌊Nat.cast
                                                    (q2 i).dial.n / Real.log 2⌋₊) q12 q18 :); have q20 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ q9 _ ((fun i => Nat.cast 2 ^ ⌊Nat.cast
                                                    (q2 i).dial.n / Real.log 2⌋₊ : (ShelfModel.Sample → ℕ)) :) (@Transfer.Prog.models_empty q1) (Transfer.Prog.rep_read _ _ _ _ _ q11 _ q19) :); have q29 := (fun (q5 : ShelfModel.Sample → ℕ)
                                                    (q6 : Rep q1 (QN 500000000) q5) => have q21 := (Transfer.Prog.rep_read _ _ _ _ _ (@instSubHy._proof_1 ℕ instSubNat rolls 1) _ (@Transfer.Prog.models_push q1 _ _ _ _ _ _ _
                                                    (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q5 (@Transfer.Prog.models_empty q1) q6) (@Transfer.tr_std q1 ℕ _)) :); have q22 := (Transfer.Prog.models_push _ (fun ρ => ℕ)
                                                    (fixed ℕ) _ q10 _ (fun i => q5 i - 1) q20 q21 :); have q23 := (Transfer.Prog.rep_read _ _ _ _ _ (@instPowHy._proof_1 ℕ ℕ NPow.toPow q9 q10) _ q22 :);
                                                    have q24 := (Transfer.Prog.models_push _ (fun ρ => ℕ) (fixed ℕ) _ (q9 ^ q10 :) _ ((fun i => (Nat.cast 2 ^ ⌊Nat.cast
                                                    (q2 i).dial.n / Real.log 2⌋₊) ^ (q5 i - 1) : (ShelfModel.Sample → ℕ)) :) q7 q23 :); have q25 := (Transfer.Prog.tr_readProp _ (fun ρ => ρ.1.2 < ρ.2) _ _ q24 :); have q27 := (fun
                                                    (q26 : ShelfModel.Sample) => q0 (q2 q26) (q5 q26) :); (Transfer.doneBase q1 _ (Transfer.finish _ _ q25 q27) :) :); (Transfer.dischargeFixed _ _ _ _ _
                                                    (@Transfer.tr_std q1 Type ℕ) q29 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 2) Production) q31 :)
                                                  exact Transfer.doneClose _ _ q33); intro capture capture); positivity)
    ((z.cfg.ht_nonneg _).trans (z.cfg.ht_natMat _)) z.roll_tail
  rw [z.dim_zero,bot_sup_eq,Scale.res_zero,mul_zero,zero_add,← z.axis_dim h1] at h
  rw [← Zone.dim_eq_zero]
  refine le_antisymm ?_ (Zone.dim_nonneg _)
  linarith only [h,(z.axis 1).dim_ker_add_image (z.motor.slide (Square.base z.cfg.n ^ (rolls-1)))]

lemma seat_covers : Canopy z.scope_sheet.action rolls where
  large := z.rolls_size.2
  mod := z.rolls_size.1
  zero := z.roll_end
  last := by rw [z.axis_width (by (set_option backward.isDefEq.respectTransparency false in
                                   have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                   let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                   let q4 := Tropic.Step.one q3
                                   let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                                   have q9 := fun (q7 : ¬Tropic.Good q3 true false q4) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q7)
                                   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                   have q13 := And.left (Settings.on_sharp ((cfg z).toSettings))
                                   have q14 := @Iff.mp _ (¬Tropic.Cmp q3 (Tropic.Step.two q3) (Scale.v (cfg z).G) q4) (Iff.refl (¬Grow 2 (Scale.v (cfg z).sharp) 1)) q13
                                   have q15 := Tropic.Step.cmp_link q3 (Scale.v (cfg z).G) (Scale.v (cfg z).G) q4 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                   have q16 := Tropic.Mag.zero q3 q5 (Scale.v (Params.d (cfg z)))
                                   have q18 := fun (q1 : ¬Params.Width (cfg z) 1) => have q11 := (fun (q6 : Tropic.Cmp q3 (Scale.v (Params.d (cfg z))) q4 q4) => have q10 := (@And.intro (@LE.le (NSA.Obj.El (fixed ℝ)) _ 0 1) (Scale.Mod
                                     (Params.d (cfg z)) 1) (Classical.byContradiction q9) q6 :); (q1 q10 :) :); have q17 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _
                                     (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q11 q15 _ q16 (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q17 :)
                                   exact Classical.byContradiction q18))]; exact z.last_slot
  cap := z.wire_cap
