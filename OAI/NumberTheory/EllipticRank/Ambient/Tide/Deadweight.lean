-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.HX.ZoneImage
public import OAI.NumberTheory.EllipticRank.Ambient.Tide.Floodgate
public import OAI.NumberTheory.EllipticRank.Ambient.Offers.Almanac

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable (z : Run)

/-- Raw recorded range. -/
def rangeLog (x : ℝˢ) : ℝˢ := z.n * (x - z.fold)

variable {R : z.feed.sig.Wire} {r : z.Horn R} {I : NSA.Obj.{0}}

/-- At capacity. -/
structure Laden (x : z.Pool R) (f : z.Lineup I r) : Prop extends z.Cued x r where
  focus : z.Focus x f (z.rangeLog z.master)
  mass : z.G.Mod (z.cfg.multiple I)
  weight : (z.rc x).dim = z.base.unit * (z.G.res (z.cfg.multiple I) * z.G.res z.master)

lemma full_mod : z.G.Mod z.master := by (set_option backward.isDefEq.respectTransparency false in
                                         have q2 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
                                         have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                         let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                         let q5 := Tropic.Step.one q4
                                         have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 300000000) (Q 400000000) q5) (@Iff.refl _) (Q_gap q2)
                                         have q7 := Tropic.Step.cmp_link q4 (Scale.v (Playhouse.high z.toPlayhouse).h) (Q 400000000) q5 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                         let q8 := Ej 0
                                         let q9 := Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Q 400000000) q8) (Scale.v (G z))) (Scale.v StageSize.R)
                                         have q10 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q9)
                                         have q11 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                                         let q12 := Tropic.Step.cost q4 (Scale.v (EjS 17))
                                         let q13 := Q 510000000
                                         let q14 := (Playhouse.high z.toPlayhouse).bar
                                         have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q16 : (Tropic.Basis q4) := { base := 17, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q12) fun h => q5) (Tropic.fork q4 2 (fun h => Scale.v (EjS 17))
                                                                            fun h => q13)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q8) fun h => q8) (Tropic.fork q4 6 (fun h => Ej 17) fun h =>
                                                                            Playhouse.bar z.toPlayhouse ^ 2))) (Tropic.fork q4 11 (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h => q14) fun h => Tropic.Step.cost q4 (Scale.v StageSize.R))
                                           (Tropic.fork q4 10 (fun h => Scale.v StageSize.R) fun h => Scale.v (Playhouse.high z.toPlayhouse).h)) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v
                                           (EjS 17))) (Tropic.fork q4 14 (fun h => Tropic.Op.sub q4 q8 q13) fun h => Tropic.Op.sub q4 q14 (Scale.v StageSize.R)))) }
                                         have q17 := Tropic.spot_intro q4 q16 4 (Tropic.Step.cost q4 q8) 17 rfl rfl
                                         have q18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 1 q5 17 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q17 q11)
                                         have q20 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 14 _ 17 rfl rfl) q13 _
                                           (Tropic.spot_intro q4 q16 3 q13 17 rfl rfl) q8 _ (Tropic.spot_intro q4 q16 5 q8 17 rfl rfl) (@Tropic.Op.subRow q4 q8 q13)))
                                         have q22 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q8 q13)) (Tropic.Op.eqSub q4 q8 q13) (And.left (And.right (Ej_trigger 0)))
                                         have q23 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q4 q16 14 _ 17 rfl rfl) (Tropic.Step.of_zero _ _ false q22)
                                         have q26 := fun (q19 : ¬Tropic.Promo q4 true q13 q8) => have q21 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 5 q8 17 rfl rfl) q19 :); have q24 := (Tropic.Lin.plus _ _ _ _
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q21 (Tropic.Pack.spot (Nat.pow 17 14)) q23 :);
                                           (Tropic.Lin.finish q4 q16 true q13 true (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro q4 q16 3 q13 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                              (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 17 5))) (Tropic.Pack.spot (Nat.pow 17 14)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q24) 0 (@Tropic.checked q4 q16 _ 17 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q13) (@And.left _ _
                                           (@Q_large _))) :)
                                         have q27 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q26)
                                         have q28 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
                                         have q29 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 400000000) q13 q5) (@Iff.refl _) (Q_gap q28)
                                         let q30 := Tropic.Step.two q4
                                         have q31 := Tropic.Step.cmp_link _ q30 _ _ q27 (Tropic.Step.cmp_z _ _ _ _ q29)
                                         have q32 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q4 q16 5 q8 17 rfl rfl) _ _ q17 (Tropic.Step.cost_lb q4 q8) q31 (Tropic.Mag.twoMark q4 q9)
                                         have q33 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q4 q16 3 q13 17 rfl rfl) _ _ (Tropic.spot_intro q4 q16 5 q8 17 rfl rfl) q27 (Tropic.Step.cmp_z _ _ _ _ q29) (Tropic.Mag.twoMark q4 q9)
                                         have q34 := Tropic.Mag.plus _ _ _ _ q18 _ (Tropic.Mag.plus _ _ _ _ q32 _ q33)
                                         have q35 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) 17 rfl rfl
                                         have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q5 17 rfl rfl) _ _ (Tropic.spot_intro q4 q16 3 q13 17 rfl rfl) q29 q7 _ q34 q35
                                         have q37 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
                                         have q38 := @Iff.mp _ (¬Tropic.Cmp q4 q8 (Ej 17) q5) (@Iff.refl _) q37
                                         have q39 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q16 1 q5 17 rfl rfl)
                                         have q40 := Tropic.Mag.ofUnit _ _ q9 _ (Tropic.Mag.negUnit _ _ _ q39)
                                         have q41 := Tropic.spot_intro q4 q16 2 (Scale.v (EjS 17)) 17 rfl rfl
                                         have q43 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q16 _ (@Tropic.Lin.rscale q4 q16 _ _ (@Tropic.spot_intro q4 q16 12 _ 17 rfl rfl) q5 _ (Tropic.spot_intro q4 q16 1 q5 17 rfl rfl) 1 2
                                           (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 13 _ 17 rfl rfl) _ _ q41 _ _ (@Tropic.spot_intro q4 q16 12 _ 17 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                         have q44 := Tropic.spot_intro q4 q16 13 (Tropic.Op.sub q4 2 (Scale.v (EjS 17))) 17 rfl rfl
                                         have q45 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v (EjS 17)))) (Tropic.Op.leSub q4 2 (Scale.v (EjS 17))) (Scale.two_le (EjS 17))
                                         have q48 := fun (q42 : ¬Tropic.Promo q4 true q5 (Scale.v (EjS 17))) => have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))
                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q41 q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q44 q45) :);
                                           (Tropic.Lin.finish q4 q16 true q5 true (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.spot_intro q4 q16 1 q5 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                              (Tropic.Pack.spot (Nat.pow 17 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 17 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 13))
                                              (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap
                                              (Tropic.Pack.spot (Nat.pow 17 13))))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q46) 1 (@Tropic.checked q4 q16 _ 17 rfl rfl) (Tropic.Step.pos_one q4) :)
                                         have q49 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q48)
                                         have q50 := Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q4 q16 1 q5 17 rfl rfl) (And.left (View.range z.v)) (Tropic.Step.cmp_link _ q30 _ _ q49 q7) (@Tropic.Mag.rightMark q4 q9 _ _ q10)
                                         have q52 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q39)
                                         have q55 := fun (q53 : Tropic.Good q4 false false q12) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q53)
                                         have q60 := fun (q51 : Tropic.Cmp q4 q30 q12 q5) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q12 17 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q5 17 rfl rfl) q51 q55
                                           (Tropic.Mag.twoMark q4 q8) :); have q57 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q12 17 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q52 _ q56)
                                           (@Tropic.checked q4 q16 _ 17 rfl rfl) :); have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 6 (Ej 17) 17 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q5 17 rfl rfl) (@And.right _ _
                                           (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q38) q57 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q5 17 rfl rfl) _ _ (Tropic.spot_intro q4 q16 6
                                           (Ej 17) 17 rfl rfl) q38 q7 _ q58 (@Tropic.checked q4 q16 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :)
                                         have q61 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q4 q16 0 q12 17 rfl rfl) _ _ q41 (Tropic.Step.cost_ub _ _ q60) q55 (Tropic.Mag.twoMark q4 q9)
                                         have q62 := Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.plus _ _ _ _ q50 _ q61)
                                         have q63 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q12 17 rfl rfl) _ q62 (@Tropic.checked q4 q16 _ 17 rfl rfl)
                                         have q64 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 6 (Ej 17) 17 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q5 17 rfl rfl) (@And.right _ _ (@EjS_cmp _))
                                           (Tropic.Step.cmp_z _ _ _ _ q38) q63
                                         have q65 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) 17 rfl rfl
                                         have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q5 17 rfl rfl) _ _ (Tropic.spot_intro q4 q16 6 (Ej 17) 17 rfl rfl) q38 q7 _ q64 q65
                                         have q67 := Tropic.spot_intro q4 q16 7 (Playhouse.bar z.toPlayhouse ^ 2 :) 17 rfl rfl
                                         have q68 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (Playhouse.high z.toPlayhouse).u) q14 q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
                                         have q69 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q4 q16 8 q14 17 rfl rfl) _ _ q67 _ rfl (Tropic.Step.cmp_z _ _ _ _ q68)
                                         have q70 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q9 _ q39) _ (Tropic.Mag.ofUnit _ _ q9 _ q69)
                                         have q71 := Tropic.spot_intro q4 q16 9 (Tropic.Step.cost q4 (Scale.v StageSize.R)) 17 rfl rfl
                                         have q72 := Tropic.Mag.marked _ _ _ _ _ q71 (@Tropic.Mag.rightMark q4 q9 _ _ (Tropic.Mag.rootMark q4 q9))
                                         have q73 := Tropic.spot_intro q4 q16 10 (Scale.v StageSize.R) 17 rfl rfl
                                         have q75 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q14 _) (@And.left _ _ (@Playhouse.facts _)))
                                         have q76 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q4 q16 15 _ 17 rfl rfl) q75
                                         have q79 := Settings.gaps ((Playhouse.high z.toPlayhouse).toSettings)
                                         have q80 := @Iff.mp (0 < q14) (¬Tropic.Good q4 true true q14) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q14) (And.left (And.right (And.right q79)))
                                         have q82 := fun (q74 : ¬Tropic.Promo q4 true q14 (Scale.v StageSize.R)) => have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10)))
                                           (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q73 q74) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15))) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q16 _ q14 _
                                           (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 15 _ 17 rfl rfl) _ _ q73 q14 _ (Tropic.spot_intro q4 q16 8 q14 17 rfl rfl) (@Tropic.Op.subRow q4 q14 _))) _ q77 :);
                                           (Tropic.Lin.finish q4 q16 true q14 true (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.spot_intro q4 q16 8 q14 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 17 15)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10)))
                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15))))) q78 0 (@Tropic.checked q4 q16 _ 17 rfl rfl) q80 :)
                                         have q83 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q82)
                                         have q84 := Tropic.Step.cmp_link _ q30 _ _ q83 (Tropic.Step.cmp_z _ _ _ _ q68)
                                         have q85 := Tropic.Mag.weak _ _ _ q30 _ _ q73 _ _ q71 (Tropic.Step.cost_lb q4 (Scale.v StageSize.R)) q84 (Tropic.Mag.twoMark q4 q9)
                                         have q86 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q85 2) _ (@Tropic.Mag.times q4 q16 q9 _ (@Tropic.Mag.weak q4 q16 q9 q30 q14 _ (Tropic.spot_intro q4 q16 8 q14 17 rfl rfl) _ _ q73 q83
                                           (Tropic.Step.cmp_z _ _ _ _ q68) (Tropic.Mag.twoMark q4 q9)) 2)
                                         have q87 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q72 2) _ q86
                                         have q90 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v StageSize.R) (Scale.v (Playhouse.high z.toPlayhouse).h) q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
                                         have q91 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q10)
                                         have q92 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 q16 11 _ 17 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q5 17 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q90) q91
                                         have q93 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q5 17 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 11 _ 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                           (@Settings.on_h _))) q7 _ q92 (@Tropic.checked q4 q16 _ 17 rfl rfl)
                                         have q95 := fun (q1 : ¬Scale.Mod (G z) (Playhouse.master z.toPlayhouse)) => have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q5 17 rfl rfl) _ _ q67 q1 q7 _
                                           (Tropic.Mag.plus _ _ _ _ q70 _ q87) (@Tropic.checked q4 q16 _ 17 rfl rfl) :); have q89 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q66) q88 :);
                                           (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q89 q93) :)
                                         exact Classical.byContradiction q95)

variable {x : z.Pool R} {f : z.Lineup I r} {p : HPrime}

lemma cargo (h : z.Laden x f) :
    z.heard x (Knobs.id (K := z.feed.knobs) R) =ₐ[z.G.v]
      z.strings * (z.cfg.multiple I * z.master) := by
  refine (z.size_image h.toFeed _).symm.trans ?_
  rw [Zone.image_id,h.weight,←Scale.res_mul h.mass z.full_mod,z.unit,
      ←Scale.res_mul z.strings_spec.2.2 (h.mass.mul z.full_mod)]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.v (G z)
   let q3 := Params.multiple (cfg z) I * Playhouse.master z.toPlayhouse
   let q4 := strings z * q3
   let q5 := Scale.R.val (Scale.res (G z) q4)
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Tropic.Step.one q8
   let q11 := q4 - Scale.R.val (Scale.res (base z).G q4)
   let q13 := Tropic.Step.two q8
   let q14 := q5 - q4
   let q15 : (Tropic.Basis q8) := { base := 17, env := Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q4) (Tropic.fork q8 2 (fun h => Params.multiple (cfg z) I) (Tropic.fork q8 3 (fun h =>
                                      Playhouse.bar z.toPlayhouse ^ 2) fun h => q3))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => strings z) fun h => q11) (Tropic.fork q8 7 (fun h => q14) (Tropic.fork q8 8 (fun h => q5) fun h =>
     Tropic.Op.sub q8 q9 (strings z)))) }
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q15 7 q14 17 rfl rfl) _ _ (Tropic.spot_intro q8 q15 1 q4 17 rfl rfl) _ _ (Tropic.spot_intro q8 q15 8 q5 17 rfl rfl) (Tropic.Op.subRow q8 q5 q4)
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q15 6 q11 17 rfl rfl) _ _ (Tropic.spot_intro q8 q15 8 q5 17 rfl rfl) _ _ (Tropic.spot_intro q8 q15 1 q4 17 rfl rfl) (Tropic.Op.subRow q8 q4 q5)
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ (Tropic.Lin.rzNeg _ _ _ q17)
   have q23 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
   have q24 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 200000000) (Q 300000000) q9) (@Iff.refl _) (Q_gap q23)
   have q25 := Tropic.Step.cmp_link q8 (Scale.v (Playhouse.high z.toPlayhouse).r) (Q 300000000) q9 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q24)
   have q34 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q15 0 q9 17 rfl rfl)
   have q35 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q34)
   have q36 := Tropic.spot_intro q8 q15 2 (Params.multiple (cfg z) I) 17 rfl rfl
   have q37 := Tropic.spot_intro q8 q15 3 (Playhouse.bar z.toPlayhouse ^ 2 :) 17 rfl rfl
   have q42 := Tropic.spot_intro q8 q15 5 (strings z) 17 rfl rfl
   have q48 := Tropic.spot_intro q8 q15 9 (Tropic.Op.sub q8 q9 (strings z)) 17 rfl rfl
   have q49 := @Iff.mp (1 ≤ strings z) (Tropic.Good q8 true true (Tropic.Op.sub q8 q9 (strings z))) (Tropic.Op.leSub q8 q9 (strings z)) (@And.left _ _ (@strings_spec z))
   have q53 := fun (q47 : ¬Tropic.Promo q8 true q9 (strings z)) => have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q42 q47) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 9))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q48 q49) :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q15 _ q9 _ (@Tropic.Lin.radd q8 q15 _ _ (@Tropic.spot_intro q8 q15 9 _ 17 rfl rfl) _ _ q42 q9 _
     (Tropic.spot_intro q8 q15 0 q9 17 rfl rfl) (@Tropic.Op.subRow q8 q9 _))) _ q50 :); (Tropic.Lin.finish q8 q15 true q9 true (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q8 q15 0 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))
                                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))))) q51 0
                                                                                           (@Tropic.checked q8 q15 _ 17 rfl rfl) (Tropic.Step.pos_one q8) :)
   have q54 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q53)
   have q55 := Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q8 q15 0 q9 17 rfl rfl) (And.right (@And.right _ _ (@strings_spec z))) (Tropic.Step.cmp_link _ q13 _ _ q54 q25) (Tropic.Mag.rootMark q8 q2)
   have q63 := fun (q61 : (Tropic.Good q8 false false (Playhouse.bar z.toPlayhouse ^ 2) :)) => Tropic.Step.cmp_z _ _ _ _ (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))) (@Iff.mp _ _
     (@Tropic.Step.pow_zero_link q8 _ _ 1 rfl) q61)
   have q64 := Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q8 q15 0 q9 17 rfl rfl) (full_mod z) q63 (Tropic.Mag.rootMark q8 q2)
   have q67 := fun (q1 : ¬AlmostEq q2 q5 q4) => have q22 := (fun (q21 : ¬Tropic.Cmp q8 q2 q9 q14) => q1 (@Iff.mpr _ _ (@Iff.refl _) q21) :); have q26 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q22) q25 :); have q28 := (fun
     (q12 : ¬Tropic.Cmp q8 q13 q14 q11) => have q19 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q15 6 q11 17 rfl rfl) q12 :); have q20 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q14 _ q18)
     (Tropic.Pack.spot (Nat.pow 17 6)) q19 :); (Tropic.Lin.finish q8 q15 false q14 true (Tropic.Pack.spot (Nat.pow 17 7)) (@Tropic.spot_intro q8 _ 7 q14 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6))
     (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.spot (Nat.pow 17 6))) q20 0 (@Tropic.checked q8 q15 _ 17 rfl rfl) q26 :) :); have q29 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q28) q26 :); have q31 := (fun (q10 : ¬Tropic.Cmp q8 q2 q9 q11) => have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q8 _ 6 q11 17 rfl rfl) _ _
     (@Tropic.spot_intro q8 _ 0 q9 17 rfl rfl) q10 q29 _ (@Tropic.Mag.plus q8 q15 q2 _ (@Tropic.Mag.weak q8 q15 q2 q2 q9 _ (@Tropic.spot_intro q8 q15 0 q9 17 rfl rfl) q14 _ (Tropic.spot_intro q8 q15 7 q14 17 rfl rfl)
     (Classical.byContradiction q22) q25 (@Tropic.Mag.rootMark q8 q2)) _ (@Tropic.Mag.weak q8 q15 q2 q13 q14 _ (Tropic.spot_intro q8 q15 7 q14 17 rfl rfl) q11 _ (Tropic.spot_intro q8 q15 6 q11 17 rfl rfl) (Classical.byContradiction q28) q26
     (@Tropic.Mag.twoMark q8 q2))) (@Tropic.checked q8 q15 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q30 :) :); have q33 := (fun (q6 : Tropic.Cmp q8 q2 q4 q9) => @Iff.mp _ (¬Tropic.Cmp q8 q2 q9 q11) (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx _ q4) q6) (Classical.byContradiction q31) :); have q40 := (fun (q38 : Tropic.Good q8 false false q3) => have q39 := (Tropic.Step.prod_right q8 (strings z) q3 q4 rfl q38 :); (Tropic.Step.cmp_z _ _ _ _ q33 q39 :) :);
     have q41 := (Tropic.Mag.ofMul _ _ _ _ q36 _ _ q37 _ _ (Tropic.spot_intro q8 q15 4 q3 17 rfl rfl) rfl q40 :); have q43 := (Tropic.Mag.ofMul _ _ _ _ q42 _ _ (Tropic.spot_intro q8 q15 4 q3 17 rfl rfl) _ _
     (Tropic.spot_intro q8 q15 1 q4 17 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q33) :); have q44 := (Tropic.Mag.ofUnit _ _ q2 _ q41 :); have q45 := (Tropic.Mag.ofUnit _ _ q2 _ q43 :); have q46 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.times _ _ _ _ q35 2) _ (Tropic.Mag.plus _ _ _ _ q44 _ q45) :); have q59 := (fun (q56 : Tropic.Good q8 false false (Params.multiple (cfg z) I)) => have q57 := (Tropic.Step.prod_left q8 (Params.multiple (cfg z) I)
     (Playhouse.bar z.toPlayhouse ^ 2 :) q3 rfl q56 :); have q58 := (Tropic.Step.prod_right q8 (strings z) q3 q4 rfl q57 :); (Tropic.Step.cmp_z _ _ _ _ q33 q58 :) :); have q60 := (Tropic.Mag.weak _ _ _ _ _ _ q36 _ _
     (Tropic.spot_intro q8 q15 0 q9 17 rfl rfl) (Laden.mass h) q59 (Tropic.Mag.rootMark q8 q2) :); have q65 := (Tropic.Mag.plus _ _ _ _ q55 _ (Tropic.Mag.plus _ _ _ _ q60 _ q64) :); have q66 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q4 17 rfl rfl) q33 q25 _ (Tropic.Mag.plus _ _ _ _ q46 _ q65) (@Tropic.checked q8 q15 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q66 :)
   exact Classical.byContradiction q67)

variable [PrismAPI] [HFinite I]

set_option maxHeartbeats 4000000 in
lemma weight_flood (h : z.Laden x f) (hp : z.cfg.Has p) :
    (z.flood p x).dim.val =ₐ[z.G.v]
      z.strings * z.cfg.vol (I := I) (p := p) z.cfg.sea z.cfg.earth := by
  refine AlmostEq.trans ?_ ((z.cfg.vol_all hp h.mass).symm.mul_left z.strings_spec.2.2)
  have d : 2*z.base.B = z.G.res (2*z.bar) := by
    unfold Params.B
    rw [Scale.res_mul, Scale.res_ofNat]
    · (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
       let q5 := Tropic.Step.one q4
       have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Tropic.Step.two q4) (Scale.v (G z)) q5) (Iff.refl (¬Grow 2 (Scale.v (cfg z).G) 1)) (And.left (Settings.on_G ((cfg z).toSettings)))
       have q7 := And.right (@And.right _ _ (Settings.on_G ((cfg z).toSettings)))
       have q8 := Tropic.Step.cmp_link q4 (Scale.v (G z)) (Scale.v (G z)) q5 q7 (Tropic.Step.cmp_z _ _ _ _ q6)
       have q10 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) fun h => 2 }) 1 2 7 rfl rfl
       have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) fun h => 2 }) 0 q5 7 rfl rfl
       have q12 := Tropic.Lin.rscale _ _ _ _ q10 _ _ q11 _ _ (Tropic.Op.castRow q4 2)
       have q13 := Tropic.Lin.ofZero q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) fun h => 2 }) true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times
         (Tropic.Pack.spot (Nat.pow 7 0)) 2)))) (Tropic.Lin.rzNeg _ _ _ q12)
       have q15 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2)
       have q17 := fun (q9 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) 2 q5) => have q14 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q11 q9) 2 :);
         (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q13 _ q14) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q15 :)
       have q19 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q5) fun h => 2 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
       have q21 := fun (q1 : ¬Scale.Mod (G z) 2) => have q18 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q11 (Classical.byContradiction q17) (Tropic.Step.cmp_z q4 (Scale.v (G z)) 2 q5 q1) (Tropic.Mag.twoMark q4 (Scale.v (G z))) :);
         have q20 := (Tropic.Mag.forceOut _ _ _ _ _ _ q11 _ _ q10 q1 q8 _ q18 q19 :); (Tropic.Mag.finish _ _ q20 :)
       exact Classical.byContradiction q21)
    · (set_option backward.isDefEq.respectTransparency false in
       have q2 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
       have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
       let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
       let q5 := Tropic.Step.one q4
       have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 300000000) (Q 400000000) q5) (@Iff.refl _) (Q_gap q2)
       have q7 := Tropic.Step.cmp_link q4 (Scale.v (Playhouse.high z.toPlayhouse).h) (Q 400000000) q5 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
       let q8 := Ej 0
       have q9 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Q 400000000) q8) (Scale.v (G z))) (Scale.v StageSize.R))
       have q10 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9)
       let q11 := Tropic.Step.cost q4 (Scale.v (EjS 17))
       let q12 := Q 510000000
       let q13 := (Playhouse.high z.toPlayhouse).bar
       have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
       let q15 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 6 (Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q11) (Tropic.fork q4 1 (fun h => q5) fun h => Scale.v (EjS 17))) (Tropic.fork q4 4 (Tropic.fork q4 3 (fun h => q12)
                                          fun h => Tropic.Step.cost q4 q8) (Tropic.fork q4 5 (fun h => q8) fun h => Ej 17))) (Tropic.fork q4 10 (Tropic.fork q4 8 (Tropic.fork q4 7 (fun h => q13) fun h => Tropic.Step.cost q4
         (Scale.v StageSize.R)) (Tropic.fork q4 9 (fun h => Scale.v StageSize.R) fun h => Scale.v (Playhouse.high z.toPlayhouse).h)) (Tropic.fork q4 12 (Tropic.fork q4 11 (fun h => 2) fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 17)))
         (Tropic.fork q4 13 (fun h => Tropic.Op.sub q4 q8 q12) fun h => Tropic.Op.sub q4 q13 (Scale.v StageSize.R)))) }
       have q16 := Tropic.spot_intro q4 q15 4 (Tropic.Step.cost q4 q8) 11 rfl rfl
       have q17 := Tropic.Mag.marked _ _ _ _ _ q16 (Tropic.Mag.rightMark _ _ _ _ q10)
       have q18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 1 q5 11 rfl rfl))) _ q17
       have q20 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q4 q15 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 13 _ 11 rfl rfl) q12 _ (Tropic.spot_intro q4 q15 3 q12 11 rfl rfl) q8 _
         (Tropic.spot_intro q4 q15 5 q8 11 rfl rfl) (@Tropic.Op.subRow q4 q8 q12)))
       have q22 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q8 q12)) (Tropic.Op.eqSub q4 q8 q12) (And.left (And.right (Ej_trigger 0)))
       have q23 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q4 q15 13 _ 11 rfl rfl) (Tropic.Step.of_zero _ _ false q22)
       have q26 := fun (q19 : ¬Tropic.Promo q4 true q12 q8) => have q21 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q15 5 q8 11 rfl rfl) q19 :); have q24 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 11 5))) q21 (Tropic.Pack.spot (Nat.pow 11 13)) q23 :); (Tropic.Lin.finish q4 q15 true q12 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q4 q15 3 q12 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 13)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))
                                                                            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Pack.spot (Nat.pow 11 13)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q24) 0
                                                                            (@Tropic.checked q4 q15 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q12) (@And.left _ _ (@Q_large _))) :)
       have q27 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q26)
       have q28 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
       have q29 := @Iff.mp _ (¬Tropic.Cmp q4 (Q 400000000) q12 q5) (@Iff.refl _) (Q_gap q28)
       let q30 := Tropic.Step.two q4
       have q31 := Tropic.Step.cmp_link _ q30 _ _ q27 (Tropic.Step.cmp_z _ _ _ _ q29)
       have q32 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 (Q 400000000) q8) (Scale.v (G z))) (Scale.v StageSize.R))
       have q33 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q4 q15 5 q8 11 rfl rfl) _ _ q16 (Tropic.Step.cost_lb q4 q8) q31 q32
       have q34 := Tropic.Mag.plus _ _ _ _ q33 _ (@Tropic.Mag.weak q4 q15 _ q30 q12 _ (Tropic.spot_intro q4 q15 3 q12 11 rfl rfl) q8 _ (Tropic.spot_intro q4 q15 5 q8 11 rfl rfl) q27 (Tropic.Step.cmp_z _ _ _ _ q29) q32)
       have q35 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
       have q36 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 3 q12 11 rfl rfl) q29 q7 _ (Tropic.Mag.plus _ _ _ _ q18 _ q34) q35
       have q37 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
       have q38 := @Iff.mp _ (¬Tropic.Cmp q4 q8 (Ej 17) q5) (@Iff.refl _) q37
       have q39 := Tropic.spot_intro q4 q15 2 (Scale.v (EjS 17)) 11 rfl rfl
       have q41 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q15 _ (@Tropic.Lin.rscale q4 q15 _ _ (@Tropic.spot_intro q4 q15 11 _ 11 rfl rfl) q5 _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _
         (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 12 _ 11 rfl rfl) _ _ q39 _ _ (@Tropic.spot_intro q4 q15 11 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
       have q42 := Tropic.spot_intro q4 q15 12 (Tropic.Op.sub q4 2 (Scale.v (EjS 17))) 11 rfl rfl
       have q43 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v (EjS 17)))) (Tropic.Op.leSub q4 2 (Scale.v (EjS 17))) (Scale.two_le (EjS 17))
       have q46 := fun (q40 : ¬Tropic.Promo q4 true q5 (Scale.v (EjS 17))) => have q44 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q39 q40) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 11 12))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q42 q43) :); (Tropic.Lin.finish q4 q15 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                               (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 12)) (Tropic.Pack.spot (Nat.pow 11 2)))
                                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap
                                                                                               (Tropic.Pack.spot (Nat.pow 11 12))))) (Tropic.Lin.plus _ _ _ _ _ q41 _ q44) 1 (@Tropic.checked q4 q15 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
       have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
       have q48 := Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) (And.left (View.range z.v)) (Tropic.Step.cmp_link _ q30 _ _ q47 q7) (@Tropic.Mag.rightMark q4 _ _ _ (Tropic.Mag.leftMark _ _ _ _ q9))
       have q50 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl)
       have q51 := Tropic.Mag.ofUnit _ _ q8 _ (Tropic.Mag.negUnit _ _ _ q50)
       have q54 := fun (q52 : Tropic.Good q4 false false q11) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q52)
       have q59 := fun (q49 : Tropic.Cmp q4 q30 q11 q5) => have q55 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q11 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) q49 q54 (Tropic.Mag.twoMark q4 q8) :);
         have q56 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q11 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q51 _ q55) (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q57 := (Tropic.Mag.weak _ _ _ _ _ _
         (Tropic.spot_intro q4 q15 6 (Ej 17) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q38) q56 :); have q58 := (Tropic.Mag.forceOut _ _ _ _ _ _
         (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 6 (Ej 17) 11 rfl rfl) q38 q7 _ q57 (@Tropic.checked q4 q15 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q58 :)
       have q60 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q4 q15 0 q11 11 rfl rfl) _ _ q39 (Tropic.Step.cost_ub _ _ q59) q54 q32
       have q61 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q15 _ _ (@Tropic.Mag.negUnit q4 q15 _ (@Tropic.Mag.ofOne q4 q15 _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q48 _ q60)
       have q62 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q15 0 q11 11 rfl rfl) _ q61 (@Tropic.checked q4 q15 _ 11 rfl rfl)
       have q63 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q15 6 (Ej 17) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q38) q62
       have q64 := Tropic.checked q4 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 11 6))))) 11 rfl rfl
       have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 6 (Ej 17) 11 rfl rfl) q38 q7 _ q63 q64
       have q66 := Tropic.spot_intro q4 q15 9 (Scale.v StageSize.R) 11 rfl rfl
       have q67 := Tropic.spot_intro q4 q15 8 (Tropic.Step.cost q4 (Scale.v StageSize.R)) 11 rfl rfl
       have q69 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q4 q13 _) (@And.left _ _ (@Playhouse.facts _)))
       have q70 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q4 q15 14 _ 11 rfl rfl) q69
       have q73 := Settings.gaps ((Playhouse.high z.toPlayhouse).toSettings)
       have q74 := @Iff.mp (0 < q13) (¬Tropic.Good q4 true true q13) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q13) (And.left (And.right (And.right q73)))
       have q76 := fun (q68 : ¬Tropic.Promo q4 true q13 (Scale.v StageSize.R)) => have q71 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q66 q68) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 11 14))) q70 :); have q72 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q4 q15 _ q13 _ (@Tropic.Lin.radd q4 q15 _ _ (@Tropic.spot_intro q4 q15 14 _ 11 rfl rfl) _ _ q66 q13 _
         (Tropic.spot_intro q4 q15 7 q13 11 rfl rfl) (@Tropic.Op.subRow q4 q13 _))) _ q71 :); (Tropic.Lin.finish q4 q15 true q13 true (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.spot_intro q4 q15 7 q13 11 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 14)) (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 11 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 11 14))))) q72 0 (@Tropic.checked q4 q15 _ 11 rfl rfl) q74 :)
       have q77 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q76)
       have q78 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v (Playhouse.high z.toPlayhouse).u) q13 q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
       have q79 := Tropic.Step.cmp_link _ q30 _ _ q77 (Tropic.Step.cmp_z _ _ _ _ q78)
       have q80 := Tropic.Mag.weak _ _ _ q30 _ _ q66 _ _ q67 (Tropic.Step.cost_lb q4 (Scale.v StageSize.R)) q79 q32
       have q81 := Tropic.Mag.plus _ _ _ _ q80 _ (@Tropic.Mag.weak q4 q15 _ q30 q13 _ (Tropic.spot_intro q4 q15 7 q13 11 rfl rfl) _ _ q66 q77 (Tropic.Step.cmp_z _ _ _ _ q78) q32)
       have q82 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q4 q15 _ _ (@Tropic.Mag.ofUnit q4 q15 _ _ q50) _ (@Tropic.Mag.marked q4 q15 _ _ _ (@Tropic.spot_intro q4 q15 8 _ 11 rfl rfl) (@Tropic.Mag.rightMark q4 _ _ _ q9))) _ q81
       have q85 := @Iff.mp _ (¬Tropic.Cmp q4 (Scale.v StageSize.R) (Scale.v (Playhouse.high z.toPlayhouse).h) q5) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
       have q86 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q4 q15 10 _ 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q85) (@Tropic.Mag.leftMark q4 _ _ q8 q10)
       have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q15 10 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))) q7 _ q86
         (@Tropic.checked q4 q15 _ 11 rfl rfl)
       have q89 := fun (q1 : ¬Scale.Mod (G z) (Playhouse.bar z.toPlayhouse)) => have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q15 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q15 7 q13 11 rfl rfl) q1 q7 _ q82
         (@Tropic.checked q4 q15 _ 11 rfl rfl) :); have q84 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q36 q65) q83 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q84 q87) :)
       exact Classical.byContradiction q89)
  have m : z.G.Mod (2*z.bar) := by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let q3 := 2 * Playhouse.bar z.toPlayhouse
                                    have q4 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
                                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                    let q7 := Tropic.Step.one q6
                                    have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 300000000) (Q 400000000) q7) (@Iff.refl _) (Q_gap q4)
                                    have q9 := Tropic.Step.cmp_link q6 (Scale.v (Playhouse.high z.toPlayhouse).h) (Q 400000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                    let q10 := Ej 0
                                    have q11 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 400000000) q10) (Scale.v (G z))) (Scale.v StageSize.R))
                                    have q12 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
                                    let q13 := Tropic.Step.cost q6 (Scale.v (EjS 17))
                                    let q14 := Q 510000000
                                    let q15 := (Playhouse.high z.toPlayhouse).bar
                                    let q16 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q7) (Tropic.fork q6 2 (fun h => Scale.v (EjS 17))
                                                                       fun h => q14)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q10) fun h => q10) (Tropic.fork q6 6 (fun h => Ej 17) fun h => q3))) (Tropic.fork q6 11
                                      (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (Scale.v StageSize.R)) fun h => Scale.v StageSize.R) (Tropic.fork q6 10 (fun h => q15) fun h => Scale.v
                                      (Playhouse.high z.toPlayhouse).h)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v (EjS 17))) (Tropic.fork q6 14 (fun h => Tropic.Op.sub q6 q10 q14) fun h =>
                                      Tropic.Op.sub q6 q15 (Scale.v StageSize.R)))) }
                                    have q17 := Tropic.spot_intro q6 q16 4 (Tropic.Step.cost q6 q10) 11 rfl rfl
                                    have q18 := Tropic.Mag.marked _ _ _ _ _ q17 (Tropic.Mag.rightMark _ _ _ _ q12)
                                    have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl))) _ q18
                                    have q21 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 14 _ 11 rfl rfl) q14 _ (Tropic.spot_intro q6 q16 3 q14 11 rfl rfl) q10 _
                                      (Tropic.spot_intro q6 q16 5 q10 11 rfl rfl) (@Tropic.Op.subRow q6 q10 q14)))
                                    have q23 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q10 q14)) (Tropic.Op.eqSub q6 q10 q14) (And.left (And.right (Ej_trigger 0)))
                                    have q24 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q6 q16 14 _ 11 rfl rfl) (Tropic.Step.of_zero _ _ false q23)
                                    have q27 := fun (q20 : ¬Tropic.Promo q6 true q14 q10) => have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 5 q10 11 rfl rfl) q20 :); have q25 := (Tropic.Lin.plus _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q22 (Tropic.Pack.spot (Nat.pow 11 14)) q24 :);
                                      (Tropic.Lin.finish q6 q16 true q14 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q6 q16 3 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 11 14)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))
                                         (Tropic.Pack.spot (Nat.pow 11 14)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q25) 0 (@Tropic.checked q6 q16 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q14) (@And.left _ _ (@Q_large _))) :)
                                    have q28 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27)
                                    have q29 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
                                    have q30 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 400000000) q14 q7) (@Iff.refl _) (Q_gap q29)
                                    let q31 := Tropic.Step.two q6
                                    have q32 := Tropic.Step.cmp_link _ q31 _ _ q28 (Tropic.Step.cmp_z _ _ _ _ q30)
                                    have q33 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 400000000) q10) (Scale.v (G z))) (Scale.v StageSize.R))
                                    have q34 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q6 q16 5 q10 11 rfl rfl) _ _ q17 (Tropic.Step.cost_lb q6 q10) q32 q33
                                    have q35 := Tropic.Mag.plus _ _ _ _ q34 _ (@Tropic.Mag.weak q6 q16 _ q31 q14 _ (Tropic.spot_intro q6 q16 3 q14 11 rfl rfl) q10 _ (Tropic.spot_intro q6 q16 5 q10 11 rfl rfl) q28
                                      (Tropic.Step.cmp_z _ _ _ _ q30) q33)
                                    have q36 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                    have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 3 q14 11 rfl rfl) q30 q9 _ (Tropic.Mag.plus _ _ _ _ q19 _ q35) q36
                                    have q38 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
                                    have q39 := @Iff.mp _ (¬Tropic.Cmp q6 q10 (Ej 17) q7) (@Iff.refl _) q38
                                    have q40 := Tropic.spot_intro q6 q16 2 (Scale.v (EjS 17)) 11 rfl rfl
                                    have q42 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q16 _ (@Tropic.Lin.rscale q6 q16 _ _ (@Tropic.spot_intro q6 q16 12 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) 1 2
                                      (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 13 _ 11 rfl rfl) _ _ q40 _ _ (@Tropic.spot_intro q6 q16 12 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                    have q43 := Tropic.spot_intro q6 q16 13 (Tropic.Op.sub q6 2 (Scale.v (EjS 17))) 11 rfl rfl
                                    have q44 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v (EjS 17)))) (Tropic.Op.leSub q6 2 (Scale.v (EjS 17))) (Scale.two_le (EjS 17))
                                    have q47 := fun (q41 : ¬Tropic.Promo q6 true q7 (Scale.v (EjS 17))) => have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q40 q41)
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q43 q44) :);
                                      (Tropic.Lin.finish q6 q16 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                         (Tropic.Pack.spot (Nat.pow 11 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 13))
                                         (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 11 13))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q45) 1 (@Tropic.checked q6 q16 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                                    have q48 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47)
                                    have q49 := Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) (And.left (View.range z.v)) (Tropic.Step.cmp_link _ q31 _ _ q48 q9) (@Tropic.Mag.rightMark q6 _ _ _
                                      (Tropic.Mag.leftMark _ _ _ _ q11))
                                    have q51 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl)
                                    have q52 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q51)
                                    have q55 := fun (q53 : Tropic.Good q6 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q53)
                                    have q60 := fun (q50 : Tropic.Cmp q6 q31 q13 q7) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) q50 q55
                                      (Tropic.Mag.twoMark q6 q10) :); have q57 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q13 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q52 _ q56) (@Tropic.checked q6 q16 _ 11 rfl rfl) :);
                                      have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 6 (Ej 17) 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) (@And.right _ _ (@EjS_cmp _))
                                      (Tropic.Step.cmp_z _ _ _ _ q39) q57 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 6 (Ej 17) 11 rfl rfl) q39 q9 _ q58
                                      (@Tropic.checked q6 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :)
                                    have q61 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q6 q16 0 q13 11 rfl rfl) _ _ q40 (Tropic.Step.cost_ub _ _ q60) q55 q33
                                    have q62 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q16 _ _ (@Tropic.Mag.negUnit q6 q16 _ (@Tropic.Mag.ofOne q6 q16 _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl)))) _
                                      (Tropic.Mag.plus _ _ _ _ q49 _ q61)
                                    have q63 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q13 11 rfl rfl) _ q62 (@Tropic.checked q6 q16 _ 11 rfl rfl)
                                    have q64 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 6 (Ej 17) 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q39) q63
                                    have q65 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) 11 rfl rfl
                                    have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 6 (Ej 17) 11 rfl rfl) q39 q9 _ q64 q65
                                    have q67 := Tropic.spot_intro q6 q16 9 (Scale.v StageSize.R) 11 rfl rfl
                                    have q68 := Tropic.spot_intro q6 q16 8 (Tropic.Step.cost q6 (Scale.v StageSize.R)) 11 rfl rfl
                                    have q70 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q15 _) (@And.left _ _ (@Playhouse.facts _)))
                                    have q71 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q6 q16 15 _ 11 rfl rfl) q70
                                    have q74 := Settings.gaps ((Playhouse.high z.toPlayhouse).toSettings)
                                    have q75 := @Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q15) (And.left (And.right (And.right q74)))
                                    have q77 := fun (q69 : ¬Tropic.Promo q6 true q15 (Scale.v StageSize.R)) => have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))
                                      (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q67 q69) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15))) q71 :); have q73 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q16 _ q15 _
                                      (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 15 _ 11 rfl rfl) _ _ q67 q15 _ (Tropic.spot_intro q6 q16 10 q15 11 rfl rfl) (@Tropic.Op.subRow q6 q15 _))) _ q72 :);
                                      (Tropic.Lin.finish q6 q16 true q15 true (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.spot_intro q6 q16 10 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 11 15)) (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 11 15))))) q73 0 (@Tropic.checked q6 q16 _ 11 rfl rfl) q75 :)
                                    have q78 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q77)
                                    have q79 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Playhouse.high z.toPlayhouse).u) q15 q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
                                    have q80 := Tropic.Step.cmp_link _ q31 _ _ q78 (Tropic.Step.cmp_z _ _ _ _ q79)
                                    have q81 := Tropic.Mag.weak _ _ _ q31 _ _ q67 _ _ q68 (Tropic.Step.cost_lb q6 (Scale.v StageSize.R)) q80 q33
                                    have q83 := Tropic.Op.scaleMul q6 2 q15 q3 1 2 rfl (Tropic.Op.castRow q6 2)
                                    have q84 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q16 7 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 10 q15 11 rfl rfl) _ _ q83
                                    have q85 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q84)
                                    have q95 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v StageSize.R) (Scale.v (Playhouse.high z.toPlayhouse).h) q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
                                    have q96 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 q16 11 _ 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q95)
                                      (@Tropic.Mag.leftMark q6 _ _ q10 q12)
                                    have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 11 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                      (@Settings.on_h _))) q9 _ q96 (@Tropic.checked q6 q16 _ 11 rfl rfl)
                                    have q99 := fun (q1 : ¬Scale.Mod (G z) q3) => have q89 := (fun (q82 : ¬Tropic.Cmp q6 q31 q3 q15) => have q86 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                      (Tropic.spot_intro q6 q16 10 q15 11 rfl rfl) q82 :); have q87 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) q86 2 :); (Tropic.Lin.finish q6 q16 false q3 true
                                      (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.spot_intro q6 q16 7 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1)
                                      (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 10)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) 2)) (Tropic.Lin.plus _ _ _ _ _ q85 _ q87) 0
                                      (@Tropic.checked q6 q16 _ 11 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.v (G z)) q3 q7 q1) :) :); have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 7 q3 11 rfl rfl) _ _
                                      (Tropic.spot_intro q6 q16 10 q15 11 rfl rfl) (Classical.byContradiction q89) (Tropic.Step.cmp_z q6 (Scale.v (G z)) q3 q7 q1) q33 :); have q91 := (Tropic.Mag.plus _ _ _ _ q90 _
                                      (@Tropic.Mag.weak q6 q16 _ q31 q15 _ (Tropic.spot_intro q6 q16 10 q15 11 rfl rfl) _ _ q67 q78 (Tropic.Step.cmp_z _ _ _ _ q79) q33) :); have q92 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q16 _ _
                                      (@Tropic.Mag.ofUnit q6 q16 _ _ q51) _ (@Tropic.Mag.marked q6 q16 _ _ _ (@Tropic.spot_intro q6 q16 8 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q11))) _ (Tropic.Mag.plus _ _ _ _ q81 _ q91) :);
                                      have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 7 q3 11 rfl rfl) q1 q9 _ q92 (@Tropic.checked q6 q16 _ 11 rfl rfl) :);
                                      have q94 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q66) q93 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q94 q97) :)
                                    exact Classical.byContradiction q99)
  rw [flood,Chassis.red₂,z.base.Q.dim_red_pos hp,h.weight,d,mul_left_comm,z.unit,
    ←Scale.res_mul h.mass z.full_mod, ←Scale.res_mul m (h.mass.mul z.full_mod),
    ←Scale.res_mul z.strings_spec.2.2 (m.mul (h.mass.mul z.full_mod))]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Scale.v (G z)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := strings z * (2 * Playhouse.bar z.toPlayhouse * (Params.multiple (cfg z) I * Playhouse.master z.toPlayhouse))
   let q5 := Scale.R.val (Scale.res (G z) q4)
   let q6 := (cfg z).bar
   let q7 := Params.multiple (cfg z) I * Params.wideMaster (cfg z)
   let q8 := 2 * q6 * q7
   let q9 := strings z * q8
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Tropic.Step.one q12
   have q14 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
   have q15 := @Iff.mp _ (¬Tropic.Cmp q12 (Q 200000000) (Q 300000000) q13) (@Iff.refl _) (Q_gap q14)
   have q16 := Tropic.Step.cmp_link q12 (Scale.v (cfg z).r) (Q 300000000) q13 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q15)
   let q17 := q4 - Scale.R.val (Scale.res (base z).G q4)
   let q18 := q5 - q9
   let q19 : (Tropic.Basis q12) := { base := 33, env := Tropic.fork q12 5 (Tropic.fork q12 2 (Tropic.fork q12 0 (fun h => q17) (Tropic.fork q12 1 (fun h => q13) fun h => q18)) (Tropic.fork q12 3 (fun h => q9) (Tropic.fork q12 4 (fun h =>
                                       q6) fun h => q6 ^ 2))) (Tropic.fork q12 8 (Tropic.fork q12 6 (fun h => Params.multiple (cfg z) I) (Tropic.fork q12 7 (fun h => q7) fun h => 2 * q6)) (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => q8)
     fun h => strings z) (Tropic.fork q12 11 (fun h => Tropic.Op.sub q12 q13 (strings z)) fun h => q5))) }
   have q20 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q19 1 q13 33 rfl rfl)
   have q21 := Tropic.Mag.ofUnit _ _ q2 _ (Tropic.Mag.negUnit _ _ _ q20)
   have q22 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v (cfg z).u) q6 q13) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
   have q23 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q12 q19 4 q6 33 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 5 _ 33 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q22)
   have q24 := Tropic.Mag.times _ _ _ _ q21 4
   have q25 := Tropic.Mag.ofUnit _ _ q2 _ q23
   have q26 := Tropic.spot_intro q12 q19 6 (Params.multiple (cfg z) I) 33 rfl rfl
   have q38 := Tropic.spot_intro q12 q19 10 (strings z) 33 rfl rfl
   have q40 := Tropic.spot_intro q12 q19 11 (Tropic.Op.sub q12 q13 (strings z)) 33 rfl rfl
   have q41 := @Iff.mp (1 ≤ strings z) (Tropic.Good q12 true true (Tropic.Op.sub q12 q13 (strings z))) (Tropic.Op.leSub q12 q13 (strings z)) (@And.left _ _ (@strings_spec z))
   have q45 := fun (q39 : ¬Tropic.Promo q12 true q13 (strings z)) => have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q38 q39) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 33 11))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q40 q41) :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q19 _ q13 _ (@Tropic.Lin.radd q12 q19 _ _ (@Tropic.spot_intro q12 q19 11 _ 33 rfl rfl) _ _ q38 q13 _
     (Tropic.spot_intro q12 q19 1 q13 33 rfl rfl) (@Tropic.Op.subRow q12 q13 _))) _ q42 :); (Tropic.Lin.finish q12 q19 true q13 true (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.spot_intro q12 q19 1 q13 33 rfl rfl) (Tropic.Pack.plus
                                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                               (Nat.pow 33 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                               (Nat.pow 33 11))))) q43 0 (@Tropic.checked q12 q19 _ 33 rfl rfl) (Tropic.Step.pos_one q12) :)
   have q46 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q45)
   let q47 := Tropic.Step.two q12
   have q48 := Tropic.Mag.weak _ _ _ _ _ _ q38 _ _ (Tropic.spot_intro q12 q19 1 q13 33 rfl rfl) (And.right (@And.right _ _ (@strings_spec z))) (Tropic.Step.cmp_link _ q47 _ _ q46 q16) (Tropic.Mag.rootMark q12 q2)
   have q51 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rscale q12 q19 _ _ (@Tropic.spot_intro q12 q19 8 _ 33 rfl rfl) q6 _ (Tropic.spot_intro q12 q19 4 q6 33 rfl rfl) 1 2 (@Tropic.Op.scaleMul q12 _ q6 _ 1 2 rfl
     (@Tropic.Op.castRow q12 2)))
   have q53 := Settings.gaps ((Playhouse.high z.toPlayhouse).toSettings)
   have q54 := @Iff.mp (0 < (Playhouse.high z.toPlayhouse).bar) (¬Tropic.Good q12 true true q6) (Tropic.Op.ltNot q12 (Tropic.Step.zero q12) q6) (And.left (And.right (And.right q53)))
   have q56 := fun (q50 : ¬Tropic.Promo q12 true q6 (2 * q6)) => have q52 := (Tropic.Lin.plus _ _ _ _ _ q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))) (@Tropic.Lin.ofNotPromo q12 q19 q6 _ _ _
     (@Tropic.spot_intro q12 q19 8 _ 33 rfl rfl) q50) :); (Tropic.Lin.finish q12 q19 true q6 true (Tropic.Pack.spot (Nat.pow 33 4)) (Tropic.spot_intro q12 q19 4 q6 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                             (Tropic.Pack.spot (Nat.pow 33 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 4)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))) q52 1
                                                             (@Tropic.checked q12 q19 _ 33 rfl rfl) q54 :)
   have q57 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q56)
   have q58 := Tropic.Step.cmp_link _ q47 _ _ q57 (Tropic.Step.cmp_z _ _ _ _ q22)
   have q59 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q12 q19 8 _ 33 rfl rfl) _ _ (Tropic.spot_intro q12 q19 1 q13 33 rfl rfl) m q58 (Tropic.Mag.rootMark q12 q2)
   have q68 := fun (q10 : ¬Tropic.Cmp q12 q2 q9 q13) => have q29 := (fun (q27 : Tropic.Good q12 false false q7) => have q28 := (Tropic.Step.prod_right q12 (strings z) q8 q9 rfl (@Tropic.Step.prod_right q12 _ q7 q8 rfl q27) :);
     (Tropic.Step.cmp_z _ _ _ _ q10 q28 :) :); have q30 := (Tropic.Mag.ofMul _ _ _ _ q26 _ _ (@Tropic.spot_intro q12 q19 5 _ 33 rfl rfl) _ _ (Tropic.spot_intro q12 q19 7 q7 33 rfl rfl) rfl q29 :); have q33 := (fun
     (q31 : Tropic.Good q12 false false q8) => have q32 := (Tropic.Step.prod_right q12 (strings z) q8 q9 rfl q31 :); (Tropic.Step.cmp_z _ _ _ _ q10 q32 :) :); have q34 := (Tropic.Mag.ofMul _ _ _ _
     (@Tropic.spot_intro q12 q19 8 _ 33 rfl rfl) _ _ (Tropic.spot_intro q12 q19 7 q7 33 rfl rfl) _ _ (Tropic.spot_intro q12 q19 9 q8 33 rfl rfl) rfl q33 :); have q35 := (Tropic.Mag.ofUnit _ _ q2 _ q30 :);
     have q36 := (Tropic.Mag.ofUnit _ _ q2 _ q34 :); have q37 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q24 _ q25) _ (Tropic.Mag.plus _ _ _ _ q35 _ q36) :); have q49 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q19 q2 _
     (@Tropic.Mag.ofMul q12 q19 _ _ (@Tropic.spot_intro q12 q19 10 _ 33 rfl rfl) q8 _ (Tropic.spot_intro q12 q19 9 q8 33 rfl rfl) q9 _ (@Tropic.spot_intro q12 q19 3 q9 33 rfl rfl) rfl (@Tropic.Step.cmp_z q12 q2 q9 q13 q10))) _ q48 :);
     have q62 := (fun (q60 : Tropic.Good q12 false false (Params.multiple (cfg z) I)) => have q61 := (Tropic.Step.prod_right q12 (strings z) q8 q9 rfl (@Tropic.Step.prod_right q12 _ q7 q8 rfl (@Tropic.Step.prod_left q12 _ _ q7 rfl q60)) :);
     (Tropic.Step.cmp_z _ _ _ _ q10 q61 :) :); have q63 := (Tropic.Mag.weak _ _ _ _ _ _ q26 _ _ (Tropic.spot_intro q12 q19 1 q13 33 rfl rfl) (Laden.mass h) q62 (Tropic.Mag.rootMark q12 q2) :); have q64 := (Tropic.Mag.plus _ _ _ _ q63 _
     (@Tropic.Mag.times q12 q19 q2 _ (@Tropic.Mag.weak q12 q19 q2 q47 q6 _ (Tropic.spot_intro q12 q19 4 q6 33 rfl rfl) _ _ (@Tropic.spot_intro q12 q19 8 _ 33 rfl rfl) q57 (Tropic.Step.cmp_z _ _ _ _ q22) (@Tropic.Mag.twoMark q12 q2)) 2) :);
     have q65 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q59 3) _ q64 :); have q66 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q49 _ q65) :); have q67 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q12 _ 1 q13 33 rfl rfl) _ _ (@Tropic.spot_intro q12 _ 3 q9 33 rfl rfl) q10 q16 _ q66 (@Tropic.checked q12 q19 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q67 :)
   have q69 := Tropic.Op.impApp _ _ (@Scale.res_approx ((base z).G) q4) (Classical.byContradiction q68)
   have q70 := @Iff.mp _ (¬Tropic.Cmp q12 q2 q13 q17) (@Iff.refl _) q69
   have q72 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q19 _ (@Tropic.Lin.radd q12 q19 q18 _ (Tropic.spot_intro q12 q19 2 q18 33 rfl rfl) q9 _ (@Tropic.spot_intro q12 q19 3 q9 33 rfl rfl) q5 _
     (@Tropic.spot_intro q12 q19 12 q5 33 rfl rfl) (@Tropic.Op.subRow q12 q5 q9))) _ (@Tropic.Lin.rzNeg q12 q19 _ (@Tropic.Lin.radd q12 q19 q17 _ (@Tropic.spot_intro q12 q19 0 q17 33 rfl rfl) q5 _
     (@Tropic.spot_intro q12 q19 12 q5 33 rfl rfl) q9 _ (@Tropic.spot_intro q12 q19 3 q9 33 rfl rfl) (@Tropic.Op.subRow q12 q9 q5)))
   have q82 := fun (q1 : ¬AlmostEq q2 q5 q9) => have q76 := (fun (q75 : ¬Tropic.Cmp q12 q2 q13 q18) => q1 (@Iff.mpr _ _ (@Iff.refl _) q75) :); have q77 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q76) q16 :);
     have q79 := (fun (q71 : ¬Tropic.Cmp q12 q47 q18 q17) => have q73 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q19 0 q17 33 rfl rfl) q71 :); have q74 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ false q18 _ q72) (Tropic.Pack.spot (Nat.pow 33 0)) q73 :); (Tropic.Lin.finish q12 q19 false q18 true (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.spot_intro q12 q19 2 q18 33 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 3)))))) (Tropic.Pack.spot (Nat.pow 33 0))) q74 0 (@Tropic.checked q12 q19 _ 33 rfl rfl) q77 :) :);
     have q80 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q79) q77 :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 33 rfl rfl) q70 q80 _
     (@Tropic.Mag.plus q12 q19 q2 _ (@Tropic.Mag.weak q12 q19 q2 q2 q13 _ (Tropic.spot_intro q12 q19 1 q13 33 rfl rfl) q18 _ (Tropic.spot_intro q12 q19 2 q18 33 rfl rfl) (Classical.byContradiction q76) q16 (Tropic.Mag.rootMark q12 q2)) _
     (@Tropic.Mag.weak q12 q19 q2 q47 q18 _ (Tropic.spot_intro q12 q19 2 q18 33 rfl rfl) q17 _ (Tropic.spot_intro q12 q19 0 q17 33 rfl rfl) (Classical.byContradiction q79) q77 (@Tropic.Mag.twoMark q12 q2)))
     (@Tropic.checked q12 q19 _ 33 rfl rfl) :); (Tropic.Mag.finish _ _ q81 :)
   exact Classical.byContradiction q82)

variable [z.toPlayhouse.OffBook]

set_option maxHeartbeats 4000000 in
lemma lock_sea (h : z.Laden x f) (hp : z.cfg.Has p) :
    z.lock x f (z.cfg.sea (p := p)) = ⊥ := by
  rw [← z.cfg.crates_master]
  apply z.lock_digit hp h.toCued h.focus le_rfl
  have l : z.master ≤ z.cfg.fare p (z.cfg.countMaster p) := (z.cfg.fare_step ..).1
  apply le_trans _ (mul_le_mul_of_nonneg_left l (by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 : (Hy ℝ) := hnatCast (Playhouse.n z.toPlayhouse)
                                                     have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                     have q7 := fun (q3 : ¬Tropic.Good q5 true false (Tropic.Op.inv q5 q2)) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast (Playhouse.high z.toPlayhouse).n) 0) (¬Tropic.Good q5 true true q2)
                                                       (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q2) (@And.left _ _ (@Settings.on_n _)) (@Iff.mp _ _ (@Tropic.Step.inv_good q5 q2 _ rfl _ _) (@Tropic.Step.sign_cover q5 _ q3))
                                                     have q8 := Tropic.Step.inv_good q5 q2 (Tropic.Op.inv q5 q2) rfl true false
                                                     have q9 := fun (q1 : ¬0 ≤ q2) => q1 (Iff.mp q8 (Classical.byContradiction q7))
                                                     exact Classical.byContradiction q9)))
  rw [rangeLog,mul_sub]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := z.toPlayhouse
   let q3 : (Hy ℝ) := hnatCast (Playhouse.n q2)
   let q4 := q3 * Playhouse.master q2
   let q5 := Playhouse.fold q2
   let q6 := q3 * q5
   have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q8 := q4 - q6 + 2
   have q9 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := Tropic.Step.one q11
   have q13 := @Iff.mp _ (¬Tropic.Cmp q11 (Q 300000000) (Q 400000000) q12) (@Iff.refl _) (Q_gap q9)
   have q14 := Tropic.Step.cmp_link q11 (Scale.v (Playhouse.high q2).h) (Q 400000000) q12 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q13)
   let q15 := Ej 75
   let q16 := Q 510000000
   let q17 := Tropic.Op.sub q11 (Ej 0) q15
   let q18 := Playhouse.fader q2
   let q19 := q18⁻¹
   let q20 := q19 ^ 10
   let q21 := Q 1000000000
   let q22 : (Tropic.Basis q11) := { base := 93, env := Tropic.fork q11 14 (Tropic.fork q11 6 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q12) (Tropic.fork q11 1 (fun h => q15) fun h => Tropic.Step.cost q11 (Ej 55))) (Tropic.fork q11 4
                                       (Tropic.fork q11 3 (fun h => Ej 55) fun h => q16) (Tropic.fork q11 5 (fun h => q17) fun h => Ej 0))) (Tropic.fork q11 10 (Tropic.fork q11 8 (Tropic.fork q11 7 (fun h => Tropic.Op.sub q11 (Ej 0) q16)
                                       fun h => Tropic.Op.sub q11 q18 q15) (Tropic.fork q11 9 (fun h => q18) fun h => Tropic.Op.sub q11 q5 q20)) (Tropic.fork q11 12 (Tropic.fork q11 11 (fun h => q20) fun h => q5) (Tropic.fork q11 13
                                       (fun h => q4 - q6) fun h => q6)))) (Tropic.fork q11 22 (Tropic.fork q11 18 (Tropic.fork q11 16 (Tropic.fork q11 15 (fun h => q4) fun h => 2) (Tropic.fork q11 17 (fun h => q8) fun h =>
     Tropic.Op.sub q11 q8 q4)) (Tropic.fork q11 20 (Tropic.fork q11 19 (fun h => Tropic.Op.sub q11 q3 q21) fun h => q21) (Tropic.fork q11 21 (fun h => q3) fun h => q19))) (Tropic.fork q11 26 (Tropic.fork q11 24 (Tropic.fork q11 23 (fun h =>
     Tropic.Step.cost q11 q15) fun h => Q 510000001) (Tropic.fork q11 25 (fun h => Tropic.Step.cost q11 (Q 510000001)) fun h => Q 700000000)) (Tropic.fork q11 28 (Tropic.fork q11 27 (fun h => Tropic.Step.cost q11 (Q 700000000)) fun h =>
     Tropic.Step.cost q11 (Ej 50)) (Tropic.fork q11 29 (fun h => Ej 50) fun h => Tropic.Op.sub q11 (Ej 0) (Ej 50))))) }
   have q23 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q22 0 q12 93 rfl rfl)
   have q24 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q22 2 _ 93 rfl rfl) (Tropic.Mag.rootMark q11 (Ej 55))
   have q25 := Tropic.Mag.ofUnit q11 q22 (Ej 55) (Tropic.Pack.spot (Nat.pow 93 0)) q23
   have q26 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 50) 55 rfl)
   have q27 := @Iff.mp _ (¬Tropic.Cmp q11 (Ej 50) (Ej 55) q12) (@Iff.refl _) q26
   let q28 := Tropic.Step.two q11
   have q29 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q11 q22 3 (Ej 55) 93 rfl rfl) _ _ (@Tropic.spot_intro q11 q22 2 _ 93 rfl rfl) (Tropic.Step.cost_lb q11 (Ej 55)) (Tropic.Step.cmp_z _ _ _ _ q27) (Tropic.Mag.twoMark q11 (Ej 55))
   have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q22 _ (@Tropic.Lin.radd q11 q22 q17 _ (@Tropic.spot_intro q11 q22 5 q17 93 rfl rfl) q15 _ (Tropic.spot_intro q11 q22 1 q15 93 rfl rfl) _ _
     (@Tropic.spot_intro q11 q22 6 _ 93 rfl rfl) (@Tropic.Op.subRow q11 _ q15))) _ (@Tropic.Lin.radd q11 q22 _ _ (@Tropic.spot_intro q11 q22 7 _ 93 rfl rfl) q16 _ (Tropic.spot_intro q11 q22 4 q16 93 rfl rfl) _ _
     (@Tropic.spot_intro q11 q22 6 _ 93 rfl rfl) (@Tropic.Op.subRow q11 _ q16))
   have q33 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 55) 75 rfl)
   have q34 := @Iff.mp _ (¬Tropic.Cmp q11 (Ej 55) q15 q12) (@Iff.refl _) q33
   have q36 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v (Playhouse.high q2).sharp) q3 (hnatCast (Playhouse.high q2).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
   have q38 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzNeg q11 q22 _ (@Tropic.Lin.radd q11 q22 _ _ (@Tropic.spot_intro q11 q22 10 _ 93 rfl rfl) q20 _ (Tropic.spot_intro q11 q22 11 q20 93 rfl rfl) q5 _
     (Tropic.spot_intro q11 q22 12 q5 93 rfl rfl) (@Tropic.Op.subRow q11 q5 q20)))
   have q40 := And.left (@And.right _ _ (@And.right _ _ (@Playhouse.weather q2 qi1)))
   have q41 := @Iff.mp _ (Tropic.Good q11 false false (Tropic.Op.sub q11 q5 q20)) (Tropic.Op.eqSub q11 q5 q20) q40
   have q42 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q11 q22 10 _ 93 rfl rfl) (Tropic.Step.of_zero _ _ false q41)
   have q46 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q22 5 q17 93 rfl rfl) _ _ (Tropic.spot_intro q11 q22 1 q15 93 rfl rfl) _ _ (Tropic.spot_intro q11 q22 6 (Ej 0) 93 rfl rfl) (Tropic.Op.subRow q11 (Ej 0) q15)
   have q47 := Tropic.Lin.rzPlus _ _ _ q46 _ (@Tropic.Lin.rzNeg q11 q22 _ (@Tropic.Lin.radd q11 q22 _ _ (@Tropic.spot_intro q11 q22 7 _ 93 rfl rfl) q16 _ (Tropic.spot_intro q11 q22 4 q16 93 rfl rfl) _ _ (Tropic.spot_intro q11 q22 6
     (Ej 0) 93 rfl rfl) (@Tropic.Op.subRow q11 _ q16)))
   have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q22 _ (@Tropic.Lin.radd q11 q22 _ _ (@Tropic.spot_intro q11 q22 8 _ 93 rfl rfl) q15 _ (Tropic.spot_intro q11 q22 1 q15 93 rfl rfl) q18 _
     (@Tropic.spot_intro q11 q22 9 q18 93 rfl rfl) (@Tropic.Op.subRow q11 q18 q15))) _ q47
   have q51 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q18 q15) (@And.left _ _ (@Playhouse.weather q2 qi1)))
   have q52 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q11 q22 8 _ 93 rfl rfl) q51
   let q54 := Tropic.Step.zero q11
   have q56 := fun (q53 : ¬Tropic.Good q11 true false q16) => @Iff.mp (0 < q16) (¬Tropic.Good q11 true true q16) (Tropic.Op.ltNot q11 q54 q16) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q53)
   have q57 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q11 q22 4 q16 93 rfl rfl) (Classical.byContradiction q56)
   have q58 := @Iff.mp _ (Tropic.Good q11 false false (Tropic.Op.sub q11 (Ej 0) q16)) (Tropic.Op.eqSub q11 (Ej 0) q16) (And.left (And.right (Ej_trigger 50)))
   have q59 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q11 q22 7 _ 93 rfl rfl) (Tropic.Step.of_zero _ _ false q58)
   have q60 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 93 4)) q57 (Tropic.Pack.spot (Nat.pow 93 7)) q59
   have q61 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 93 8)) q52 _ q60
   let q78 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Q 700000000) q15) (Q 510000001)
   have q87 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q11 q78 _ _ (@Tropic.Mag.rootMark q11 q78))
   have q88 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q22 23 _ 93 rfl rfl) q87
   have q94 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q22 _ (@Tropic.Lin.radd q11 q22 _ _ (@Tropic.spot_intro q11 q22 13 _ 93 rfl rfl) q6 _ (Tropic.spot_intro q11 q22 14 q6 93 rfl rfl) q4 _
     (@Tropic.spot_intro q11 q22 15 q4 93 rfl rfl) (@Tropic.Op.subRow q11 q4 q6))) _ (@Tropic.Lin.rzNeg q11 q22 _ (@Tropic.Lin.rscale q11 q22 _ _ (@Tropic.spot_intro q11 q22 16 _ 93 rfl rfl) q12 _
     (Tropic.spot_intro q11 q22 0 q12 93 rfl rfl) 1 2 (@Tropic.Op.castRow q11 2)))
   have q95 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q22 _ _ (@Tropic.spot_intro q11 q22 13 _ 93 rfl rfl) _ _ (@Tropic.spot_intro q11 q22 16 _ 93 rfl rfl) q8 _ (@Tropic.spot_intro q11 q22 17 q8 93 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg q11 q22 _ (@Tropic.Lin.radd q11 q22 _ _ (@Tropic.spot_intro q11 q22 18 _ 93 rfl rfl) q4 _ (@Tropic.spot_intro q11 q22 15 q4 93 rfl rfl) q8 _ (@Tropic.spot_intro q11 q22 17 q8 93 rfl rfl)
     (@Tropic.Op.subRow q11 q8 q4)))
   have q96 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q94 _ q95)
   have q107 := fun (q105 : ¬Tropic.Good q11 true false q3) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast (Playhouse.high q2).n) 0) (¬Tropic.Good q11 true true q3) (Tropic.Op.ltNot q11 q54 q3) (@And.left _ _ (@Settings.on_n _))
     (Tropic.Step.sign_cover _ _ q105)
   have q118 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q11 q22 _ (@Tropic.Lin.radd q11 q22 _ _ (@Tropic.spot_intro q11 q22 19 _ 93 rfl rfl) q21 _ (Tropic.spot_intro q11 q22 20 q21 93 rfl rfl) q3 _
     (Tropic.spot_intro q11 q22 21 q3 93 rfl rfl) (@Tropic.Op.subRow q11 q3 q21)))
   have q120 := @Iff.mp _ (Tropic.Good q11 false false (Tropic.Op.sub q11 q3 q21)) (Tropic.Op.eqSub q11 q3 q21) (@And.left _ _ (@And.right _ _ (@Playhouse.facts q2)))
   have q121 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro q11 q22 19 _ 93 rfl rfl) (Tropic.Step.of_zero _ _ false q120)
   have q124 := fun (q117 : ¬Tropic.Cmp q11 q28 q21 q3) => have q119 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q22 21 q3 93 rfl rfl) q117 :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 93 21))) q119 (Tropic.Pack.spot (Nat.pow 93 19)) q121 :); (Tropic.Lin.finish q11 q22 true q21 true (Tropic.Pack.spot (Nat.pow 93 20)) (Tropic.spot_intro q11 q22 20 q21 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 19)) (Tropic.Pack.spot (Nat.pow 93 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 21)))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 21))) (Tropic.Pack.spot (Nat.pow 93 19)))) (Tropic.Lin.plus _ _ _ _ _ q118 _ q122) 0
                                                                           (@Tropic.checked q11 q22 _ 93 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q11 q54 q21) (@And.left _ _ (@Q_large _))) :)
   have q125 := @Nat.le_of_ble_eq_true (Nat.succ 700000000) 1000000000 rfl
   have q126 := @Iff.mp _ (¬Tropic.Cmp q11 (Q 700000000) q21 q12) (@Iff.refl _) (Q_gap q125)
   have q127 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q22 20 q21 93 rfl rfl) _ _ (Tropic.spot_intro q11 q22 21 q3 93 rfl rfl) (Classical.byContradiction q124) (Tropic.Step.cmp_z _ _ _ _ q126) (Tropic.Mag.twoMark q11 q78)
   have q130 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q11 q18 q15) (@And.left _ _ (@Playhouse.weather q2 qi1)))
   have q131 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q11 q22 8 _ 93 rfl rfl) q130
   have q140 := Tropic.checked q11 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 21)) (Tropic.Pack.spot (Nat.pow 93 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 14))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 9))
     (Tropic.Pack.spot (Nat.pow 93 22))) 10)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 22)) 10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 11))))) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 23))) 10))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1)))) 10)
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 14))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 20)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 1)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 93 9)))) 10)))))) 93 rfl rfl
   have q142 := Tropic.spot_intro q11 q22 24 (Q 510000001) 93 rfl rfl
   have q143 := @Iff.mp _ (¬Tropic.Cmp q11 q15 (Q 510000001) q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
   have q144 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q22 25 _ 93 rfl rfl) (@Tropic.Mag.rightMark q11 q78 _ _ (@Tropic.Mag.rootMark q11 q78))
   have q145 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
   have q146 := @Iff.mp _ (¬Tropic.Cmp q11 q16 (Q 510000001) q12) (@Iff.refl _) (Q_gap q145)
   have q147 := Tropic.Mag.weak _ _ _ q28 _ _ q142 _ _ (@Tropic.spot_intro q11 q22 25 _ 93 rfl rfl) (Tropic.Step.cost_lb q11 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q146) (Tropic.Mag.twoMark q11 q78)
   have q148 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q78 _ q23) _ (Tropic.Mag.plus _ _ _ _ q144 _ q147)
   have q149 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q22 0 q12 93 rfl rfl) _ _ q142 q143 q14 _ q148 (@Tropic.checked q11 q22 _ 93 rfl rfl)
   have q150 := Tropic.spot_intro q11 q22 26 (Q 700000000) 93 rfl rfl
   have q151 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q11 q78 _ _ (@Tropic.Mag.rootMark q11 q78))
   have q152 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q22 27 _ 93 rfl rfl) q151
   have q153 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
   have q154 := @Iff.mp _ (¬Tropic.Cmp q11 (Q 510000001) (Q 700000000) q12) (@Iff.refl _) (Q_gap q153)
   have q155 := Tropic.Mag.weak _ _ _ q28 _ _ q150 _ _ (@Tropic.spot_intro q11 q22 27 _ 93 rfl rfl) (Tropic.Step.cost_lb q11 (Q 700000000)) (Tropic.Step.cmp_z _ _ _ _ q154) (Tropic.Mag.twoMark q11 q78)
   have q156 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q78 _ q23) _ (Tropic.Mag.plus _ _ _ _ q152 _ q155)
   have q157 := Tropic.checked q11 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 26)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 27))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 26))))))) 93 rfl rfl
   have q158 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q22 0 q12 93 rfl rfl) _ _ q150 q154 q14 _ q156 q157
   have q166 := Tropic.spot_intro q11 q22 7 (Tropic.Op.sub q11 (Ej 0) q16) 93 rfl rfl
   have q167 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ q166 (Tropic.Step.of_zero _ _ true q58)
   have q170 := @Iff.mp _ (Tropic.Good q11 true true q17) (Tropic.Op.leSub q11 (Ej 0) q15) (@And.left _ _ (@Ej_trigger _))
   have q171 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q11 q22 5 q17 93 rfl rfl) q170
   have q172 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 5))) q171 (Tropic.Pack.spot (Nat.pow 93 7)) (@Tropic.Lin.ofGood q11 q22 _ q16 _ _ _ q166 (Tropic.Step.of_zero _ _ false q58))
   have q176 := fun (q169 : ¬Tropic.Promo q11 true q16 q15) => have q173 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q22 1 q15 93 rfl rfl) q169 :); have q174 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q11 q22 _ q16 _ q47) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1))) q173 :);
     (Tropic.Lin.finish q11 q22 true q16 true (Tropic.Pack.spot (Nat.pow 93 4)) (Tropic.spot_intro q11 q22 4 q16 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 93 5)) (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 7)) (Tropic.Pack.spot (Nat.pow 93 4)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 5))) (Tropic.Pack.spot (Nat.pow 93 7))))
        (Tropic.Lin.plus _ _ _ _ _ q174 _ q172) 0 (@Tropic.checked q11 q22 _ 93 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q11 q54 q16) (@And.left _ _ (@Q_large _))) :)
   have q177 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q176)
   have q182 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q22 28 _ 93 rfl rfl) (Tropic.Mag.rootMark q11 (Ej 50))
   have q183 := Tropic.Mag.ofUnit _ _ (Ej 50) _ q23
   have q184 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
   have q185 := @Iff.mp _ (¬Tropic.Cmp q11 (Ej 0) (Ej 50) q12) (@Iff.refl _) q184
   have q186 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q11 q22 29 (Ej 50) 93 rfl rfl) _ _ (@Tropic.spot_intro q11 q22 28 _ 93 rfl rfl) (Tropic.Step.cost_lb q11 (Ej 50)) (Tropic.Step.cmp_z _ _ _ _ q185) (Tropic.Mag.twoMark q11
     (Ej 50))
   have q188 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q22 _ (@Tropic.Lin.radd q11 q22 _ _ q166 q16 _ (Tropic.spot_intro q11 q22 4 q16 93 rfl rfl) _ _ (Tropic.spot_intro q11 q22 6 (Ej 0) 93 rfl rfl) (@Tropic.Op.subRow q11 _ q16))) _
     (@Tropic.Lin.radd q11 q22 _ _ (@Tropic.spot_intro q11 q22 30 _ 93 rfl rfl) _ _ (Tropic.spot_intro q11 q22 29 (Ej 50) 93 rfl rfl) _ _ (Tropic.spot_intro q11 q22 6 (Ej 0) 93 rfl rfl) (@Tropic.Op.subRow q11 _ _))
   have q189 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q188) (Tropic.Pack.spot (Nat.pow 93 7)) (@Tropic.Lin.ofGood q11 q22 _ q16 _ _ _ q166 (Tropic.Step.of_zero _ _ false q58))
   have q191 := Tropic.spot_intro q11 q22 30 (Tropic.Op.sub q11 (Ej 0) (Ej 50)) 93 rfl rfl
   have q192 := @Iff.mp _ (Tropic.Good q11 true true (Tropic.Op.sub q11 (Ej 0) (Ej 50))) (Tropic.Op.leSub q11 (Ej 0) (Ej 50)) (@And.left _ _ (Ej_trigger 50))
   have q195 := fun (q187 : ¬Tropic.Promo q11 true q16 (Ej 50)) => have q190 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q22 29 (Ej 50) 93 rfl rfl) q187 :); have q193 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 93 29))) q190 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 30))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q191 q192) :);
     (Tropic.Lin.finish q11 q22 true q16 true (Tropic.Pack.spot (Nat.pow 93 4)) (Tropic.spot_intro q11 q22 4 q16 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 93 7)) (Tropic.Pack.spot (Nat.pow 93 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 30)) (Tropic.Pack.spot (Nat.pow 93 29)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6))))) (Tropic.Pack.spot (Nat.pow 93 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 30)))))
        (Tropic.Lin.plus _ _ _ _ _ q189 _ q193) 0 (@Tropic.checked q11 q22 _ 93 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q11 q54 q16) (@And.left _ _ (@Q_large _))) :)
   have q196 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q195)
   have q197 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
   have q198 := @Iff.mp _ (¬Tropic.Cmp q11 (Q 400000000) q16 q12) (@Iff.refl _) (Q_gap q197)
   have q199 := Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q11 q22 4 q16 93 rfl rfl) _ _ (Tropic.spot_intro q11 q22 29 (Ej 50) 93 rfl rfl) q196 (Tropic.Step.cmp_z _ _ _ _ q198) (Tropic.Mag.twoMark q11 (Ej 50))
   have q204 := fun (q181 : Tropic.Cmp q11 q28 (Ej 55) q16) => have q200 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q22 3 (Ej 55) 93 rfl rfl) _ _ (Tropic.spot_intro q11 q22 4 q16 93 rfl rfl) q181 (Tropic.Step.cmp_z _ _ _ _ q27)
     (Tropic.Mag.twoMark q11 (Ej 50)) :); have q201 := (Tropic.Mag.plus _ _ _ _ q186 _ (Tropic.Mag.plus _ _ _ _ q199 _ q200) :); have q202 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q183 _ q182) _ q201 :);
     have q203 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q22 0 q12 93 rfl rfl) _ _ (Tropic.spot_intro q11 q22 3 (Ej 55) 93 rfl rfl) q27 q14 _ q202 (@Tropic.checked q11 q22 _ 93 rfl rfl) :); (Tropic.Mag.finish _ _ q203 :)
   have q205 := Tropic.Mag.strong _ _ (Ej 55) _ _ _ (Tropic.spot_intro q11 q22 4 q16 93 rfl rfl) _ _ (Tropic.spot_intro q11 q22 3 (Ej 55) 93 rfl rfl) q204 (Tropic.Step.cmp_z _ _ _ _ q198)
   have q208 := Tropic.checked q11 q22 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 93 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 4)))))))) 93 rfl rfl
   have q210 := fun (q1 : ¬q8 ≤ q3 * Playhouse.master q2) => have q101 := (fun (q99 : ¬Tropic.Good q11 true false (Tropic.Op.sub q11 q8 q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q11 q8 q4) (@Tropic.Step.sign_cover q11 _ q99)) :);
     have q102 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro q11 q22 18 _ 93 rfl rfl) (Classical.byContradiction q101) :); have q160 := (fun (q35 : ¬Tropic.Good q11 false false q17) => have q64 := (fun
     (q62 : Tropic.Good q11 true false q17) => have q63 := (Tropic.Step.sign_zero _ _ q62 (@Iff.mp _ _ (@Tropic.Op.leSub q11 _ q15) (@And.left _ _ (@Ej_trigger _))) :); (q35 q63 :) :); have q66 := (fun
     (q45 : ¬Tropic.Promo q11 true q17 q18) => have q49 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q22 9 q18 93 rfl rfl) q45 :); have q50 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q48)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 9))) q49 :); (Tropic.Lin.finish q11 q22 true q17 false (Tropic.Pack.spot (Nat.pow 93 5)) (Tropic.spot_intro q11 q22 5 q17 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 8)) (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 93 5)) (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 7)) (Tropic.Pack.spot
     (Nat.pow 93 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 8)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 4))
     (Tropic.Pack.spot (Nat.pow 93 7))))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q61) 0 (@Tropic.checked q11 q22 _ 93 rfl rfl) q64 :) :); have q67 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q66) :); have q69 := (fun
     (q44 : Tropic.Good q11 true true q20) => have q68 := (Iff.mp (Tropic.Step.inv_good q11 q18 q19 rfl false false) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q11 q19 q20 9 rfl) (@Tropic.Step.sign_zero q11 q20
     (@Tropic.Step.pow_even q11 q19 q20 5 rfl) q44)) :); (Tropic.Step.cmp_link _ q28 _ _ q67 q35 q68 :) :); have q71 := (fun (q37 : ¬Tropic.Promo q11 true q20 q5) => have q39 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q11 q22 12 q5 93 rfl rfl) q37 :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 12))) q39 (Tropic.Pack.spot (Nat.pow 93 10)) q42 :); (Tropic.Lin.finish q11 q22 true q20 true
     (Tropic.Pack.spot (Nat.pow 93 11)) (Tropic.spot_intro q11 q22 11 q20 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 10)) (Tropic.Pack.spot (Nat.pow 93 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 12))) (Tropic.Pack.spot (Nat.pow 93 10)))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q43) 0
     (@Tropic.checked q11 q22 _ 93 rfl rfl) q69 :) :); have q72 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q71) :); have q75 := (fun (q73 : Tropic.Good q11 false false q20) => Tropic.Step.cmp_link _ q28 _ _ q67 q35
     (@Iff.mp _ _ (Tropic.Step.inv_good q11 q18 q19 rfl false false) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q11 q19 q20 9 rfl) q73)) :); have q76 := (Tropic.Step.prod_nz q11 q3 q5 q6 rfl (Tropic.Step.cmp_z _ _ _ _ q36)
     (Tropic.Step.cmp_link _ q28 _ _ q72 q75) :); have q77 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q11 q22 21 q3 93 rfl rfl) _ _ (Tropic.spot_intro q11 q22 12 q5 93 rfl rfl) _ _
     (Tropic.spot_intro q11 q22 14 q6 93 rfl rfl) rfl q76 :); have q79 := (Tropic.Mag.ofUnit _ _ q78 _ (Tropic.Mag.negUnit _ _ _ q77) :); have q80 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q22 9 q18 93 rfl rfl) _ _
     (Tropic.spot_intro q11 q22 22 q19 93 rfl rfl) rfl (Tropic.Step.cmp_link _ q28 _ _ q67 q35) :); have q81 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q78 _ q80) 10 :); have q84 := (fun (q82 : Tropic.Good q11 false false q19) =>
     Tropic.Step.cmp_link _ q28 _ _ q67 q35 (@Iff.mp _ _ (Tropic.Step.inv_good q11 q18 q19 rfl false false) q82) :); have q85 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q11 q22 22 q19 93 rfl rfl) _ _
     (Tropic.spot_intro q11 q22 11 q20 93 rfl rfl) _ rfl q84 :); have q86 := (Tropic.Mag.ofUnit _ _ q78 _ (Tropic.Mag.negUnit _ _ _ q85) :); have q89 := (Tropic.Mag.plus _ _ _ _ q86 _ (Tropic.Mag.times _ _ _ _ q88 10) :);
     have q90 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q79 _ q81) _ q89 :); have q91 := (Tropic.Mag.weak _ _ _ q28 _ _ (Tropic.spot_intro q11 q22 11 q20 93 rfl rfl) _ _ (Tropic.spot_intro q11 q22 12 q5 93 rfl rfl) q72 q75
     (Tropic.Mag.twoMark q11 q78) :); have q92 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q11 q22 q78 _ (@Tropic.Mag.weak q11 q22 q78 q28 q15 _ (Tropic.spot_intro q11 q22 1 q15 93 rfl rfl) _ _
     (@Tropic.spot_intro q11 q22 23 _ 93 rfl rfl) (@Tropic.Step.cost_lb q11 q15) (Tropic.Step.cmp_z _ _ _ _ q34) (@Tropic.Mag.twoMark q11 q78)) 10) _ q91 :); have q110 := (fun (q108 : ¬Tropic.Good q11 true false q5) =>
     Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q71) (Tropic.Step.sign_cover _ _ q108) :); have q111 := (Tropic.Step.prod_sign q11 q3 q5 q6 rfl false false (Classical.byContradiction q107) (Classical.byContradiction q110) :);
     have q113 := (fun (q104 : Tropic.Good q11 true true q6) => Tropic.Step.prod_nz q11 q3 q5 q6 rfl (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Step.cmp_link _ q28 _ _ q72 q75) (Tropic.Step.sign_zero _ _ q111 q104) :); have q115 := (fun
     (q93 : ¬Tropic.Cmp q11 q28 q6 q12) => have q97 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q22 0 q12 93 rfl rfl) q93 :); have q98 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 93 0))) q97 2 :); have q103 := (Tropic.Lin.plus _ _ _ _ _ q98 (Tropic.Pack.spot (Nat.pow 93 18)) q102 :); (Tropic.Lin.finish q11 q22 true q6 true (Tropic.Pack.spot (Nat.pow 93 14)) (Tropic.spot_intro q11 q22 14 q6 93 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 13)) (Tropic.Pack.spot (Nat.pow 93 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 15)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 0)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 93 13)) (Tropic.Pack.spot (Nat.pow 93 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 18)) (Tropic.Pack.spot
     (Nat.pow 93 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 17))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 0))) 2) (Tropic.Pack.spot (Nat.pow 93 18))))
     (Tropic.Lin.plus _ _ _ _ _ q96 _ q103) 0 (@Tropic.checked q11 q22 _ 93 rfl rfl) q113 :) :); have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q22 14 q6 93 rfl rfl) _ _ (Tropic.spot_intro q11 q22 0 q12 93 rfl rfl)
     (Classical.byContradiction q115) q76 (Tropic.Mag.twoMark q11 q78) :); have q134 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q66) :); have q136 := (fun (q128 : ¬Tropic.Cmp q11 q28 q18 q15) =>
     have q129 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q22 1 q15 93 rfl rfl) q128 :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1))) q129 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 93 8))) q131 :); have q133 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q22 _ q18 _ (@Tropic.Lin.radd q11 q22 _ _ (@Tropic.spot_intro q11 q22 8 _ 93 rfl rfl) q15 _
     (Tropic.spot_intro q11 q22 1 q15 93 rfl rfl) q18 _ (Tropic.spot_intro q11 q22 9 q18 93 rfl rfl) (@Tropic.Op.subRow q11 q18 q15))) _ q132 :); (Tropic.Lin.finish q11 q22 true q18 true (Tropic.Pack.spot (Nat.pow 93 9))
     (Tropic.spot_intro q11 q22 9 q18 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 8)) (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 9))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 8))))) q133 0 (@Tropic.checked q11 q22 _ 93 rfl rfl) q134 :) :); have q137 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q11 q22 9 q18 93 rfl rfl) _ _ (Tropic.spot_intro q11 q22 1 q15 93 rfl rfl) (Classical.byContradiction q136) (Tropic.Step.cmp_link _ q28 _ _ q67 q35) (Tropic.Mag.twoMark q11 q78) :);
     have q138 := (Tropic.Mag.plus _ _ _ _ q127 _ (Tropic.Mag.times _ _ _ _ q137 10) :); have q139 := (Tropic.Mag.plus _ _ _ _ q92 _ (Tropic.Mag.plus _ _ _ _ q116 _ q138) :); have q141 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q22 0 q12 93 rfl rfl) _ _ (Tropic.spot_intro q11 q22 20 q21 93 rfl rfl) q126 q14 _ (Tropic.Mag.plus _ _ _ _ q90 _ q139) q140 :); have q159 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q141 q149) q158 :); (Tropic.Mag.finish _ _ q159 :) :); have q162 := (fun (q32 : Tropic.Cmp q11 q28 q15 q17) => Tropic.Step.cmp_link _ _ _ _ q32 (Tropic.Step.cmp_z _ _ _ _ q34)
     (Classical.byContradiction q160) :); have q163 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q11 q22 5 q17 93 rfl rfl) q162 :); have q164 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q31)
     (Tropic.Pack.spot (Nat.pow 93 5)) q163 :); have q179 := (fun (q30 : ¬Tropic.Cmp q11 q28 q15 q16) => have q165 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q22 4 q16 93 rfl rfl) q30 :);
     have q168 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 4))) q165 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 7))) q167 :); (Tropic.Lin.finish q11 q22 true q15 true (Tropic.Pack.spot (Nat.pow 93 1))
     (Tropic.spot_intro q11 q22 1 q15 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 5)) (Tropic.Pack.spot (Nat.pow 93 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 7)) (Tropic.Pack.spot (Nat.pow 93 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6))))) (Tropic.Pack.spot
     (Nat.pow 93 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 7))))) (Tropic.Lin.plus _ _ _ _ _ q164 _ q168) 0 (@Tropic.checked q11 q22 _ 93 rfl rfl) q177 :) :);
     have q180 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q22 1 q15 93 rfl rfl) _ _ (Tropic.spot_intro q11 q22 4 q16 93 rfl rfl) (Classical.byContradiction q179) (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q11
     (Ej 55)) :); have q206 := (Tropic.Mag.plus _ _ _ _ q29 _ (Tropic.Mag.plus _ _ _ _ q180 _ q205) :); have q207 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q25 _ q24) _ q206 :); have q209 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q22 0 q12 93 rfl rfl) _ _ (Tropic.spot_intro q11 q22 1 q15 93 rfl rfl) q34 q14 _ q207 q208 :); (Tropic.Mag.finish _ _ q209 :)
   exact Classical.byContradiction q210)

omit [PrismAPI] [HFinite I] in
set_option maxHeartbeats 4000000 in
private lemma lower_err (h : z.Laden x f) :
    2*z.bar * ((z.rangeLog z.master + 8)*(z.strings * z.cfg.multiple I / z.n)
        - z.heard x (Knobs.id (K := z.feed.knobs) R))
    =ₐ[z.G.v] 0 := by
  have b : z.G.Mod (2*z.bar) := by (set_option backward.isDefEq.respectTransparency false in
                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                    let q3 := 2 * Playhouse.bar z.toPlayhouse
                                    have q4 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
                                    have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                    let q7 := Tropic.Step.one q6
                                    have q8 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 300000000) (Q 400000000) q7) (@Iff.refl _) (Q_gap q4)
                                    have q9 := Tropic.Step.cmp_link q6 (Scale.v (Playhouse.high z.toPlayhouse).h) (Q 400000000) q7 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q8)
                                    let q10 := Ej 0
                                    have q11 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 400000000) q10) (Scale.v (G z))) (Scale.v StageSize.R))
                                    have q12 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q11)
                                    let q13 := Tropic.Step.cost q6 (Scale.v (EjS 17))
                                    let q14 := Q 510000000
                                    let q15 := (Playhouse.high z.toPlayhouse).bar
                                    let q16 : (Tropic.Basis q6) := { base := 11, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q13) fun h => q7) (Tropic.fork q6 2 (fun h => Scale.v (EjS 17))
                                                                       fun h => q14)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => Tropic.Step.cost q6 q10) fun h => q10) (Tropic.fork q6 6 (fun h => Ej 17) fun h => q3))) (Tropic.fork q6 11
                                      (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => Tropic.Step.cost q6 (Scale.v StageSize.R)) fun h => Scale.v StageSize.R) (Tropic.fork q6 10 (fun h => q15) fun h => Scale.v
                                      (Playhouse.high z.toPlayhouse).h)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => 2) fun h => Tropic.Op.sub q6 2 (Scale.v (EjS 17))) (Tropic.fork q6 14 (fun h => Tropic.Op.sub q6 q10 q14) fun h =>
                                      Tropic.Op.sub q6 q15 (Scale.v StageSize.R)))) }
                                    have q17 := Tropic.spot_intro q6 q16 4 (Tropic.Step.cost q6 q10) 11 rfl rfl
                                    have q18 := Tropic.Mag.marked _ _ _ _ _ q17 (Tropic.Mag.rightMark _ _ _ _ q12)
                                    have q19 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 1 q7 11 rfl rfl))) _ q18
                                    have q21 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q6 q16 _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 14 _ 11 rfl rfl) q14 _ (Tropic.spot_intro q6 q16 3 q14 11 rfl rfl) q10 _
                                      (Tropic.spot_intro q6 q16 5 q10 11 rfl rfl) (@Tropic.Op.subRow q6 q10 q14)))
                                    have q23 := @Iff.mp _ (Tropic.Good q6 false false (Tropic.Op.sub q6 q10 q14)) (Tropic.Op.eqSub q6 q10 q14) (And.left (And.right (Ej_trigger 0)))
                                    have q24 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q6 q16 14 _ 11 rfl rfl) (Tropic.Step.of_zero _ _ false q23)
                                    have q27 := fun (q20 : ¬Tropic.Promo q6 true q14 q10) => have q22 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q16 5 q10 11 rfl rfl) q20 :); have q25 := (Tropic.Lin.plus _ _ _ _
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) q22 (Tropic.Pack.spot (Nat.pow 11 14)) q24 :);
                                      (Tropic.Lin.finish q6 q16 true q14 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q6 q16 3 q14 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.spot (Nat.pow 11 14)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))
                                         (Tropic.Pack.spot (Nat.pow 11 14)))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q25) 0 (@Tropic.checked q6 q16 _ 11 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q6 _ q14) (@And.left _ _ (@Q_large _))) :)
                                    have q28 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q27)
                                    have q29 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
                                    have q30 := @Iff.mp _ (¬Tropic.Cmp q6 (Q 400000000) q14 q7) (@Iff.refl _) (Q_gap q29)
                                    let q31 := Tropic.Step.two q6
                                    have q32 := Tropic.Step.cmp_link _ q31 _ _ q28 (Tropic.Step.cmp_z _ _ _ _ q30)
                                    have q33 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Q 400000000) q10) (Scale.v (G z))) (Scale.v StageSize.R))
                                    have q34 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q6 q16 5 q10 11 rfl rfl) _ _ q17 (Tropic.Step.cost_lb q6 q10) q32 q33
                                    have q35 := Tropic.Mag.plus _ _ _ _ q34 _ (@Tropic.Mag.weak q6 q16 _ q31 q14 _ (Tropic.spot_intro q6 q16 3 q14 11 rfl rfl) q10 _ (Tropic.spot_intro q6 q16 5 q10 11 rfl rfl) q28
                                      (Tropic.Step.cmp_z _ _ _ _ q30) q33)
                                    have q36 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                      (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot
                                      (Nat.pow 11 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))))) 11 rfl rfl
                                    have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 3 q14 11 rfl rfl) q30 q9 _ (Tropic.Mag.plus _ _ _ _ q19 _ q35) q36
                                    have q38 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
                                    have q39 := @Iff.mp _ (¬Tropic.Cmp q6 q10 (Ej 17) q7) (@Iff.refl _) q38
                                    have q40 := Tropic.spot_intro q6 q16 2 (Scale.v (EjS 17)) 11 rfl rfl
                                    have q42 := Tropic.Lin.ofZero _ _ true q7 _ (@Tropic.Lin.rzPlus q6 q16 _ (@Tropic.Lin.rscale q6 q16 _ _ (@Tropic.spot_intro q6 q16 12 _ 11 rfl rfl) q7 _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) 1 2
                                      (@Tropic.Op.castRow q6 2)) _ (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 13 _ 11 rfl rfl) _ _ q40 _ _ (@Tropic.spot_intro q6 q16 12 _ 11 rfl rfl) (@Tropic.Op.subRow q6 _ _)))
                                    have q43 := Tropic.spot_intro q6 q16 13 (Tropic.Op.sub q6 2 (Scale.v (EjS 17))) 11 rfl rfl
                                    have q44 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 2 (Scale.v (EjS 17)))) (Tropic.Op.leSub q6 2 (Scale.v (EjS 17))) (Scale.two_le (EjS 17))
                                    have q47 := fun (q41 : ¬Tropic.Promo q6 true q7 (Scale.v (EjS 17))) => have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q40 q41)
                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 13))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q43 q44) :);
                                      (Tropic.Lin.finish q6 q16 true q7 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                         (Tropic.Pack.spot (Nat.pow 11 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 13))
                                         (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 11 13))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q45) 1 (@Tropic.checked q6 q16 _ 11 rfl rfl) (Tropic.Step.pos_one q6) :)
                                    have q48 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47)
                                    have q49 := Tropic.Mag.weak _ _ _ _ _ _ q40 _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) (And.left (View.range z.v)) (Tropic.Step.cmp_link _ q31 _ _ q48 q9) (@Tropic.Mag.rightMark q6 _ _ _
                                      (Tropic.Mag.leftMark _ _ _ _ q11))
                                    have q51 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl)
                                    have q52 := Tropic.Mag.ofUnit _ _ q10 _ (Tropic.Mag.negUnit _ _ _ q51)
                                    have q55 := fun (q53 : Tropic.Good q6 false false q13) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q53)
                                    have q60 := fun (q50 : Tropic.Cmp q6 q31 q13 q7) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q13 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) q50 q55
                                      (Tropic.Mag.twoMark q6 q10) :); have q57 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q13 11 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q52 _ q56) (@Tropic.checked q6 q16 _ 11 rfl rfl) :);
                                      have q58 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 6 (Ej 17) 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) (@And.right _ _ (@EjS_cmp _))
                                      (Tropic.Step.cmp_z _ _ _ _ q39) q57 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 6 (Ej 17) 11 rfl rfl) q39 q9 _ q58
                                      (@Tropic.checked q6 q16 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :)
                                    have q61 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q6 q16 0 q13 11 rfl rfl) _ _ q40 (Tropic.Step.cost_ub _ _ q60) q55 q33
                                    have q62 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q16 _ _ (@Tropic.Mag.negUnit q6 q16 _ (@Tropic.Mag.ofOne q6 q16 _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl)))) _
                                      (Tropic.Mag.plus _ _ _ _ q49 _ q61)
                                    have q63 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q6 q16 0 q13 11 rfl rfl) _ q62 (@Tropic.checked q6 q16 _ 11 rfl rfl)
                                    have q64 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 6 (Ej 17) 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q39) q63
                                    have q65 := Tropic.checked q6 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) 11 rfl rfl
                                    have q66 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 6 (Ej 17) 11 rfl rfl) q39 q9 _ q64 q65
                                    have q67 := Tropic.spot_intro q6 q16 9 (Scale.v StageSize.R) 11 rfl rfl
                                    have q68 := Tropic.spot_intro q6 q16 8 (Tropic.Step.cost q6 (Scale.v StageSize.R)) 11 rfl rfl
                                    have q70 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q6 q15 _) (@And.left _ _ (@Playhouse.facts _)))
                                    have q71 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q6 q16 15 _ 11 rfl rfl) q70
                                    have q74 := Settings.gaps ((Playhouse.high z.toPlayhouse).toSettings)
                                    have q75 := @Iff.mp (0 < q15) (¬Tropic.Good q6 true true q15) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q15) (And.left (And.right (And.right q74)))
                                    have q77 := fun (q69 : ¬Tropic.Promo q6 true q15 (Scale.v StageSize.R)) => have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9)))
                                      (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q67 q69) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 15))) q71 :); have q73 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q16 _ q15 _
                                      (@Tropic.Lin.radd q6 q16 _ _ (@Tropic.spot_intro q6 q16 15 _ 11 rfl rfl) _ _ q67 q15 _ (Tropic.spot_intro q6 q16 10 q15 11 rfl rfl) (@Tropic.Op.subRow q6 q15 _))) _ q72 :);
                                      (Tropic.Lin.finish q6 q16 true q15 true (Tropic.Pack.spot (Nat.pow 11 10)) (Tropic.spot_intro q6 q16 10 q15 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 11 15)) (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 9))) (Tropic.Pack.swap
                                         (Tropic.Pack.spot (Nat.pow 11 15))))) q73 0 (@Tropic.checked q6 q16 _ 11 rfl rfl) q75 :)
                                    have q78 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q77)
                                    have q79 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v (Playhouse.high z.toPlayhouse).u) q15 q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
                                    have q80 := Tropic.Step.cmp_link _ q31 _ _ q78 (Tropic.Step.cmp_z _ _ _ _ q79)
                                    have q81 := Tropic.Mag.weak _ _ _ q31 _ _ q67 _ _ q68 (Tropic.Step.cost_lb q6 (Scale.v StageSize.R)) q80 q33
                                    have q83 := Tropic.Op.scaleMul q6 2 q15 q3 1 2 rfl (Tropic.Op.castRow q6 2)
                                    have q84 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q16 7 q3 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 10 q15 11 rfl rfl) _ _ q83
                                    have q85 := Tropic.Lin.ofZero _ _ false q3 _ (Tropic.Lin.rzNeg _ _ _ q84)
                                    have q95 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v StageSize.R) (Scale.v (Playhouse.high z.toPlayhouse).h) q7) (@Iff.refl _) (@And.right _ _ (@Settings.on_h _))
                                    have q96 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q6 q16 11 _ 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) (@And.left _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q95)
                                      (@Tropic.Mag.leftMark q6 _ _ q10 q12)
                                    have q97 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q6 q16 11 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                      (@Settings.on_h _))) q9 _ q96 (@Tropic.checked q6 q16 _ 11 rfl rfl)
                                    have q99 := fun (q1 : ¬Scale.Mod (G z) q3) => have q89 := (fun (q82 : ¬Tropic.Cmp q6 q31 q3 q15) => have q86 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                      (Tropic.spot_intro q6 q16 10 q15 11 rfl rfl) q82 :); have q87 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) q86 2 :); (Tropic.Lin.finish q6 q16 false q3 true
                                      (Tropic.Pack.spot (Nat.pow 11 7)) (Tropic.spot_intro q6 q16 7 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 7)) 1)
                                      (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 10)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 10))) 2)) (Tropic.Lin.plus _ _ _ _ _ q85 _ q87) 0
                                      (@Tropic.checked q6 q16 _ 11 rfl rfl) (Tropic.Step.cmp_z q6 (Scale.v (G z)) q3 q7 q1) :) :); have q90 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q16 7 q3 11 rfl rfl) _ _
                                      (Tropic.spot_intro q6 q16 10 q15 11 rfl rfl) (Classical.byContradiction q89) (Tropic.Step.cmp_z q6 (Scale.v (G z)) q3 q7 q1) q33 :); have q91 := (Tropic.Mag.plus _ _ _ _ q90 _
                                      (@Tropic.Mag.weak q6 q16 _ q31 q15 _ (Tropic.spot_intro q6 q16 10 q15 11 rfl rfl) _ _ q67 q78 (Tropic.Step.cmp_z _ _ _ _ q79) q33) :); have q92 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q16 _ _
                                      (@Tropic.Mag.ofUnit q6 q16 _ _ q51) _ (@Tropic.Mag.marked q6 q16 _ _ _ (@Tropic.spot_intro q6 q16 8 _ 11 rfl rfl) (@Tropic.Mag.rightMark q6 _ _ _ q11))) _ (Tropic.Mag.plus _ _ _ _ q81 _ q91) :);
                                      have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q16 1 q7 11 rfl rfl) _ _ (Tropic.spot_intro q6 q16 7 q3 11 rfl rfl) q1 q9 _ q92 (@Tropic.checked q6 q16 _ 11 rfl rfl) :);
                                      have q94 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q37 q66) q93 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q94 q97) :)
                                    exact Classical.byContradiction q99)
  have g : (z.rangeLog z.master + 8)/z.n =ₐ[z.G.v] z.master := by
    rw [add_div,rangeLog,mul_div_cancel_left₀ _ (by (set_option backward.isDefEq.respectTransparency false in
                                                     have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                     have q3 := @Iff.mp _ (¬Tropic.Cmp { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } (Scale.v (Playhouse.high z.toPlayhouse).sharp) (hnatCast
                                                       (Playhouse.n z.toPlayhouse)) (hnatCast (Playhouse.high z.toPlayhouse).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
                                                     have q4 := Iff.refl (@Not (@Eq (NSA.Obj.El (fixed ℝ)) (hnatCast (Playhouse.n z.toPlayhouse)) 0))
                                                     have q5 := @Iff.mpr _ (¬Tropic.Good { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } false false (hnatCast (Playhouse.n z.toPlayhouse))) q4
                                                       (Tropic.Step.cmp_z _ _ _ _ q3)
                                                     have q6 := fun (q1 : @Not (@Ne (NSA.Obj.El (fixed ℝ)) (hnatCast (Playhouse.n z.toPlayhouse)) 0)) => q1 q5
                                                     exact Classical.byContradiction q6))]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := z.toPlayhouse
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
     let q4 : (Hy ℝ) := hnatCast (Playhouse.n q2)
     let q5 := Playhouse.master q2 - Playhouse.fold q2 + 8 / q4
     have q6 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
     have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
     let q9 := Tropic.Step.one q8
     have q10 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 300000000) (Q 400000000) q9) (@Iff.refl _) (Q_gap q6)
     let q11 := (Playhouse.high q2).toSettings
     have q12 := Tropic.Step.cmp_link q8 (Scale.v q11.h) (Q 400000000) q9 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q10)
     let q13 := Ej 75
     let q14 := Q 510000000
     let q15 := Ej 55
     let q16 := Ej 0
     let q17 := Tropic.Op.sub q8 q16 q13
     let q18 := Playhouse.fader q2
     let q19 := Q 1000000000
     let q20 := Tropic.Op.inv q8 q4
     let q21 := q18⁻¹
     let q22 := q21 ^ 10
     let q23 := q5 - Playhouse.master q2
     let q24 := Tropic.Step.cost q8 (Scale.v (G z))
     let q25 := Tropic.Step.cost q8 (Scale.v (EjS 50))
     let q26 := Scale.v q11.G
     have q27 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q28 : (Tropic.Basis q8) := { base := 107, env := Tropic.fork q8 19 (Tropic.fork q8 9 (Tropic.fork q8 4 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q9) fun h => q13) (Tropic.fork q8 2 (fun h => Tropic.Step.cost q8 (Ej 17))
                                        (Tropic.fork q8 3 (fun h => Ej 17) fun h => q14))) (Tropic.fork q8 6 (Tropic.fork q8 5 (fun h => Ej 50) fun h => Tropic.Step.cost q8 (Ej 50)) (Tropic.fork q8 7 (fun h => q15) (Tropic.fork q8 8
                                        (fun h => Tropic.Step.cost q8 q15) fun h => q17)))) (Tropic.fork q8 14 (Tropic.fork q8 11 (Tropic.fork q8 10 (fun h => q16) fun h => Tropic.Op.sub q8 q16 q14) (Tropic.fork q8 12 (fun h =>
                                        Tropic.Op.sub q8 q18 q13) (Tropic.fork q8 13 (fun h => q18) fun h => q19))) (Tropic.fork q8 16 (Tropic.fork q8 15 (fun h => q4) fun h => q20) (Tropic.fork q8 17 (fun h => q21) (Tropic.fork q8 18
                                        (fun h => q22) fun h => Tropic.Step.cost q8 q13))))) (Tropic.fork q8 29 (Tropic.fork q8 24 (Tropic.fork q8 21 (Tropic.fork q8 20 (fun h => Q 510000001) fun h => Tropic.Step.cost q8 (Q 510000001))
       (Tropic.fork q8 22 (fun h => Q 700000000) (Tropic.fork q8 23 (fun h => Tropic.Step.cost q8 (Q 700000000)) fun h => Tropic.Op.sub q8 q4 q19))) (Tropic.fork q8 26 (Tropic.fork q8 25 (fun h => Playhouse.master q2 - Playhouse.fold q2)
       fun h => Playhouse.fold q2) (Tropic.fork q8 27 (fun h => Playhouse.bar q2 ^ 2) (Tropic.fork q8 28 (fun h => 8 / q4) fun h => q5)))) (Tropic.fork q8 34 (Tropic.fork q8 31 (Tropic.fork q8 30 (fun h => q23) fun h => Tropic.Op.sub q8
       (Playhouse.fold q2) q22) (Tropic.fork q8 32 (fun h => q24) (Tropic.fork q8 33 (fun h => q25) fun h => Scale.v (EjS 50)))) (Tropic.fork q8 37 (Tropic.fork q8 35 (fun h => Scale.v (G z)) (Tropic.fork q8 36 (fun h => q26) fun h =>
       Tropic.Op.sub q8 q26 (Scale.v (EjS 50)))) (Tropic.fork q8 38 (fun h => 2) (Tropic.fork q8 39 (fun h => Tropic.Op.sub q8 2 (Scale.v (G z))) fun h => Tropic.Step.cost q8 q16))))) }
     have q29 := Tropic.spot_intro q8 q28 2 (Tropic.Step.cost q8 (Ej 17)) 107 rfl rfl
     have q30 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q15 (Ej 17)) (Ej 50))
     have q31 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q30)
     have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 _ _ _ (@Tropic.Mag.ofOne q8 _ _ (@Tropic.spot_intro q8 _ 0 q9 107 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q29 q31)
     have q33 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 17 rfl)
     have q34 := @Iff.mp _ (¬Tropic.Cmp q8 q16 (Ej 17) q9) (@Iff.refl _) q33
     let q35 := Tropic.Step.two q8
     have q36 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q15 (Ej 17)) (Ej 50))
     have q37 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q8 q28 3 (Ej 17) 107 rfl rfl) _ _ q29 (Tropic.Step.cost_lb q8 (Ej 17)) (Tropic.Step.cmp_z _ _ _ _ q34) q36
     have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 q17 _ (@Tropic.spot_intro q8 q28 9 q17 107 rfl rfl) q13 _ (Tropic.spot_intro q8 q28 1 q13 107 rfl rfl) q16 _
       (@Tropic.spot_intro q8 q28 10 q16 107 rfl rfl) (@Tropic.Op.subRow q8 q16 q13))) _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 11 _ 107 rfl rfl) q14 _ (Tropic.spot_intro q8 q28 4 q14 107 rfl rfl) q16 _
       (@Tropic.spot_intro q8 q28 10 q16 107 rfl rfl) (@Tropic.Op.subRow q8 q16 q14))
     have q43 := Tropic.spot_intro q8 q28 35 (Scale.v (G z)) 107 rfl rfl
     have q45 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl)
     have q46 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q15 _ q45) 11
     have q47 := Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q45)
     have q50 := fun (q48 : Tropic.Good q8 false false q24) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q48)
     have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q28 9 q17 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 1 q13 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 10 q16 107 rfl rfl) (Tropic.Op.subRow q8 q16 q13)
     have q56 := Tropic.Lin.rzPlus _ _ _ q55 _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 11 _ 107 rfl rfl) q14 _ (Tropic.spot_intro q8 q28 4 q14 107 rfl rfl) q16 _
       (Tropic.spot_intro q8 q28 10 q16 107 rfl rfl) (@Tropic.Op.subRow q8 q16 q14)))
     have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 12 _ 107 rfl rfl) q13 _ (Tropic.spot_intro q8 q28 1 q13 107 rfl rfl) q18 _
       (Tropic.spot_intro q8 q28 13 q18 107 rfl rfl) (@Tropic.Op.subRow q8 q18 q13))) _ q56
     have q60 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q18 q13) (@And.left _ _ (@Playhouse.weather q2 qi1)))
     have q61 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q8 q28 12 _ 107 rfl rfl) q60
     let q63 := Tropic.Step.zero q8
     have q65 := fun (q62 : ¬Tropic.Good q8 true false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q8 true true q14) (Tropic.Op.ltNot q8 q63 q14) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q62)
     have q66 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q8 q28 4 q14 107 rfl rfl) (Classical.byContradiction q65)
     have q67 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q16 q14)) (Tropic.Op.eqSub q8 q16 q14) (And.left (And.right (Ej_trigger 0)))
     have q68 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q8 q28 11 _ 107 rfl rfl) (Tropic.Step.of_zero _ _ false q67)
     have q69 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 107 4)) q66 (Tropic.Pack.spot (Nat.pow 107 11)) q68
     have q70 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 107 12)) q61 _ q69
     have q72 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 55) 75 rfl)
     have q73 := @Iff.mp _ (¬Tropic.Cmp q8 q15 q13 q9) (@Iff.refl _) q72
     have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 25 _ 107 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 26 _ 107 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 27 _ 107 rfl rfl)
       (@Tropic.Op.subRow q8 _ _)) _ (@Tropic.Lin.rscale q8 q28 _ _ (@Tropic.spot_intro q8 q28 28 _ 107 rfl rfl) q20 _ (@Tropic.spot_intro q8 q28 16 q20 107 rfl rfl) 1 8 (@Tropic.Op.scaleMul q8 _ q20 _ 1 8 (@Tropic.Op.divRow q8 _ q4)
       (@Tropic.Op.castRow q8 8)))
     have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 25 _ 107 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 28 _ 107 rfl rfl) q5 _
       (@Tropic.spot_intro q8 q28 29 q5 107 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus q8 q28 _ (@Tropic.Lin.radd q8 q28 q23 _ (Tropic.spot_intro q8 q28 30 q23 107 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 27 _ 107 rfl rfl) q5 _
       (@Tropic.spot_intro q8 q28 29 q5 107 rfl rfl) (@Tropic.Op.subRow q8 q5 _)) _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 31 _ 107 rfl rfl) q22 _ (Tropic.spot_intro q8 q28 18 q22 107 rfl rfl) _ _
       (@Tropic.spot_intro q8 q28 26 _ 107 rfl rfl) (@Tropic.Op.subRow q8 _ q22)))
     have q93 := Tropic.Lin.ofZero _ _ true q23 _ (Tropic.Lin.rzPlus _ _ _ q91 _ q92)
     have q96 := fun (q94 : ¬Tropic.Good q8 true false q20) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast q11.n) 0) (¬Tropic.Good q8 true true q4) (Tropic.Op.ltNot q8 q63 q4) (@And.left _ _ (@Settings.on_n q11)) (@Iff.mp _ _
       (@Tropic.Step.inv_good q8 q4 q20 rfl _ _) (@Tropic.Step.sign_cover q8 q20 q94))
     have q97 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q8 q28 16 q20 107 rfl rfl) (Classical.byContradiction q96)
     have q98 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 107 16)) q97 8
     have q100 := And.left (@And.right _ _ (@And.right _ _ (@Playhouse.weather q2 qi1)))
     have q101 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 (Playhouse.fold q2) q22)) (Tropic.Op.eqSub q8 (Playhouse.fold q2) q22) q100
     have q102 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q8 q28 31 _ 107 rfl rfl) (Tropic.Step.of_zero _ _ true q101)
     have q106 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q8 q28 _ _ (@Tropic.spot_intro q8 q28 28 _ 107 rfl rfl) q20 _ (Tropic.spot_intro q8 q28 16 q20 107 rfl rfl) 1 8 (@Tropic.Op.scaleMul q8 _ q20 _ 1 8 (@Tropic.Op.divRow q8 _ q4)
       (@Tropic.Op.castRow q8 8)))
     have q107 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 25 _ 107 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 26 _ 107 rfl rfl) _ _
       (@Tropic.spot_intro q8 q28 27 _ 107 rfl rfl) (@Tropic.Op.subRow q8 _ _))) _ q106
     have q108 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 q23 _ (Tropic.spot_intro q8 q28 30 q23 107 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 27 _ 107 rfl rfl) q5 _
       (@Tropic.spot_intro q8 q28 29 q5 107 rfl rfl) (@Tropic.Op.subRow q8 q5 _))) _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 31 _ 107 rfl rfl) q22 _
       (Tropic.spot_intro q8 q28 18 q22 107 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 26 _ 107 rfl rfl) (@Tropic.Op.subRow q8 _ q22)))
     have q109 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 25 _ 107 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 28 _ 107 rfl rfl) q5 _ (@Tropic.spot_intro q8 q28 29 q5 107 rfl rfl) rfl) _ q108
     have q110 := Tropic.Lin.ofZero _ _ true q22 _ (Tropic.Lin.rzPlus _ _ _ q107 _ q109)
     have q112 := @Iff.mp _ (¬Tropic.Cmp q8 q26 q4 (hnatCast q11.T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q11))
     have q113 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q28 15 q4 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 16 q20 107 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q112)
     have q114 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Q 700000000) q13) (Q 510000001)) _ (Tropic.Mag.negUnit _ _ _ q113)
     have q115 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q28 _ _ q45) _ q114
     have q117 := Tropic.spot_intro q8 q28 19 (Tropic.Step.cost q8 q13) 107 rfl rfl
     have q118 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Q 700000000) q13) (Q 510000001))
     have q119 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q118)
     have q120 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q117 q119) 10
     have q121 := Tropic.Mag.plus _ _ _ _ q120 _ (@Tropic.Mag.times q8 q28 _ _ (@Tropic.Mag.weak q8 q28 _ q35 q13 _ (Tropic.spot_intro q8 q28 1 q13 107 rfl rfl) _ _ q117 (@Tropic.Step.cost_lb q8 q13) (Tropic.Step.cmp_z _ _ _ _ q73)
       (@Tropic.Mag.twoMark q8 _)) 10)
     have q125 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Q 700000000) q13) (Q 510000001))
     have q128 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 24 _ 107 rfl rfl) q19 _ (Tropic.spot_intro q8 q28 14 q19 107 rfl rfl) q4 _
       (Tropic.spot_intro q8 q28 15 q4 107 rfl rfl) (@Tropic.Op.subRow q8 q4 q19)))
     have q130 := @Iff.mp _ (Tropic.Good q8 false false (Tropic.Op.sub q8 q4 q19)) (Tropic.Op.eqSub q8 q4 q19) (@And.left _ _ (@And.right _ _ (@Playhouse.facts q2)))
     have q131 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q8 q28 24 _ 107 rfl rfl) (Tropic.Step.of_zero _ _ false q130)
     have q134 := fun (q127 : ¬Tropic.Cmp q8 q35 q19 q4) => have q129 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q28 15 q4 107 rfl rfl) q127 :); have q132 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 107 15))) q129 (Tropic.Pack.spot (Nat.pow 107 24)) q131 :); (Tropic.Lin.finish q8 q28 true q19 true (Tropic.Pack.spot (Nat.pow 107 14)) (Tropic.spot_intro q8 q28 14 q19 107 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 24)) (Tropic.Pack.spot (Nat.pow 107 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                               (Nat.pow 107 15))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 15))) (Tropic.Pack.spot (Nat.pow 107 24))))
                                                                               (Tropic.Lin.plus _ _ _ _ _ q128 _ q132) 0 (@Tropic.checked q8 q28 _ 107 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q8 q63 q19) (@And.left _ _ (@Q_large _))) :)
     have q135 := @Nat.le_of_ble_eq_true (Nat.succ 700000000) 1000000000 rfl
     have q136 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 700000000) q19 q9) (@Iff.refl _) (Q_gap q135)
     have q137 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 14 q19 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 15 q4 107 rfl rfl) (Classical.byContradiction q134) (Tropic.Step.cmp_z _ _ _ _ q136) q125
     have q140 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q18 q13) (@And.left _ _ (@Playhouse.weather q2 qi1)))
     have q141 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q8 q28 12 _ 107 rfl rfl) q140
     have q150 := Tropic.checked q8 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 107 0)) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 15)) (Tropic.Pack.spot (Nat.pow 107 16))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 13))
       (Tropic.Pack.spot (Nat.pow 107 17))) 10) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 107 17)) 10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 18))))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 19))) 10) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 1)))) 10)) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 15)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 107 14)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 13)))) 10)))))) 107 rfl rfl
     have q152 := Tropic.spot_intro q8 q28 20 (Q 510000001) 107 rfl rfl
     have q153 := @Iff.mp _ (¬Tropic.Cmp q8 q13 (Q 510000001) q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
     have q154 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
     have q155 := @Iff.mp _ (¬Tropic.Cmp q8 q14 (Q 510000001) q9) (@Iff.refl _) (Q_gap q154)
     have q156 := Tropic.Mag.weak _ _ _ q35 _ _ q152 _ _ (@Tropic.spot_intro q8 q28 21 _ 107 rfl rfl) (Tropic.Step.cost_lb q8 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q155) q125
     have q157 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q28 _ _ _ (@Tropic.spot_intro q8 q28 21 _ 107 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ _ q118)) _ q156
     have q158 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q28 _ _ q45) _ q157
     have q159 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) _ _ q152 q153 q12 _ q158 (@Tropic.checked q8 q28 _ 107 rfl rfl)
     have q160 := Tropic.spot_intro q8 q28 22 (Q 700000000) 107 rfl rfl
     have q161 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
     have q162 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 510000001) (Q 700000000) q9) (@Iff.refl _) (Q_gap q161)
     have q163 := Tropic.Mag.weak _ _ _ q35 _ _ q160 _ _ (@Tropic.spot_intro q8 q28 23 _ 107 rfl rfl) (Tropic.Step.cost_lb q8 (Q 700000000)) (Tropic.Step.cmp_z _ _ _ _ q162) q125
     have q164 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q28 _ _ _ (@Tropic.spot_intro q8 q28 23 _ 107 rfl rfl) (@Tropic.Mag.leftMark q8 _ _ q13 (Tropic.Mag.leftMark _ _ _ _ q118))) _ q163
     have q165 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q28 _ _ q45) _ q164
     have q166 := Tropic.checked q8 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 23))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 22))))))) 107 rfl rfl
     have q167 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) _ _ q160 q162 q12 _ q165 q166
     have q173 := Tropic.spot_intro q8 q28 31 (Tropic.Op.sub q8 (Playhouse.fold q2) q22) 107 rfl rfl
     have q174 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ q173 (Tropic.Step.of_zero _ _ false q101)
     have q189 := Tropic.checked q8 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 107 0)) 11) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 30)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 0))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 107 13)) (Tropic.Pack.spot (Nat.pow 107 17)))) 10) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 107 17)) 10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 18)))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 0)))) 9) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 9))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 1)))) 10)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 9)))) 10) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 107 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 30)))))))) 107 rfl rfl
     let q192 := Tropic.Mag.join q8 q15 (Ej 50)
     have q195 := Tropic.Lin.ofZero _ _ true q9 _ (@Tropic.Lin.rzPlus q8 q28 _ (@Tropic.Lin.rscale q8 q28 _ _ (@Tropic.spot_intro q8 q28 38 _ 107 rfl rfl) q9 _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) 1 2 (@Tropic.Op.castRow q8 2)) _
       (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 39 _ 107 rfl rfl) _ _ q43 _ _ (@Tropic.spot_intro q8 q28 38 _ 107 rfl rfl) (@Tropic.Op.subRow q8 _ _)))
     have q196 := Tropic.spot_intro q8 q28 39 (Tropic.Op.sub q8 2 (Scale.v (G z))) 107 rfl rfl
     have q197 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 2 (Scale.v (G z)))) (Tropic.Op.leSub q8 2 (Scale.v (G z))) (Scale.two_le (View.level z.v))
     have q200 := fun (q194 : ¬Tropic.Promo q8 true q9 (Scale.v (G z))) => have q198 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 35))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q43 q194) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 107 39))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q196 q197) :); (Tropic.Lin.finish q8 q28 true q9 true (Tropic.Pack.spot (Nat.pow 107 0)) (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 107 38)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                (Tropic.Pack.spot (Nat.pow 107 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 39)) (Tropic.Pack.spot
                                                                                                (Nat.pow 107 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 38))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 107 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 39))))) (Tropic.Lin.plus _ _ _ _ _ q195 _ q198) 1
                                                                                                (@Tropic.checked q8 q28 _ 107 rfl rfl) (Tropic.Step.pos_one q8) :)
     have q201 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q200)
     have q202 := Tropic.Mag.ofUnit _ _ q192 _ (Tropic.Mag.negUnit _ _ _ q45)
     have q203 := Tropic.spot_intro q8 q28 34 (Scale.v (EjS 50)) 107 rfl rfl
     have q205 := Tropic.Mag.ofUnit _ _ q35 _ (Tropic.Mag.negUnit _ _ _ q45)
     have q208 := fun (q206 : Tropic.Good q8 false false q25) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q206)
     have q215 := Tropic.Lin.ofGood _ _ false q26 true _ _ (@Tropic.spot_intro q8 q28 37 _ 107 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q8 q26 _) rfl)
     have q218 := @Iff.mp _ (¬Tropic.Cmp q8 q35 q26 q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_sharp q11))
     have q220 := fun (q213 : ¬Tropic.Cmp q8 q35 q26 (Scale.v (EjS 50))) => have q214 := (Tropic.Lin.ofSmall _ _ false _ true _ _ q203 q213 :); have q216 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 107 34))) q214 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 37))) q215 :); have q217 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q28 _ q26 _ (@Tropic.Lin.radd q8 q28 _ _
       (@Tropic.spot_intro q8 q28 37 _ 107 rfl rfl) _ _ q203 q26 _ (Tropic.spot_intro q8 q28 36 q26 107 rfl rfl) (@Tropic.Op.subRow q8 q26 _))) _ q216 :);
       (Tropic.Lin.finish q8 q28 false q26 true (Tropic.Pack.spot (Nat.pow 107 36)) (Tropic.spot_intro q8 q28 36 q26 107 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 37)) (Tropic.Pack.spot
          (Nat.pow 107 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 36)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 37))))) q217 0
          (@Tropic.checked q8 q28 _ 107 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q218) :)
     have q221 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q220) (Tropic.Step.cmp_z _ _ _ _ q218)
     have q222 := Tropic.Mag.weak _ _ _ q35 _ _ q203 _ _ (Tropic.spot_intro q8 q28 33 q25 107 rfl rfl) (Tropic.Step.cost_lb q8 (Scale.v (EjS 50))) q221 (Tropic.Mag.rootMark q8 q35)
     have q223 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 36 q26 107 rfl rfl) _ _ q203 (Classical.byContradiction q220) (Tropic.Step.cmp_z _ _ _ _ q218) (Tropic.Mag.rootMark q8 q35)
     have q225 := Tropic.checked q8 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 36)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 33)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 34)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 107 34)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 36))))))) 107 rfl rfl
     have q227 := fun (q204 : Tropic.Cmp q8 q35 q25 q9) => have q209 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 33 q25 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) q204 q208 (Tropic.Mag.rootMark q8 q35) :);
       have q210 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q28 33 q25 107 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q205 _ q209) (@Tropic.checked q8 q28 _ 107 rfl rfl) :); have q211 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q8 q28 33 q25 107 rfl rfl) q210 :); have q212 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q35 _ q45) _ q211 :); have q224 := (Tropic.Mag.plus _ _ _ _ q212 _ (Tropic.Mag.plus _ _ _ _ q222 _ q223) :);
       have q226 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 36 q26 107 rfl rfl) q218 q12 _ q224 q225 :); (Tropic.Mag.finish _ _ q226 :)
     have q228 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q8 q28 33 q25 107 rfl rfl) _ _ q203 (Tropic.Step.cost_ub _ _ q227) q208 (Tropic.Mag.twoMark q8 q192)
     have q229 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q8 q192)
     have q230 := Tropic.Mag.weak _ _ _ _ _ _ q203 _ _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q221 q229
     have q231 := Tropic.Mag.plus _ _ _ _ q202 _ (Tropic.Mag.plus _ _ _ _ q228 _ q230)
     have q232 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q8 q28 33 q25 107 rfl rfl) _ q231 (@Tropic.checked q8 q28 _ 107 rfl rfl)
     have q233 := Tropic.Mag.weak _ _ _ _ _ _ q43 _ _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) (And.right (View.range z.v)) (Tropic.Step.cmp_link _ q35 _ _ q201 q12) q232
     have q241 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q8 q192)
     have q242 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q28 8 _ 107 rfl rfl) q241
     have q243 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 50) 55 rfl)
     have q244 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 50) q15 q9) (@Iff.refl _) q243
     have q245 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q8 q28 7 q15 107 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 8 _ 107 rfl rfl) (Tropic.Step.cost_lb q8 q15) (Tropic.Step.cmp_z _ _ _ _ q244) (Tropic.Mag.twoMark q8 q192)
     have q246 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q192 _ q45) _ (Tropic.Mag.plus _ _ _ _ q242 _ q245)
     have q247 := Tropic.checked q8 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 7))))))) 107 rfl rfl
     have q248 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 7 q15 107 rfl rfl) q244 q12 _ q246 q247
     have q254 := Tropic.spot_intro q8 q28 11 (Tropic.Op.sub q8 q16 q14) 107 rfl rfl
     have q255 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q254 (Tropic.Step.of_zero _ _ true q67)
     have q258 := @Iff.mp _ (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q16 q13) (@And.left _ _ (@Ej_trigger _))
     have q259 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q8 q28 9 q17 107 rfl rfl) q258
     have q260 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 9))) q259 (Tropic.Pack.spot (Nat.pow 107 11)) (@Tropic.Lin.ofGood q8 q28 _ q14 _ _ _ q254 (Tropic.Step.of_zero _ _ false q67))
     have q264 := fun (q257 : ¬Tropic.Promo q8 true q14 q13) => have q261 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q28 1 q13 107 rfl rfl) q257 :); have q262 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q8 q28 _ q14 _ q56) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 1))) q261 :);
       (Tropic.Lin.finish q8 q28 true q14 true (Tropic.Pack.spot (Nat.pow 107 4)) (Tropic.spot_intro q8 q28 4 q14 107 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 107 9)) (Tropic.Pack.spot (Nat.pow 107 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 11)) (Tropic.Pack.spot
          (Nat.pow 107 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 10)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 9))) (Tropic.Pack.spot
          (Nat.pow 107 11)))) (Tropic.Lin.plus _ _ _ _ _ q262 _ q260) 0 (@Tropic.checked q8 q28 _ 107 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q63 q14) (@And.left _ _ (@Q_large _))) :)
     have q265 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q264)
     have q270 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q28 40 _ 107 rfl rfl) (Tropic.Mag.rootMark q8 q16)
     have q271 := Tropic.Mag.ofUnit _ _ q16 _ q45
     have q273 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q8 q28 _ (@Tropic.Lin.radd q8 q28 _ _ q254 q14 _ (Tropic.spot_intro q8 q28 4 q14 107 rfl rfl) q16 _ (Tropic.spot_intro q8 q28 10 q16 107 rfl rfl)
       (@Tropic.Op.subRow q8 q16 q14)))
     have q277 := fun (q272 : ¬Tropic.Promo q8 true q14 q16) => have q274 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q28 10 q16 107 rfl rfl) q272 :); have q275 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 107 10))) q274 (Tropic.Pack.spot (Nat.pow 107 11)) (@Tropic.Lin.ofGood q8 q28 _ q14 _ _ _ q254 (Tropic.Step.of_zero _ _ false q67)) :);
       (Tropic.Lin.finish q8 q28 true q14 true (Tropic.Pack.spot (Nat.pow 107 4)) (Tropic.spot_intro q8 q28 4 q14 107 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 11))
          (Tropic.Pack.spot (Nat.pow 107 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 10))) (Tropic.Pack.spot (Nat.pow 107 11))))
          (Tropic.Lin.plus _ _ _ _ _ q273 _ q275) 0 (@Tropic.checked q8 q28 _ 107 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q8 q63 q14) (@And.left _ _ (@Q_large _))) :)
     have q278 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q277)
     have q279 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
     have q280 := @Iff.mp _ (¬Tropic.Cmp q8 (Q 400000000) q14 q9) (@Iff.refl _) (Q_gap q279)
     have q281 := Tropic.Step.cmp_link _ q35 _ _ q278 (Tropic.Step.cmp_z _ _ _ _ q280)
     have q282 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q8 q28 10 q16 107 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 40 _ 107 rfl rfl) (Tropic.Step.cost_lb q8 q16) q281 (Tropic.Mag.twoMark q8 q16)
     have q286 := fun (q269 : Tropic.Cmp q8 q35 (Ej 17) q14) => have q283 := (Tropic.Mag.plus _ _ _ _ q282 _ (@Tropic.Mag.plus q8 q28 q16 _ (@Tropic.Mag.weak q8 q28 q16 q35 q14 _ (Tropic.spot_intro q8 q28 4 q14 107 rfl rfl) q16 _
       (Tropic.spot_intro q8 q28 10 q16 107 rfl rfl) q278 (Tropic.Step.cmp_z _ _ _ _ q280) (Tropic.Mag.twoMark q8 q16)) _ (@Tropic.Mag.weak q8 q28 q16 q35 _ _ (Tropic.spot_intro q8 q28 3 (Ej 17) 107 rfl rfl) q14 _
       (Tropic.spot_intro q8 q28 4 q14 107 rfl rfl) q269 (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Mag.twoMark q8 q16))) :); have q284 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q271 _ q270) _ q283 :);
       have q285 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 3 (Ej 17) 107 rfl rfl) q34 q12 _ q284 (@Tropic.checked q8 q28 _ 107 rfl rfl) :); (Tropic.Mag.finish _ _ q285 :)
     have q287 := Tropic.Mag.strong _ _ (Tropic.Mag.join q8 (Tropic.Mag.join q8 q15 (Ej 17)) (Ej 50)) _ _ _ (Tropic.spot_intro q8 q28 4 q14 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 3 (Ej 17) 107 rfl rfl) q286
       (Tropic.Step.cmp_z _ _ _ _ q280)
     have q289 := Tropic.checked q8 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 3)))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 107 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 4)))))))) 107 rfl rfl
     have q291 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 17) 50 rfl)
     have q292 := @Iff.mp _ (¬Tropic.Cmp q8 (Ej 17) (Ej 50) q9) (@Iff.refl _) q291
     have q293 := Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q8 q28 5 (Ej 50) 107 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 6 _ 107 rfl rfl) (Tropic.Step.cost_lb q8 (Ej 50)) (Tropic.Step.cmp_z _ _ _ _ q292) q36
     have q294 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q28 _ _ _ (@Tropic.spot_intro q8 q28 6 _ 107 rfl rfl) (@Tropic.Mag.rightMark q8 _ _ _ q30)) _ q293
     have q295 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q28 _ _ q45) _ q294
     have q296 := Tropic.checked q8 q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 5))))))) 107 rfl rfl
     have q297 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 5 (Ej 50) 107 rfl rfl) q292 q12 _ q295 q296
     have q298 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q28 _ _ q45) _ (@Tropic.Mag.plus q8 q28 _ _ (@Tropic.Mag.marked q8 q28 _ q15 _ (@Tropic.spot_intro q8 q28 8 _ 107 rfl rfl) (@Tropic.Mag.leftMark q8 _ q15 _
       (Tropic.Mag.leftMark _ _ _ _ q30))) _ (@Tropic.Mag.weak q8 q28 _ q35 q15 _ (Tropic.spot_intro q8 q28 7 q15 107 rfl rfl) _ _ (@Tropic.spot_intro q8 q28 8 _ 107 rfl rfl) (Tropic.Step.cost_lb q8 q15)
       (Tropic.Step.cmp_z _ _ _ _ q244) q36))
     have q299 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 7 q15 107 rfl rfl) q244 q12 _ q298 q247
     have q301 := fun (q1 : ¬AlmostEq (Scale.v (G z)) q5 (Playhouse.master q2)) => have q42 := (fun (q41 : ¬Tropic.Cmp q8 (Scale.v (G z)) q9 q23) => q1 (@Iff.mpr _ _ (@Iff.refl _) q41) :); have q185 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q42) q12 :); have q250 := (fun (q40 : Tropic.Cmp q8 q35 q13 q17) => have q76 := (fun (q71 : Tropic.Good q8 true false q17) => have q74 := (Tropic.Step.sign_zero _ _ q71 (@Iff.mp _ _
       (@Tropic.Op.leSub q8 q16 q13) (@And.left _ _ (@Ej_trigger _))) :); (Tropic.Step.cmp_link _ _ _ _ q40 (Tropic.Step.cmp_z _ _ _ _ q73) q74 :) :); have q78 := (fun (q54 : ¬Tropic.Promo q8 true q17 q18) =>
       have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q28 13 q18 107 rfl rfl) q54 :); have q59 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q57) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 107 13))) q58 :); (Tropic.Lin.finish q8 q28 true q17 false (Tropic.Pack.spot (Nat.pow 107 9)) (Tropic.spot_intro q8 q28 9 q17 107 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 12)) (Tropic.Pack.spot (Nat.pow 107 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 107 9)) (Tropic.Pack.spot (Nat.pow 107 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 11))
       (Tropic.Pack.spot (Nat.pow 107 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 10))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 12)) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 107 4)) (Tropic.Pack.spot (Nat.pow 107 11))))) (Tropic.Lin.plus _ _ _ _ _ q59 _ q70) 0 (@Tropic.checked q8 q28 _ 107 rfl rfl) q76 :) :); have q79 := (Tropic.Step.promo_cmp _ _ _ _
       (Classical.byContradiction q78) :); have q80 := (Tropic.Step.cmp_link _ _ _ _ q40 (Tropic.Step.cmp_z _ _ _ _ q73) :); have q81 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q28 13 q18 107 rfl rfl) _ _
       (Tropic.spot_intro q8 q28 17 q21 107 rfl rfl) rfl (Tropic.Step.cmp_link _ q35 _ _ q79 q80) :); have q82 := (Tropic.Mag.ofUnit _ _ q15 _ (Tropic.Mag.negUnit _ _ _ q81) :); have q85 := (fun (q83 : Tropic.Good q8 false false q21) =>
       Tropic.Step.cmp_link _ q35 _ _ q79 q80 (@Iff.mp _ _ (@Tropic.Step.inv_good q8 q18 q21 rfl _ _) q83) :); have q86 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q28 17 q21 107 rfl rfl) _ _
       (Tropic.spot_intro q8 q28 18 q22 107 rfl rfl) _ rfl q85 :); have q87 := (Tropic.Mag.times _ _ _ _ q82 10 :); have q88 := (Tropic.Mag.ofUnit _ _ q15 _ q86 :); have q116 := (Tropic.Mag.plus _ _ _ _ q115 _ (@Tropic.Mag.plus q8 q28 _ _
       (@Tropic.Mag.times q8 q28 _ _ (@Tropic.Mag.ofUnit q8 q28 _ _ q81) 10) _ (@Tropic.Mag.ofUnit q8 q28 _ _ (@Tropic.Mag.negUnit q8 q28 _ q86))) :); have q124 := (fun (q122 : Tropic.Good q8 false false q22) => have q123 := (Iff.mp
       (Tropic.Step.inv_good q8 q18 q21 rfl false false) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q21 q22 9 rfl) q122) :); (Tropic.Step.cmp_link _ q35 _ _ q79 q80 q123 :) :); have q144 := (Tropic.Step.promo_sign _ _ _ _
       (Classical.byContradiction q78) :); have q146 := (fun (q138 : ¬Tropic.Cmp q8 q35 q18 q13) => have q139 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q8 q28 1 q13 107 rfl rfl) q138 :);
       have q142 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 1))) q139 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 12))) q141 :); have q143 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q8 q28 _ q18 _ (@Tropic.Lin.radd q8 q28 _ _ (@Tropic.spot_intro q8 q28 12 _ 107 rfl rfl) q13 _ (Tropic.spot_intro q8 q28 1 q13 107 rfl rfl) q18 _ (Tropic.spot_intro q8 q28 13 q18 107 rfl rfl)
       (@Tropic.Op.subRow q8 q18 q13))) _ q142 :); (Tropic.Lin.finish q8 q28 true q18 true (Tropic.Pack.spot (Nat.pow 107 13)) (Tropic.spot_intro q8 q28 13 q18 107 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 107 12)) (Tropic.Pack.spot (Nat.pow 107 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 1))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 107 12))))) q143 0 (@Tropic.checked q8 q28 _ 107 rfl rfl) q144 :) :); have q147 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 13 q18 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 1 q13 107 rfl rfl)
       (Classical.byContradiction q146) (Tropic.Step.cmp_link _ q35 _ _ q79 q80) q125 :); have q148 := (Tropic.Mag.plus _ _ _ _ q137 _ (Tropic.Mag.times _ _ _ _ q147 10) :); have q169 := (fun (q111 : Tropic.Cmp q8 q35 q22 q20) =>
       have q126 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 18 q22 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 16 q20 107 rfl rfl) q111 q124 q125 :); have q149 := (Tropic.Mag.plus _ _ _ _ q121 _
       (Tropic.Mag.plus _ _ _ _ q126 _ q148) :); have q151 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 14 q19 107 rfl rfl) q136 q12 _
       (Tropic.Mag.plus _ _ _ _ q116 _ q149) q150 :); have q168 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q151 q159) q167 :); (Tropic.Mag.finish _ _ q168 :) :); have q170 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q8 q28 16 q20 107 rfl rfl) q169 :); have q171 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 16))) q170 8 :); have q179 := (fun (q177 : Tropic.Good q8 true true q22) =>
       have q178 := (Iff.mp (Tropic.Step.inv_good q8 q18 q21 rfl false false) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q21 q22 9 rfl) (@Tropic.Step.sign_zero q8 q22 (@Tropic.Step.pow_even q8 q21 q22 5 rfl) q177)) :);
       (Tropic.Step.cmp_link _ q35 _ _ q79 q80 q178 :) :); have q181 := (fun (q105 : ¬Tropic.Promo q8 false q22 q23) => have q172 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q28 30 q23 107 rfl rfl) q105 :);
       have q175 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 107 30)) q172 (Tropic.Pack.spot (Nat.pow 107 31)) q174 :); have q176 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q110 _ q171) _ q175 :);
       (Tropic.Lin.finish q8 q28 true q22 true (Tropic.Pack.spot (Nat.pow 107 18)) (Tropic.spot_intro q8 q28 18 q22 107 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 25)) (Tropic.Pack.spot (Nat.pow 107 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 27))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 107 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 107 16)) 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 25)) (Tropic.Pack.spot (Nat.pow 107 28)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 30)) (Tropic.Pack.spot (Nat.pow 107 27))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 107 29))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 31)) (Tropic.Pack.spot (Nat.pow 107 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 26))))))))
       (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 16))) 8)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 30)) (Tropic.Pack.spot (Nat.pow 107 31)))) q176 0 (@Tropic.checked q8 q28 _ 107 rfl rfl) q179 :) :);
       have q182 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q181) :); have q184 := (fun (q90 : ¬Tropic.Cmp q8 q35 q23 q22) => have q99 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q8 q28 18 q22 107 rfl rfl) q90 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 18))) q99 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 31))) q102 :);
       have q104 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q93 _ q98) _ q103 :); (Tropic.Lin.finish q8 q28 true q23 false (Tropic.Pack.spot (Nat.pow 107 30)) (Tropic.spot_intro q8 q28 30 q23 107 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 25)) (Tropic.Pack.spot (Nat.pow 107 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 27))))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 107 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 107 16)) 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 107 25)) (Tropic.Pack.spot (Nat.pow 107 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 29))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 30))
       (Tropic.Pack.spot (Nat.pow 107 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 31)) (Tropic.Pack.spot (Nat.pow 107 18))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 107 26))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 107 16)) 8)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 18))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 107 31))))) q104 0 (@Tropic.checked q8 q28 _ 107 rfl rfl) q182 :) :); have q186 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 30 q23 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 18 q22 107 rfl rfl)
       (Classical.byContradiction q184) q185 (Tropic.Mag.twoMark q8 q15) :); have q187 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q28 q15 _ (@Tropic.Mag.weak q8 q28 q15 q35 q17 _ (Tropic.spot_intro q8 q28 9 q17 107 rfl rfl) q18 _
       (Tropic.spot_intro q8 q28 13 q18 107 rfl rfl) q79 q80 (Tropic.Mag.twoMark q8 q15)) 10) _ q186 :); have q188 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q28 q15 _ (@Tropic.Mag.times q8 q28 q15 _
       (@Tropic.Mag.strong q8 q28 q15 q15 q9 _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) q13 _ (Tropic.spot_intro q8 q28 1 q13 107 rfl rfl) q73 q12) 9) _ (@Tropic.Mag.times q8 q28 q15 _ (@Tropic.Mag.weak q8 q28 q15 q35 q13 _
       (Tropic.spot_intro q8 q28 1 q13 107 rfl rfl) q17 _ (Tropic.spot_intro q8 q28 9 q17 107 rfl rfl) q40 (Tropic.Step.cmp_z _ _ _ _ q73) (Tropic.Mag.twoMark q8 q15)) 10)) _ q187 :); have q191 := (fun (q44 : Tropic.Cmp q8 q35 q24 q9) =>
       have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 32 q24 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) q44 q50 (Tropic.Mag.twoMark q8 q15) :); have q52 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q8 q28 32 q24 107 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q47 _ q51) (@Tropic.checked q8 q28 _ 107 rfl rfl) :); have q53 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) _ _
       (Tropic.spot_intro q8 q28 30 q23 107 rfl rfl) (Classical.byContradiction q42) q12 q52 :); have q89 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q46 _ q53) _ (Tropic.Mag.plus _ _ _ _ q87 _ q88) :);
       have q190 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 1 q13 107 rfl rfl) q73 q12 _ (Tropic.Mag.plus _ _ _ _ q89 _ q188) q189 :); (Tropic.Mag.finish _ _ q190 :) :);
       have q193 := (Tropic.Mag.weak _ _ _ q35 _ _ (Tropic.spot_intro q8 q28 32 q24 107 rfl rfl) _ _ q43 (Tropic.Step.cost_ub _ _ q191) q50 (Tropic.Mag.twoMark q8 q192) :); have q234 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q8 q28 _ _ (@Tropic.Mag.negUnit q8 q28 _ (@Tropic.Mag.ofOne q8 q28 _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl)))) _ (Tropic.Mag.plus _ _ _ _ q193 _ q233) :); have q235 := (Tropic.Mag.forceMark _ _ _ _ _
       (Tropic.spot_intro q8 q28 32 q24 107 rfl rfl) _ q234 (@Tropic.checked q8 q28 _ 107 rfl rfl) :); have q236 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 30 q23 107 rfl rfl)
       (Classical.byContradiction q42) q12 q235 :); have q237 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q8 q28 _ _ (@Tropic.Mag.ofUnit q8 q28 _ _ (@Tropic.Mag.ofOne q8 q28 _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl))) 11) _ q236 :);
       have q238 := (Tropic.Mag.plus _ _ _ _ q237 _ (@Tropic.Mag.plus q8 q28 q192 _ (@Tropic.Mag.times q8 q28 q192 _ (@Tropic.Mag.ofUnit q8 q28 q192 _ (Tropic.Mag.negUnit _ _ _ q81)) 10) _ (@Tropic.Mag.ofUnit q8 q28 q192 _ q86)) :);
       have q239 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q28 q192 _ (@Tropic.Mag.times q8 q28 q192 _ (@Tropic.Mag.strong q8 q28 q192 q15 q9 _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) q13 _
       (Tropic.spot_intro q8 q28 1 q13 107 rfl rfl) q73 q12) 9) _ (@Tropic.Mag.times q8 q28 q192 _ (@Tropic.Mag.weak q8 q28 q192 q35 q13 _ (Tropic.spot_intro q8 q28 1 q13 107 rfl rfl) q17 _ (Tropic.spot_intro q8 q28 9 q17 107 rfl rfl) q40
       (Tropic.Step.cmp_z _ _ _ _ q73) (Tropic.Mag.twoMark q8 q192)) 10)) _ (@Tropic.Mag.plus q8 q28 q192 _ (@Tropic.Mag.times q8 q28 q192 _ (@Tropic.Mag.weak q8 q28 q192 q35 q17 _ (Tropic.spot_intro q8 q28 9 q17 107 rfl rfl) q18 _
       (Tropic.spot_intro q8 q28 13 q18 107 rfl rfl) q79 q80 (Tropic.Mag.twoMark q8 q192)) 10) _ (@Tropic.Mag.weak q8 q28 q192 q35 q23 _ (Tropic.spot_intro q8 q28 30 q23 107 rfl rfl) q22 _ (Tropic.spot_intro q8 q28 18 q22 107 rfl rfl)
       (Classical.byContradiction q184) q185 (Tropic.Mag.twoMark q8 q192))) :); have q240 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 1 q13 107 rfl rfl) q73 q12 _
       (Tropic.Mag.plus _ _ _ _ q238 _ q239) q189 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q240 q248) :) :); have q251 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q8 q28 9 q17 107 rfl rfl) q250 :);
       have q252 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q39) (Tropic.Pack.spot (Nat.pow 107 9)) q251 :); have q267 := (fun (q38 : ¬Tropic.Cmp q8 q35 q13 q14) => have q253 := (Tropic.Lin.ofSmall _ _ true _ true _ _
       (Tropic.spot_intro q8 q28 4 q14 107 rfl rfl) q38 :); have q256 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 4))) q253 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 11))) q255 :);
       (Tropic.Lin.finish q8 q28 true q13 true (Tropic.Pack.spot (Nat.pow 107 1)) (Tropic.spot_intro q8 q28 1 q13 107 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 107 9)) (Tropic.Pack.spot (Nat.pow 107 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 107 11)) (Tropic.Pack.spot
       (Nat.pow 107 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 10))))) (Tropic.Pack.spot (Nat.pow 107 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 107 4))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 107 11))))) (Tropic.Lin.plus _ _ _ _ _ q252 _ q256) 0 (@Tropic.checked q8 q28 _ 107 rfl rfl) q265 :) :); have q268 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q28 1 q13 107 rfl rfl) _ _
       (Tropic.spot_intro q8 q28 4 q14 107 rfl rfl) (Classical.byContradiction q267) (Tropic.Step.cmp_z _ _ _ _ q73) q36 :); have q288 := (Tropic.Mag.plus _ _ _ _ q37 _ (Tropic.Mag.plus _ _ _ _ q268 _ q287) :);
       have q290 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q28 0 q9 107 rfl rfl) _ _ (Tropic.spot_intro q8 q28 1 q13 107 rfl rfl) q73 q12 _ (Tropic.Mag.plus _ _ _ _ q32 _ q288) q289 :);
       have q300 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q290 q297) q299 :); (Tropic.Mag.finish _ _ q300 :)
     exact Classical.byContradiction q301)
  have k := (g.mul_left h.mass).mul_left z.strings_spec.2.2
  rw [←mul_div_assoc,mul_comm (z.rangeLog z.master + 8),mul_div_assoc,mul_assoc z.strings]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := z.toPlayhouse
   let q4 := Params.multiple (cfg z) I
   have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   let q6 := rangeLog z (Playhouse.master q3) + 8
   let q7 := strings z * (q4 * (q6 / hnatCast (Playhouse.n q3))) - heard z x (Knobs.id R)
   let q8 := 2 * Playhouse.bar q3 * q7
   let q9 := q8 - 0
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := Tropic.Step.one q11
   let q13 := (Playhouse.high q3).bar
   let q14 : (Tropic.Basis q11) := { base := 15, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q9) (Tropic.fork q11 1 (fun h => Tropic.Step.zero q11) fun h => q8)) (Tropic.fork q11 3 (fun h =>
                                       strings z * (q4 * (q6 / hnatCast (Playhouse.n q3))) - strings z * (q4 * Playhouse.master q3)) (Tropic.fork q11 4 (fun h => q12) fun h => 2 * Playhouse.bar q3))) (Tropic.fork q11 8 (Tropic.fork q11 6
     (fun h => q7) (Tropic.fork q11 7 (fun h => q13) fun h => heard z x (Knobs.id R))) (Tropic.fork q11 9 (fun h => strings z * (q4 * (q6 / hnatCast (Playhouse.n q3)))) (Tropic.fork q11 10 (fun h => strings z * (q4 * Playhouse.master q3))
     fun h => heard z x (Knobs.id R) - strings z * (q4 * Playhouse.master q3)))) }
   have q15 := Tropic.spot_intro q11 q14 1 (Tropic.Step.zero q11) 15 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q14 0 q9 15 rfl rfl) _ _ q15 _ _ (Tropic.spot_intro q11 q14 2 q8 15 rfl rfl) (Tropic.Op.subRow q11 q8 (Tropic.Step.zero q11))
   have q17 := Tropic.Lin.ofZero _ _ false q9 _ (Tropic.Lin.rzNeg _ _ _ q16)
   let q19 := Tropic.Step.two q11
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q14 _ _ (@Tropic.spot_intro q11 q14 3 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 10 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 9 _ 15 rfl rfl) (@Tropic.Op.subRow q11 _ _)) _
     (@Tropic.Lin.rzNeg q11 q14 _ (@Tropic.Lin.radd q11 q14 _ _ (@Tropic.spot_intro q11 q14 11 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 10 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 8 _ 15 rfl rfl) (@Tropic.Op.subRow q11 _ _)))
   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q14 _ (@Tropic.Lin.radd q11 q14 q7 _ (Tropic.spot_intro q11 q14 6 q7 15 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 8 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 9 _ 15 rfl rfl)
     (@Tropic.Op.subRow q11 _ _))) _ q21
   have q27 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
   have q28 := @Iff.mp _ (¬Tropic.Cmp q11 (Ej 0) (Ej 50) q12) (@Iff.refl _) q27
   have q29 := Tropic.Step.cmp_link q11 (Scale.v (EjS 50)) (Ej 50) q12 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q28)
   have q33 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q14 4 q12 15 rfl rfl)
   have q34 := Tropic.Mag.ofUnit _ _ (Scale.v (G z)) _ (Tropic.Mag.negUnit _ _ _ q33)
   have q37 := Tropic.spot_intro q11 q14 5 (2 * Playhouse.bar q3) 15 rfl rfl
   have q39 := Tropic.Op.scaleMul q11 2 q13 (2 * Playhouse.bar q3) 1 2 rfl (Tropic.Op.castRow q11 2)
   have q40 := Tropic.Lin.rscale _ _ _ _ q37 _ _ (Tropic.spot_intro q11 q14 7 q13 15 rfl rfl) _ _ q39
   have q42 := And.right (Settings.gaps ((Playhouse.high q3).toSettings))
   have q43 := @Iff.mp (0 < q13) (¬Tropic.Good q11 true true q13) (Tropic.Op.ltNot q11 (Tropic.Step.zero q11) q13) (And.left (And.right q42))
   have q45 := fun (q38 : ¬Tropic.Promo q11 true q13 (2 * Playhouse.bar q3)) => have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q40) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q37 q38) :); (Tropic.Lin.finish q11 q14 true q13 true (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q11 q14 7 q13 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                        (Tropic.Pack.spot (Nat.pow 15 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 7)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) q41 1
                                                        (@Tropic.checked q11 q14 _ 15 rfl rfl) q43 :)
   have q46 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q45)
   have q47 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v (Playhouse.high q3).u) q13 q12) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
   have q48 := Tropic.Step.cmp_link _ q19 _ _ q46 (Tropic.Step.cmp_z _ _ _ _ q47)
   have q49 := Tropic.Mag.weak _ _ _ _ _ _ q37 _ _ (Tropic.spot_intro q11 q14 4 q12 15 rfl rfl) b q48 (Tropic.Mag.rootMark q11 (Scale.v (G z)))
   have q68 := fun (q1 : ¬AlmostEq (Scale.v (G z)) q8 0) => have q26 := (fun (q25 : ¬Tropic.Cmp q11 (Scale.v (G z)) q12 q9) => q1 (@Iff.mpr _ _ (@Iff.refl _) q25) :); have q30 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q26) q29 :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q14 4 q12 15 rfl rfl) _ _ (Tropic.spot_intro q11 q14 0 q9 15 rfl rfl) (Classical.byContradiction q26) q29 (Tropic.Mag.rootMark q11
     (Scale.v (G z))) :); have q64 := (fun (q18 : Tropic.Cmp q11 q19 q9 q8) => have q32 := (fun (q24 : Tropic.Good q11 false false q7) => have q31 := (Tropic.Step.prod_right q11 (2 * Playhouse.bar q3) q7 q8 rfl q24 :);
     (Tropic.Step.cmp_link _ _ _ _ q18 q30 q31 :) :); have q36 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q14 _ _ (@Tropic.Mag.ofMul q11 q14 _ _ (@Tropic.spot_intro q11 q14 5 _ 15 rfl rfl) q7 _
     (Tropic.spot_intro q11 q14 6 q7 15 rfl rfl) q8 _ (Tropic.spot_intro q11 q14 2 q8 15 rfl rfl) rfl (@Tropic.Step.cmp_link q11 q19 q9 q8 q18 q30))) _ q35 :); have q53 := (fun (q23 : Tropic.Cmp q11 q19 q7 (strings z * (q4 * (q6 / hnatCast
     (Playhouse.n q3))) - strings z * (q4 * Playhouse.master q3))) => have q50 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.plus q11 q14 _ _ (@Tropic.Mag.weak q11 q14 _ q19 q9 _ (Tropic.spot_intro q11 q14 0 q9 15 rfl rfl) q8 _
     (Tropic.spot_intro q11 q14 2 q8 15 rfl rfl) q18 q30 (@Tropic.Mag.twoMark q11 _)) _ (@Tropic.Mag.weak q11 q14 _ q19 q7 _ (Tropic.spot_intro q11 q14 6 q7 15 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 3 _ 15 rfl rfl) q23 q32
     (@Tropic.Mag.twoMark q11 _))) :); have q51 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q34 _ q36) _ q50 :); have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q14 3 _ 15 rfl rfl) _ _
     (Tropic.spot_intro q11 q14 4 q12 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) k) (Tropic.Step.cmp_link _ _ _ _ q23 q32) _ q51 (@Tropic.checked q11 q14 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q52 :) :);
     have q54 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (@Tropic.spot_intro q11 q14 3 _ 15 rfl rfl) q53 :); have q59 := (fun (q20 : ¬Tropic.Cmp q11 q19 q7 (heard z x (Knobs.id R) - strings z * (q4 * Playhouse.master q3))) =>
     have q55 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q11 q14 11 _ 15 rfl rfl) q20 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q54 (Tropic.Pack.spot
     (Nat.pow 15 11)) q55 :); have q57 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q22) _ q56 :); (Tropic.Lin.finish q11 q14 false q7 true (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q11 q14 6 q7 15 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.spot (Nat.pow 15 11)))) q57 0
     (@Tropic.checked q11 q14 _ 15 rfl rfl) q32 :) :); have q60 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q32 :); have q61 := (Tropic.Mag.plus _ _ _ _ q49 _ (@Tropic.Mag.plus q11 q14 _ _
     (@Tropic.Mag.weak q11 q14 _ q19 q9 _ (Tropic.spot_intro q11 q14 0 q9 15 rfl rfl) q8 _ (Tropic.spot_intro q11 q14 2 q8 15 rfl rfl) q18 q30 (@Tropic.Mag.twoMark q11 _)) _ (@Tropic.Mag.weak q11 q14 _ q19 q7 _
     (Tropic.spot_intro q11 q14 6 q7 15 rfl rfl) _ _ (@Tropic.spot_intro q11 q14 11 _ 15 rfl rfl) (Classical.byContradiction q59) q32 (@Tropic.Mag.twoMark q11 _))) :); have q62 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q34 _ q36) _ q61 :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 q14 11 _ 15 rfl rfl) _ _ (Tropic.spot_intro q11 q14 4 q12 15 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
     (@cargo z R r I x f h)) q60 _ q62 (@Tropic.checked q11 q14 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :); have q65 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q14 2 q8 15 rfl rfl) q64 :);
     have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Lin.ofGood _ _ false q9 false _ _ q15 rfl) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) q65 :);
     (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q17 _ q66) 0 (@Tropic.checked q11 q14 _ 15 rfl rfl) q30 :)
   exact Classical.byContradiction q68)

variable [Spectrum.WAPI] (g : Provisions z.p)
include g

open Params

set_option maxHeartbeats 4000000 in
lemma weight_lock (h : z.Laden x f) (hp : z.cfg.Has p)
    {X : z.cfg.Land p I} (hX : z.cfg.sea ≤ X) :
    (z.lock x f X).dim.val =ₐ[z.G.v] z.strings * z.cfg.vol z.cfg.sea (X ⊓ z.cfg.earth) := by
  have t := z.weight_flood h hp
  rw [← z.cfg.vol_add link_rect (le_inf hX Land.sea_earth) inf_le_right,
      z.cfg.vol_inf,mul_add] at t
  have e : 2*z.bar * (8 * (z.strings * z.cfg.multiple I / z.n)) =ₐ[z.G.v] 0 := by
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q3 := 2 * Playhouse.bar z.toPlayhouse
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
     let q5 := strings z * multiple (cfg z) I / hnatCast (Playhouse.n z.toPlayhouse)
     let q6 := 8 * q5
     let q7 := q3 * q6
     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
     let q10 := (Playhouse.high z.toPlayhouse).toSettings
     let q11 := Scale.v q10.h
     let q12 := Scale.v q10.G
     let q13 := Tropic.Step.one q9
     have q14 := @Iff.mp _ (¬Tropic.Cmp q9 q11 q12 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.on_G _)))
     have q15 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
     have q16 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 300000000) (Q 400000000) q13) (@Iff.refl _) (Q_gap q15)
     have q17 := Tropic.Step.cmp_link q9 q11 (Q 400000000) q13 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q16)
     let q18 := Tropic.Step.cost q9 (Scale.v (G z))
     let q19 : (Hy ℝ) := hnatCast q10.T
     let q20 := q7 - 0
     let q21 := Q 700000000
     let q22 := q10.bar
     let q23 := Tropic.Step.cost q9 (Scale.v (EjS 50))
     let q24 : (Tropic.Basis q9) := { base := 55, env := Tropic.fork q9 16 (Tropic.fork q9 7 (Tropic.fork q9 3 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q18) fun h => q13) (Tropic.fork q9 2 (fun h => q12) fun h =>
                                        Tropic.Step.cost q9 q12)) (Tropic.fork q9 5 (Tropic.fork q9 4 (fun h => q19 ^ 4) fun h => hnatCast (Playhouse.n z.toPlayhouse)) (Tropic.fork q9 6 (fun h => strings z) fun h => multiple (cfg z) I)))
                                        (Tropic.fork q9 11 (Tropic.fork q9 9 (Tropic.fork q9 8 (fun h => strings z * multiple (cfg z) I) fun h => Tropic.Op.inv q9 (hnatCast (Playhouse.n z.toPlayhouse))) (Tropic.fork q9 10 (fun h => q5)
                                        fun h => q3)) (Tropic.fork q9 13 (Tropic.fork q9 12 (fun h => q6) fun h => q7) (Tropic.fork q9 14 (fun h => q20) (Tropic.fork q9 15 (fun h => Tropic.Step.cost q9 (Scale.v StageSize.R)) fun h =>
                                        Scale.v StageSize.R))))) (Tropic.fork q9 24 (Tropic.fork q9 20 (Tropic.fork q9 18 (Tropic.fork q9 17 (fun h => q19) fun h => q21) (Tropic.fork q9 19 (fun h => q22) fun h => q11)) (Tropic.fork q9 22
       (Tropic.fork q9 21 (fun h => Tropic.Step.cost q9 q11) fun h => q23) (Tropic.fork q9 23 (fun h => Scale.v (EjS 50)) fun h => Scale.v (G z)))) (Tropic.fork q9 28 (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h => Q 510000001) fun h =>
       Tropic.Step.cost q9 (Q 510000001)) (Tropic.fork q9 27 (fun h => Tropic.Op.sub q9 q12 (Scale.v (EjS 50))) fun h => 2)) (Tropic.fork q9 30 (Tropic.fork q9 29 (fun h => Tropic.Op.sub q9 2 (Scale.v (G z))) fun h => Tropic.Step.zero q9)
       (Tropic.fork q9 31 (fun h => Tropic.Op.sub q9 q13 (strings z)) (Tropic.fork q9 32 (fun h => Tropic.Op.sub q9 q22 (Scale.v StageSize.R)) fun h => Tropic.Op.sub q9 q19 q21))))) }
     have q25 := Tropic.spot_intro q9 q24 3 (Tropic.Step.cost q9 q12) 55 rfl rfl
     let q26 := Tropic.Mag.join q9 (Tropic.Mag.join q9 q11 q12) (Scale.v StageSize.R)
     have q27 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q26)
     have q28 := Tropic.Mag.marked _ _ _ _ _ q25 (Tropic.Mag.rightMark _ _ _ _ q27)
     let q29 := Tropic.Step.two q9
     have q30 := @Iff.mp _ (¬Tropic.Cmp q9 q29 q12 q13) (@Iff.refl _) (@And.left _ _ (@Settings.on_sharp q10))
     have q31 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q9 q24 2 q12 55 rfl rfl) _ _ q25 (Tropic.Step.cost_lb q9 q12) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q9 q26)
     have q32 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _ (@Tropic.spot_intro q9 _ 1 q13 55 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q28 _ q31)
     have q33 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 55 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 55 rfl rfl) q14 q17 _ q32 (@Tropic.checked q9 q24 _ 55 rfl rfl)
     have q34 := Tropic.spot_intro q9 q24 5 (hnatCast (Playhouse.n z.toPlayhouse)) 55 rfl rfl
     have q36 := @Iff.mp _ (¬Tropic.Cmp q9 q12 q19 q13) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q10))
     have q38 := fun (q35 : (Tropic.Good q9 false false (q19 ^ 4) :)) => have q37 := (@Iff.mp (Tropic.Good q9 false false (q19 ^ 4) :) (Tropic.Good q9 false false q19) (@Tropic.Step.pow_zero_link q9 q19 _ 3 rfl) q35 :);
       (Tropic.Step.cmp_z _ _ _ _ q36 q37 :)
     have q39 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl)
     have q40 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q39) 3
     have q41 := Tropic.spot_intro q9 q24 6 (strings z) 55 rfl rfl
     have q42 := Tropic.spot_intro q9 q24 7 (multiple (cfg z) I) 55 rfl rfl
     have q43 := Tropic.spot_intro q9 q24 8 (strings z * multiple (cfg z) I) 55 rfl rfl
     have q46 := Tropic.Op.scaleMul q9 8 q5 q6 1 8 rfl (Tropic.Op.castRow q9 8)
     have q47 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q24 12 q6 55 rfl rfl) _ _ (Tropic.spot_intro q9 q24 10 q5 55 rfl rfl) _ _ q46
     have q48 := Tropic.Lin.ofZero _ _ false q6 _ (Tropic.Lin.rzNeg _ _ _ q47)
     have q53 := Tropic.Lin.ofZero _ _ false q20 _ (@Tropic.Lin.rzNeg q9 q24 _ (@Tropic.Lin.radd q9 q24 q20 _ (Tropic.spot_intro q9 q24 14 q20 55 rfl rfl) _ _ (@Tropic.spot_intro q9 q24 30 _ 55 rfl rfl) q7 _
       (@Tropic.spot_intro q9 q24 13 q7 55 rfl rfl) (@Tropic.Op.subRow q9 q7 _)))
     have q54 := Tropic.spot_intro q9 q24 30 (Tropic.Step.zero q9) 55 rfl rfl
     have q55 := Tropic.Lin.ofGood _ _ false q20 false _ _ q54 rfl
     have q71 := @Iff.mp _ (¬Tropic.Cmp q9 q12 (hnatCast (Playhouse.n z.toPlayhouse)) (q19 ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q10))
     have q72 := Tropic.Mag.ofInv _ _ _ _ q34 _ _ (@Tropic.spot_intro q9 q24 9 _ 55 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q71)
     have q73 := Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q72)
     have q75 := Tropic.Mag.ofUnit _ _ q26 _ (Tropic.Mag.negUnit _ _ _ q39)
     let q77 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Q 510000001) (Ej 50)) (Scale.v StageSize.R)) q11) q12
     have q78 := Tropic.Mag.ofUnit _ _ q77 _ (Tropic.Mag.negUnit _ _ _ q72)
     have q81 := Tropic.Mag.ofUnit _ _ q77 _ (Tropic.Mag.negUnit _ _ _ q39)
     have q82 := Tropic.spot_intro q9 q24 24 (Scale.v (G z)) 55 rfl rfl
     have q85 := fun (q83 : Tropic.Good q9 false false q18) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q83)
     have q88 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzPlus q9 q24 _ (@Tropic.Lin.rscale q9 q24 _ _ (@Tropic.spot_intro q9 q24 28 _ 55 rfl rfl) q13 _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) 1 2 (@Tropic.Op.castRow q9 2)) _
       (@Tropic.Lin.radd q9 q24 _ _ (@Tropic.spot_intro q9 q24 29 _ 55 rfl rfl) _ _ q82 _ _ (@Tropic.spot_intro q9 q24 28 _ 55 rfl rfl) (@Tropic.Op.subRow q9 _ _)))
     have q89 := Tropic.spot_intro q9 q24 29 (Tropic.Op.sub q9 2 (Scale.v (G z))) 55 rfl rfl
     have q90 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 2 (Scale.v (G z)))) (Tropic.Op.leSub q9 2 (Scale.v (G z))) (Scale.two_le (View.level z.v))
     have q93 := fun (q87 : ¬Tropic.Promo q9 true q13 (Scale.v (G z))) => have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 24))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q82 q87) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 55 29))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q89 q90) :); (Tropic.Lin.finish q9 q24 true q13 true (Tropic.Pack.spot (Nat.pow 55 1)) (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) (Tropic.Pack.plus
                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                              (Tropic.Pack.spot (Nat.pow 55 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 29)) (Tropic.Pack.spot (Nat.pow 55 24)))
                                                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 28))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 24))) (Tropic.Pack.swap
                                                                                              (Tropic.Pack.spot (Nat.pow 55 29))))) (Tropic.Lin.plus _ _ _ _ _ q88 _ q91) 1 (@Tropic.checked q9 q24 _ 55 rfl rfl) (Tropic.Step.pos_one q9) :)
     have q94 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q93)
     have q95 := Tropic.spot_intro q9 q24 23 (Scale.v (EjS 50)) 55 rfl rfl
     have q97 := Tropic.Mag.ofUnit _ _ q29 _ (Tropic.Mag.negUnit _ _ _ q39)
     have q100 := fun (q98 : Tropic.Good q9 false false q23) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q98)
     have q106 := Tropic.Lin.ofGood _ _ false q12 true _ _ (@Tropic.spot_intro q9 q24 27 _ 55 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q12 _) rfl)
     have q110 := fun (q105 : ¬Tropic.Cmp q9 q29 q12 (Scale.v (EjS 50))) => have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 23))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q95 q105) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 55 27))) q106 :); have q108 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q24 _ q12 _ (@Tropic.Lin.radd q9 q24 _ _ (@Tropic.spot_intro q9 q24 27 _ 55 rfl rfl) _ _ q95 q12 _
       (Tropic.spot_intro q9 q24 2 q12 55 rfl rfl) (@Tropic.Op.subRow q9 q12 _))) _ q107 :); (Tropic.Lin.finish q9 q24 false q12 true (Tropic.Pack.spot (Nat.pow 55 2)) (Tropic.spot_intro q9 q24 2 q12 55 rfl rfl) (Tropic.Pack.plus
                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 27)) (Tropic.Pack.spot (Nat.pow 55 23))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 55 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 23))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                (Nat.pow 55 27))))) q108 0 (@Tropic.checked q9 q24 _ 55 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q30) :)
     have q111 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q110) (Tropic.Step.cmp_z _ _ _ _ q30)
     have q112 := Tropic.Mag.weak _ _ _ q29 _ _ q95 _ _ (Tropic.spot_intro q9 q24 22 q23 55 rfl rfl) (Tropic.Step.cost_lb q9 (Scale.v (EjS 50))) q111 (Tropic.Mag.rootMark q9 q29)
     have q113 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q24 2 q12 55 rfl rfl) _ _ q95 (Classical.byContradiction q110) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.rootMark q9 q29)
     have q116 := fun (q96 : Tropic.Cmp q9 q29 q23 q13) => have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q24 22 q23 55 rfl rfl) _ _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) q96 q100 (Tropic.Mag.rootMark q9 q29) :);
       have q102 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q24 22 q23 55 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q97 _ q101) (@Tropic.checked q9 q24 _ 55 rfl rfl) :); have q103 := (Tropic.Mag.marked _ _ _ _ _
       (Tropic.spot_intro q9 q24 22 q23 55 rfl rfl) q102 :); have q104 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q29 _ q39) _ q103 :); have q114 := (Tropic.Mag.plus _ _ _ _ q104 _ (Tropic.Mag.plus _ _ _ _ q112 _ q113) :);
       have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) _ _ (Tropic.spot_intro q9 q24 2 q12 55 rfl rfl) q30 q17 _ q114 (@Tropic.checked q9 q24 _ 55 rfl rfl) :); (Tropic.Mag.finish _ _ q115 :)
     have q117 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q9 q24 22 q23 55 rfl rfl) _ _ q95 (Tropic.Step.cost_ub _ _ q116) q100 (Tropic.Mag.twoMark q9 q77)
     have q118 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q77 _ q11 (@Tropic.Mag.leftMark q9 q77 _ q12 (@Tropic.Mag.rootMark q9 q77)))
     have q119 := Tropic.Mag.weak _ _ _ _ _ _ q95 _ _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q111 (Tropic.Mag.rightMark _ _ _ _ q118)
     have q120 := Tropic.Mag.plus _ _ _ _ q81 _ (Tropic.Mag.plus _ _ _ _ q117 _ q119)
     have q121 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q24 22 q23 55 rfl rfl) _ q120 (@Tropic.checked q9 q24 _ 55 rfl rfl)
     have q122 := Tropic.Mag.weak _ _ _ _ _ _ q82 _ _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) (And.right (View.range z.v)) (Tropic.Step.cmp_link _ q29 _ _ q94 q17) q121
     have q128 := Tropic.spot_intro q9 q24 31 (Tropic.Op.sub q9 q13 (strings z)) 55 rfl rfl
     have q129 := @Iff.mp (1 ≤ strings z) (Tropic.Good q9 true true (Tropic.Op.sub q9 q13 (strings z))) (Tropic.Op.leSub q9 q13 (strings z)) (@And.left _ _ (@strings_spec z))
     have q133 := fun (q127 : ¬Tropic.Promo q9 true q13 (strings z)) => have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q41 q127) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 55 31))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q128 q129) :); have q131 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q24 _ q13 _ (@Tropic.Lin.radd q9 q24 _ _
       (@Tropic.spot_intro q9 q24 31 _ 55 rfl rfl) _ _ q41 q13 _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) (@Tropic.Op.subRow q9 q13 _))) _ q130 :);
       (Tropic.Lin.finish q9 q24 true q13 true (Tropic.Pack.spot (Nat.pow 55 1)) (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 31)) (Tropic.Pack.spot
          (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 31))))) q131 0
          (@Tropic.checked q9 q24 _ 55 rfl rfl) (Tropic.Step.pos_one q9) :)
     have q134 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q133)
     have q140 := Tropic.spot_intro q9 q24 15 (Tropic.Step.cost q9 (Scale.v StageSize.R)) 55 rfl rfl
     have q141 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q77 _ q11 (@Tropic.Mag.leftMark q9 q77 _ q12 (@Tropic.Mag.rootMark q9 q77)))
     have q144 := Tropic.spot_intro q9 q24 16 (Scale.v StageSize.R) 55 rfl rfl
     have q146 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q22 _) (@And.left _ _ (@Playhouse.facts _)))
     have q147 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q9 q24 32 _ 55 rfl rfl) q146
     have q150 := And.left (@And.right _ _ (@And.right _ _ (@Settings.gaps q10)))
     have q151 := @Iff.mp (0 < q22) (¬Tropic.Good q9 true true q22) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q22) q150
     have q153 := fun (q145 : ¬Tropic.Promo q9 true q22 (Scale.v StageSize.R)) => have q148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q144 q145) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 55 32))) q147 :); have q149 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q24 _ q22 _ (@Tropic.Lin.radd q9 q24 _ _ (@Tropic.spot_intro q9 q24 32 _ 55 rfl rfl) _ _ q144 q22 _
       (Tropic.spot_intro q9 q24 19 q22 55 rfl rfl) (@Tropic.Op.subRow q9 q22 _))) _ q148 :); (Tropic.Lin.finish q9 q24 true q22 true (Tropic.Pack.spot (Nat.pow 55 19)) (Tropic.spot_intro q9 q24 19 q22 55 rfl rfl) (Tropic.Pack.plus
                                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 32)) (Tropic.Pack.spot (Nat.pow 55 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 55 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                 (Nat.pow 55 32))))) q149 0 (@Tropic.checked q9 q24 _ 55 rfl rfl) q151 :)
     have q154 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q153)
     have q155 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q10.u) q22 q13) (@Iff.refl _) (@And.right _ _ (@Settings.on_u q10))
     have q156 := Tropic.Step.cmp_link _ q29 _ _ q154 (Tropic.Step.cmp_z _ _ _ _ q155)
     have q157 := Tropic.Mag.weak _ _ _ q29 _ _ q144 _ _ q140 (Tropic.Step.cost_lb q9 (Scale.v StageSize.R)) q156 (Tropic.Mag.twoMark q9 q77)
     have q158 := Tropic.Mag.ofUnit _ _ q77 _ (@Tropic.Mag.negUnit q9 q24 _ (@Tropic.Mag.ofPow q9 q24 q19 _ (@Tropic.spot_intro q9 q24 17 q19 55 rfl rfl) _ _ (@Tropic.spot_intro q9 q24 4 _ 55 rfl rfl) 4 rfl
       (@Tropic.Step.cmp_z q9 q12 q19 q13 q36)))
     have q159 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
     have q160 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 510000001) q21 q13) (@Iff.refl _) (Q_gap q159)
     have q161 := Tropic.Mag.strong _ _ q77 _ _ _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) _ _ (Tropic.spot_intro q9 q24 18 q21 55 rfl rfl) q160 q17
     have q162 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q9 q24 q77 q12 _ _ (@Tropic.spot_intro q9 q24 4 _ 55 rfl rfl) _ _ q34 q71 q38) _ (Tropic.Mag.times _ _ _ _ q161 3)
     have q163 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q157 _ q158) _ q162
     have q165 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q9 q24 _ (@Tropic.Lin.radd q9 q24 _ _ (@Tropic.spot_intro q9 q24 33 _ 55 rfl rfl) q21 _ (Tropic.spot_intro q9 q24 18 q21 55 rfl rfl) q19 _
       (Tropic.spot_intro q9 q24 17 q19 55 rfl rfl) (@Tropic.Op.subRow q9 q19 q21)))
     have q167 := Tropic.spot_intro q9 q24 33 (Tropic.Op.sub q9 q19 q21) 55 rfl rfl
     have q168 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q19 q21) (@QN_cast _))
     have q171 := fun (q164 : ¬Tropic.Cmp q9 q29 q21 q19) => have q166 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q24 17 q19 55 rfl rfl) q164 :); have q169 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 55 17))) q166 (Tropic.Pack.spot (Nat.pow 55 33)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q167 q168) :);
       (Tropic.Lin.finish q9 q24 true q21 true (Tropic.Pack.spot (Nat.pow 55 18)) (Tropic.spot_intro q9 q24 18 q21 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 33))
          (Tropic.Pack.spot (Nat.pow 55 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 17))) (Tropic.Pack.spot (Nat.pow 55 33))))
          (Tropic.Lin.plus _ _ _ _ _ q165 _ q169) 0 (@Tropic.checked q9 q24 _ 55 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 _ q21) (@And.left _ _ (@Q_large _))) :)
     have q172 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q24 18 q21 55 rfl rfl) _ _ (Tropic.spot_intro q9 q24 17 q19 55 rfl rfl) (Classical.byContradiction q171) (Tropic.Step.cmp_z _ _ _ _ q160) (Tropic.Mag.twoMark q9 q77)
     have q173 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q9 q24 19 q22 55 rfl rfl) _ _ q144 q154 (Tropic.Step.cmp_z _ _ _ _ q155) (Tropic.Mag.twoMark q9 q77)
     have q174 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q172 4) _ q173
     have q178 := Tropic.Op.scaleMul q9 2 q22 q3 1 2 rfl (Tropic.Op.castRow q9 2)
     have q179 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q24 11 q3 55 rfl rfl) _ _ (Tropic.spot_intro q9 q24 19 q22 55 rfl rfl) _ _ q178
     have q180 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzNeg _ _ _ q179)
     have q185 := fun (q183 : ¬Tropic.Promo q9 true q22 q3) => Tropic.Lin.finish q9 q24 true q22 true (Tropic.Pack.spot (Nat.pow 55 19)) (Tropic.spot_intro q9 q24 19 q22 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
       (Tropic.Pack.spot (Nat.pow 55 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 19)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 11)))) (@Tropic.Lin.plus q9 q24 _ q22 _
       (@Tropic.Lin.ofZero q9 q24 _ q22 _ q179) _ (@Tropic.Lin.ofNotPromo q9 q24 q22 _ q3 _ (Tropic.spot_intro q9 q24 11 q3 55 rfl rfl) q183)) 1 (@Tropic.checked q9 q24 _ 55 rfl rfl) q151
     have q186 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q185)
     have q188 := fun (q177 : ¬Tropic.Cmp q9 q29 q3 q22) => have q181 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q24 19 q22 55 rfl rfl) q177 :); have q182 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 55 19))) q181 2 :); (Tropic.Lin.finish q9 q24 true q3 true (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.spot_intro q9 q24 11 q3 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 19)) 2)))) (Tropic.Pack.times (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 55 19))) 2)) (Tropic.Lin.plus _ _ _ _ _ q180 _ q182) 0 (@Tropic.checked q9 q24 _ 55 rfl rfl) q186 :)
     have q189 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q185)
     have q190 := Tropic.Step.cmp_link _ q29 _ _ q189 (Tropic.Step.cmp_z _ _ _ _ q155)
     have q191 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q24 11 q3 55 rfl rfl) _ _ (Tropic.spot_intro q9 q24 19 q22 55 rfl rfl) (Classical.byContradiction q188) q190 (Tropic.Mag.twoMark q9 q77)
     have q195 := Tropic.checked q9 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 1)) 3) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 6)) (Tropic.Pack.spot (Nat.pow 55 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 8))))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 5)) (Tropic.Pack.spot (Nat.pow 55 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 8)) (Tropic.Pack.spot (Nat.pow 55 9))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 55 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 11)) (Tropic.Pack.spot (Nat.pow 55 12))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 55 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 1)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 55 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 7)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 15))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 55 17)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 4)))) (Tropic.Pack.times
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 1)))) 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 17))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 18)))) 4) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 55 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 12)))) (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 55 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 11)))))))))) 55 rfl rfl
     have q197 := Tropic.spot_intro q9 q24 25 (Q 510000001) 55 rfl rfl
     have q198 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 50) (Q 510000001) q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
     have q199 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q24 26 _ 55 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q118)
     have q200 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
     have q201 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 510000000) (Q 510000001) q13) (@Iff.refl _) (Q_gap q200)
     have q202 := Tropic.Mag.weak _ _ _ q29 _ _ q197 _ _ (@Tropic.spot_intro q9 q24 26 _ 55 rfl rfl) (Tropic.Step.cost_lb q9 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q201) (Tropic.Mag.twoMark q9 q77)
     have q203 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q77 _ q39) _ (Tropic.Mag.plus _ _ _ _ q199 _ q202)
     have q204 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) _ _ q197 q198 q17 _ q203 (@Tropic.checked q9 q24 _ 55 rfl rfl)
     have q205 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q24 21 _ 55 rfl rfl) (@Tropic.Mag.rightMark q9 q77 _ q11 (@Tropic.Mag.leftMark q9 q77 _ q12 (@Tropic.Mag.rootMark q9 q77)))
     have q206 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v StageSize.R) q11 q13) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q10))
     have q207 := Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q9 q24 20 q11 55 rfl rfl) _ _ (@Tropic.spot_intro q9 q24 21 _ 55 rfl rfl) (Tropic.Step.cost_lb q9 q11) (Tropic.Step.cmp_z _ _ _ _ q206) (Tropic.Mag.twoMark q9 q77)
     have q208 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q77 _ q39) _ (Tropic.Mag.plus _ _ _ _ q205 _ q207)
     have q209 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) _ _ (Tropic.spot_intro q9 q24 20 q11 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q10))) q17 _ q208
       (@Tropic.checked q9 q24 _ 55 rfl rfl)
     have q211 := Tropic.Mag.marked _ _ _ _ _ q25 (@Tropic.Mag.rightMark q9 q77 _ q12 (@Tropic.Mag.rootMark q9 q77))
     have q212 := Tropic.Mag.plus _ _ _ _ q211 _ (@Tropic.Mag.weak q9 q24 q77 q29 q12 _ (Tropic.spot_intro q9 q24 2 q12 55 rfl rfl) _ _ q25 (Tropic.Step.cost_lb q9 q12) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q9 q77))
     have q213 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q77 _ q39) _ q212
     have q214 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) _ _ (Tropic.spot_intro q9 q24 2 q12 55 rfl rfl) q14 q17 _ q213 (@Tropic.checked q9 q24 _ 55 rfl rfl)
     have q215 := Tropic.Mag.strong _ _ q77 _ _ _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) _ _ (Tropic.spot_intro q9 q24 18 q21 55 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q17
     have q216 := Tropic.Mag.plus _ _ _ _ q158 _ (Tropic.Mag.times _ _ _ _ q215 4)
     have q217 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q24 q77 _ (Tropic.Mag.marked _ _ _ _ _ q140 q141) _ q157) _ q216
     have q229 := Tropic.Mag.ofUnit _ _ q26 _ (@Tropic.Mag.negUnit q9 q24 _ (@Tropic.Mag.ofPow q9 q24 q19 _ (Tropic.spot_intro q9 q24 17 q19 55 rfl rfl) _ _ (@Tropic.spot_intro q9 q24 4 _ 55 rfl rfl) 4 rfl
       (@Tropic.Step.cmp_z q9 q12 q19 q13 q36)))
     have q230 := Tropic.Mag.plus _ _ _ _ q229 _ (@Tropic.Mag.times q9 q24 q26 _ (@Tropic.Mag.strong q9 q24 q26 _ q13 _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) q21 _ (Tropic.spot_intro q9 q24 18 q21 55 rfl rfl) q160 q17) 4)
     have q231 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q24 q26 _ (@Tropic.Mag.marked q9 q24 q26 _ _ q140 (@Tropic.Mag.rightMark q9 q26 _ _ (Tropic.Mag.rootMark q9 q26))) _ (@Tropic.Mag.weak q9 q24 q26 q29 _ _ q144 _ _ q140
       (Tropic.Step.cost_lb q9 (Scale.v StageSize.R)) q156 (Tropic.Mag.twoMark q9 q26))) _ q230
     have q235 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q26 _ q39) _ (@Tropic.Mag.plus q9 q24 q26 _ (@Tropic.Mag.marked q9 q24 q26 q11 _ (@Tropic.spot_intro q9 q24 21 _ 55 rfl rfl) (@Tropic.Mag.leftMark q9 q26 q11 q12 q27)) _
       (@Tropic.Mag.weak q9 q24 q26 q29 q11 _ (Tropic.spot_intro q9 q24 20 q11 55 rfl rfl) _ _ (@Tropic.spot_intro q9 q24 21 _ 55 rfl rfl) (Tropic.Step.cost_lb q9 q11) (Tropic.Step.cmp_z _ _ _ _ q206) (Tropic.Mag.twoMark q9 q26)))
     have q236 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) _ _ (Tropic.spot_intro q9 q24 20 q11 55 rfl rfl) q206 q17 _ q235 (@Tropic.checked q9 q24 _ 55 rfl rfl)
     have q238 := fun (q1 : ¬AlmostEq (Scale.v (G z)) q7 0) => have q59 := (fun (q58 : ¬Tropic.Cmp q9 (Scale.v (G z)) q13 q20) => q1 (@Iff.mpr _ _ (@Iff.refl _) q58) :); have q60 := (Tropic.Step.cmp_link _ _ _ _
       (Classical.byContradiction q59) q17 :); have q62 := (fun (q52 : ¬Tropic.Cmp q9 q29 q20 q7) => have q56 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q24 13 q7 55 rfl rfl) q52 :);
       have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 55 30)) q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))) q56 :); (Tropic.Lin.finish q9 q24 false q20 true (Tropic.Pack.spot (Nat.pow 55 14))
       (Tropic.spot_intro q9 q24 14 q20 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 14)) (Tropic.Pack.spot (Nat.pow 55 30))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 55 13))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 55 30)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 13))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q57) 0 (@Tropic.checked q9 q24 _ 55 rfl rfl) q60 :) :);
       have q64 := (fun (q51 : Tropic.Good q9 false false q6) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q62) q60 (Tropic.Step.prod_right q9 q3 q6 q7 rfl q51) :); have q66 := (fun (q45 : ¬Tropic.Cmp q9 q29 q6 q5) =>
       have q49 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q24 10 q5 55 rfl rfl) q45 :); have q50 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))) q49 8 :);
       (Tropic.Lin.finish q9 q24 false q6 true (Tropic.Pack.spot (Nat.pow 55 12)) (Tropic.spot_intro q9 q24 12 q6 55 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 12)) 1)
       (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 55 10)) 8)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 55 10))) 8)) (Tropic.Lin.plus _ _ _ _ _ q48 _ q50) 0
       (@Tropic.checked q9 q24 _ 55 rfl rfl) q64 :) :); have q68 := (fun (q44 : Tropic.Good q9 false false (strings z * multiple (cfg z) I)) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q64
       (@Tropic.Step.prod_left q9 _ _ q5 (@Tropic.Op.divRow q9 _ _) q44) :); have q69 := (Tropic.Mag.ofMul _ _ _ _ q41 _ _ q42 _ _ q43 rfl q68 :); have q70 := (Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.ofUnit _ _ q26 _ q69) :);
       have q74 := (Tropic.Mag.plus _ _ _ _ q73 _ (@Tropic.Mag.ofUnit q9 q24 q26 _ (@Tropic.Mag.ofMul q9 q24 _ _ q43 _ _ (@Tropic.spot_intro q9 q24 9 _ 55 rfl rfl) q5 _ (Tropic.spot_intro q9 q24 10 q5 55 rfl rfl) (@Tropic.Op.divRow q9 _ _)
       (@Tropic.Step.cmp_link q9 q29 q6 q5 (Classical.byContradiction q66) q64))) :); have q79 := (Tropic.Mag.ofUnit _ _ q77 _ (@Tropic.Mag.ofMul q9 q24 _ _ q43 _ _ (@Tropic.spot_intro q9 q24 9 _ 55 rfl rfl) q5 _
       (Tropic.spot_intro q9 q24 10 q5 55 rfl rfl) (@Tropic.Op.divRow q9 _ _) (@Tropic.Step.cmp_link q9 q29 q6 q5 (Classical.byContradiction q66) q64)) :); have q80 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q24 _ _
       (@Tropic.Mag.times q9 q24 _ _ (@Tropic.Mag.ofUnit q9 q24 _ _ q39) 3) _ (@Tropic.Mag.ofUnit q9 q24 _ _ q69)) _ (Tropic.Mag.plus _ _ _ _ q78 _ q79) :); have q138 := (fun (q136 : Tropic.Good q9 false false (multiple (cfg z) I)) =>
       Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q66) q64 (@Tropic.Step.prod_left q9 _ _ q5 (@Tropic.Op.divRow q9 _ _) (@Tropic.Step.prod_right q9 _ _ _ rfl q136)) :); have q175 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q9 q24 14 q20 55 rfl rfl) _ _ (Tropic.spot_intro q9 q24 13 q7 55 rfl rfl) (Classical.byContradiction q62) q60 (Tropic.Mag.twoMark q9 q77) :); have q176 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q9 q24 12 q6 55 rfl rfl) _ _ (Tropic.spot_intro q9 q24 10 q5 55 rfl rfl) (Classical.byContradiction q66) q64 (Tropic.Mag.twoMark q9 q77) :); have q192 := (Tropic.Mag.plus _ _ _ _ q175 _
       (Tropic.Mag.plus _ _ _ _ q176 _ q191) :); have q193 := (Tropic.Mag.plus _ _ _ _ q163 _ (Tropic.Mag.plus _ _ _ _ q174 _ q192) :); have q218 := (Tropic.Mag.plus _ _ _ _ q217 _ (Tropic.Mag.plus _ _ _ _ q174 _ q192) :); have q222 := (fun
       (q76 : ¬Tropic.Cmp q9 q29 q18 q13) => have q86 := (Tropic.Mag.weak _ _ _ q29 _ _ (Tropic.spot_intro q9 q24 0 q18 55 rfl rfl) _ _ q82 (Tropic.Step.cost_ub _ _ q76) q85 (Tropic.Mag.twoMark q9 q77) :);
       have q123 := (Tropic.Mag.plus _ _ _ _ q81 _ (Tropic.Mag.plus _ _ _ _ q86 _ q122) :); have q124 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q24 0 q18 55 rfl rfl) _ q123 (@Tropic.checked q9 q24 _ 55 rfl rfl) :);
       have q125 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) _ _ (Tropic.spot_intro q9 q24 14 q20 55 rfl rfl) (Classical.byContradiction q59) q17 q124 :); have q126 := (Tropic.Mag.plus _ _ _ _
       (@Tropic.Mag.ofUnit q9 q24 q77 _ (@Tropic.Mag.ofMul q9 q24 q3 _ (@Tropic.spot_intro q9 q24 11 q3 55 rfl rfl) q6 _ (Tropic.spot_intro q9 q24 12 q6 55 rfl rfl) q7 _ (Tropic.spot_intro q9 q24 13 q7 55 rfl rfl) rfl
       (@Tropic.Step.cmp_link q9 q29 q20 q7 (Classical.byContradiction q62) q60))) _ q125 :); have q135 := (Tropic.Mag.weak _ _ _ _ _ _ q41 _ _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) (And.right (@And.right _ _ (@strings_spec z)))
       (Tropic.Step.cmp_link _ q29 _ _ q134 q17) q124 :); have q139 := (Tropic.Mag.weak _ _ _ _ _ _ q42 _ _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) (Laden.mass h) q138 q124 :); have q142 := (Tropic.Mag.plus _ _ _ _ q139 _
       (Tropic.Mag.marked _ _ _ _ _ q140 q141) :); have q143 := (Tropic.Mag.plus _ _ _ _ q126 _ (Tropic.Mag.plus _ _ _ _ q135 _ q142) :); have q194 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q80 _ q143) _ q193 :);
       have q196 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) _ _ (Tropic.spot_intro q9 q24 18 q21 55 rfl rfl) q160 q17 _ q194 q195 :); have q210 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q196 q204) q209 :); have q219 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q24 q77 _ q80 _ (@Tropic.Mag.plus q9 q24 q77 _ q126 _ (@Tropic.Mag.plus q9 q24 q77 _ q135 _ q139))) _ q218 :);
       have q220 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 q24 4 _ 55 rfl rfl) _ _ q34 q71 q38 _ q219 (@Tropic.checked q9 q24 _ 55 rfl rfl) :); have q221 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q210 q214) q220 :); (Tropic.Mag.finish _ _ q221 :) :); have q223 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q24 0 q18 55 rfl rfl) _ _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl)
       (Classical.byContradiction q222) q85 (Tropic.Mag.twoMark q9 q26) :); have q224 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q9 q24 0 q18 55 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q75 _ q223)
       (@Tropic.checked q9 q24 _ 55 rfl rfl) :); have q225 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) _ _ (Tropic.spot_intro q9 q24 14 q20 55 rfl rfl) (Classical.byContradiction q59) q17 q224 :);
       have q226 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q24 q26 _ (@Tropic.Mag.ofMul q9 q24 q3 _ (@Tropic.spot_intro q9 q24 11 q3 55 rfl rfl) q6 _ (Tropic.spot_intro q9 q24 12 q6 55 rfl rfl) q7 _
       (Tropic.spot_intro q9 q24 13 q7 55 rfl rfl) rfl (@Tropic.Step.cmp_link q9 q29 q20 q7 (Classical.byContradiction q62) q60))) _ q225 :); have q227 := (Tropic.Mag.plus _ _ _ _ q226 _ (@Tropic.Mag.plus q9 q24 q26 _
       (@Tropic.Mag.weak q9 q24 q26 _ _ _ q41 q13 _ (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) (And.right (@And.right _ _ (@strings_spec z))) (Tropic.Step.cmp_link _ q29 _ _ q134 q17) q224) _ (@Tropic.Mag.weak q9 q24 q26 _ _ _ q42 q13 _
       (Tropic.spot_intro q9 q24 1 q13 55 rfl rfl) (Laden.mass h) q138 q224)) :); have q228 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q70 _ q74) _ q227 :); have q232 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q24 q26 _
       (@Tropic.Mag.times q9 q24 q26 _ (@Tropic.Mag.weak q9 q24 q26 q29 q21 _ (Tropic.spot_intro q9 q24 18 q21 55 rfl rfl) q19 _ (Tropic.spot_intro q9 q24 17 q19 55 rfl rfl) (Classical.byContradiction q171) (Tropic.Step.cmp_z _ _ _ _ q160)
       (Tropic.Mag.twoMark q9 q26)) 4) _ (@Tropic.Mag.weak q9 q24 q26 q29 q22 _ (Tropic.spot_intro q9 q24 19 q22 55 rfl rfl) _ _ q144 q154 (Tropic.Step.cmp_z _ _ _ _ q155) (Tropic.Mag.twoMark q9 q26))) _ (@Tropic.Mag.plus q9 q24 q26 _
       (@Tropic.Mag.weak q9 q24 q26 q29 q20 _ (Tropic.spot_intro q9 q24 14 q20 55 rfl rfl) q7 _ (Tropic.spot_intro q9 q24 13 q7 55 rfl rfl) (Classical.byContradiction q62) q60 (Tropic.Mag.twoMark q9 q26)) _ (@Tropic.Mag.plus q9 q24 q26 _
       (@Tropic.Mag.weak q9 q24 q26 q29 q6 _ (Tropic.spot_intro q9 q24 12 q6 55 rfl rfl) q5 _ (Tropic.spot_intro q9 q24 10 q5 55 rfl rfl) (Classical.byContradiction q66) q64 (Tropic.Mag.twoMark q9 q26)) _
       (@Tropic.Mag.weak q9 q24 q26 q29 q3 _ (Tropic.spot_intro q9 q24 11 q3 55 rfl rfl) q22 _ (Tropic.spot_intro q9 q24 19 q22 55 rfl rfl) (Classical.byContradiction q188) q190 (Tropic.Mag.twoMark q9 q26)))) :);
       have q233 := (Tropic.Mag.plus _ _ _ _ q228 _ (Tropic.Mag.plus _ _ _ _ q231 _ q232) :); have q234 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q9 q24 4 _ 55 rfl rfl) _ _ q34 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
       (@Settings.bounds q10))) q38 _ q233 (@Tropic.checked q9 q24 _ 55 rfl rfl) :); have q237 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q33 q234) q236 :); (Tropic.Mag.finish _ _ q237 :)
     exact Classical.byContradiction q238)
  have r : 0 ≤ z.rangeLog z.master := by (set_option backward.isDefEq.respectTransparency false in
                                          rename_i qi1 _
                                          let q2 := z.toPlayhouse
                                          have q3 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
                                          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                          let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                          have q6 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 300000000) (Q 400000000) (Tropic.Step.one q5)) (@Iff.refl _) (Q_gap q3)
                                          have q7 := Tropic.Step.cmp_link q5 (Scale.v (Playhouse.high q2).h) (Q 400000000) (Tropic.Step.one q5) (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                          let q8 := Ej 75
                                          let q9 := Ej 0
                                          let q10 := Q 510000000
                                          let q11 := Ej 55
                                          let q12 := Tropic.Op.sub q5 q9 q8
                                          let q13 := Playhouse.master q2 - Playhouse.fold q2
                                          let q14 := Playhouse.bar q2 ^ 2
                                          let q15 := (Playhouse.fader q2)⁻¹
                                          let q16 : (Tropic.Basis q5) := { base := 113, env := Tropic.fork q5 9 (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Step.one q5) fun h => q8) (Tropic.fork q5 2 (fun h =>
                                                                             Tropic.Step.cost q5 q9) (Tropic.fork q5 3 (fun h => q9) fun h => q10))) (Tropic.fork q5 6 (Tropic.fork q5 5 (fun h => Ej 50) fun h => Tropic.Step.cost q5 (Ej 50))
                                                                             (Tropic.fork q5 7 (fun h => q11) (Tropic.fork q5 8 (fun h => Tropic.Step.cost q5 q11) fun h => Tropic.Op.sub q5 q9 q10)))) (Tropic.fork q5 14 (Tropic.fork q5 11
                                            (Tropic.fork q5 10 (fun h => q12) fun h => Tropic.Op.sub q5 (Playhouse.fader q2) q8) (Tropic.fork q5 12 (fun h => Playhouse.fader q2) (Tropic.fork q5 13 (fun h => q13) fun h =>
                                            Playhouse.fold q2))) (Tropic.fork q5 16 (Tropic.fork q5 15 (fun h => q14) fun h => Tropic.Op.sub q5 (Playhouse.fold q2) (q15 ^ 10)) (Tropic.fork q5 17 (fun h => q15 ^ 10) (Tropic.fork q5 18
                                            (fun h => (Playhouse.high q2).bar) fun h => q15)))) }
                                          have q17 := Tropic.spot_intro q5 q16 2 (Tropic.Step.cost q5 q9) 113 rfl rfl
                                          have q18 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q11 q9) (Ej 50))
                                          have q19 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18)
                                          have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ (@Tropic.spot_intro q5 _ 0 _ 113 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q17 q19)
                                          have q22 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 9 _ 113 rfl rfl) q10 _
                                            (Tropic.spot_intro q5 q16 4 q10 113 rfl rfl) q9 _ (Tropic.spot_intro q5 q16 3 q9 113 rfl rfl) (@Tropic.Op.subRow q5 q9 q10)))
                                          have q24 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q9 q10)) (Tropic.Op.eqSub q5 q9 q10) (And.left (And.right (Ej_trigger 50)))
                                          have q25 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q5 q16 9 _ 113 rfl rfl) (Tropic.Step.of_zero _ _ false q24)
                                          have q28 := fun (q21 : ¬Tropic.Promo q5 true q10 q9) => have q23 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 3 q9 113 rfl rfl) q21 :); have q26 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3))) q23 (Tropic.Pack.spot (Nat.pow 113 9)) q25 :);
                                            (Tropic.Lin.finish q5 q16 true q10 true (Tropic.Pack.spot (Nat.pow 113 4)) (Tropic.spot_intro q5 q16 4 q10 113 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.spot (Nat.pow 113 9)) (Tropic.Pack.spot (Nat.pow 113 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 113 3))) (Tropic.Pack.spot (Nat.pow 113 9)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q26) 0 (@Tropic.checked q5 q16 _ 113 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q10) (@And.left _ _
                                            (@Q_large _))) :)
                                          have q29 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q28)
                                          have q30 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
                                          have q31 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 400000000) q10 (Tropic.Step.one q5)) (@Iff.refl _) (Q_gap q30)
                                          let q32 := Tropic.Step.two q5
                                          have q33 := Tropic.Step.cmp_link _ q32 _ _ q29 (Tropic.Step.cmp_z _ _ _ _ q31)
                                          have q34 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Tropic.Mag.join q5 q11 q9) (Ej 50))
                                          have q35 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q5 q16 3 q9 113 rfl rfl) _ _ q17 (Tropic.Step.cost_lb q5 q9) q33 q34
                                          have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 q12 _ (@Tropic.spot_intro q5 q16 10 q12 113 rfl rfl) q8 _ (Tropic.spot_intro q5 q16 1 q8 113 rfl rfl) q9 _
                                            (Tropic.spot_intro q5 q16 3 q9 113 rfl rfl) (@Tropic.Op.subRow q5 q9 q8))) _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 9 _ 113 rfl rfl) q10 _
                                            (Tropic.spot_intro q5 q16 4 q10 113 rfl rfl) q9 _ (Tropic.spot_intro q5 q16 3 q9 113 rfl rfl) (@Tropic.Op.subRow q5 q9 q10))
                                          have q39 := Tropic.spot_intro q5 q16 0 (Tropic.Step.one q5) 113 rfl rfl
                                          have q40 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.ofOne _ _ _ q39)
                                          have q41 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (Playhouse.high q2).u) (Playhouse.high q2).bar (Tropic.Step.one q5)) (@Iff.refl _) (@And.right _ _ (@Settings.on_u _))
                                          have q42 := Tropic.Mag.ofPow _ _ _ _ (@Tropic.spot_intro q5 q16 18 _ 113 rfl rfl) _ _ (Tropic.spot_intro q5 q16 15 q14 113 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q41)
                                          have q43 := Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q42)
                                          have q44 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q40 12) _ q43
                                          have q45 := Tropic.spot_intro q5 q16 12 (Playhouse.fader q2) 113 rfl rfl
                                          have q47 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q16 10 q12 113 rfl rfl) _ _ (Tropic.spot_intro q5 q16 1 q8 113 rfl rfl) _ _ (Tropic.spot_intro q5 q16 3 q9 113 rfl rfl)
                                            (Tropic.Op.subRow q5 q9 q8)
                                          have q48 := Tropic.Lin.rzPlus _ _ _ q47 _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 9 _ 113 rfl rfl) q10 _ (Tropic.spot_intro q5 q16 4 q10 113 rfl rfl) q9 _
                                            (Tropic.spot_intro q5 q16 3 q9 113 rfl rfl) (@Tropic.Op.subRow q5 q9 q10)))
                                          have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q16 _ (@Tropic.Lin.radd q5 q16 _ _ (@Tropic.spot_intro q5 q16 11 _ 113 rfl rfl) q8 _ (Tropic.spot_intro q5 q16 1 q8 113 rfl rfl) _ _ q45
                                            (@Tropic.Op.subRow q5 _ q8))) _ q48
                                          have q51 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q8) (@And.left _ _ (@Playhouse.weather q2 qi1)))
                                          have q52 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q5 q16 11 _ 113 rfl rfl) q51
                                          let q54 := Tropic.Step.zero q5
                                          have q56 := fun (q53 : ¬Tropic.Good q5 true false q10) => @Iff.mp (0 < q10) (¬Tropic.Good q5 true true q10) (Tropic.Op.ltNot q5 q54 q10) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q53)
                                          have q57 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q5 q16 4 q10 113 rfl rfl) (Classical.byContradiction q56)
                                          have q58 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 4)) q57 (Tropic.Pack.spot (Nat.pow 113 9)) (@Tropic.Lin.ofGood q5 q16 _ q12 _ _ _ (@Tropic.spot_intro q5 q16 9 _ 113 rfl rfl)
                                            (Tropic.Step.of_zero _ _ false q24))
                                          have q59 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 113 11)) q52 _ q58
                                          have q61 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 55) 75 rfl)
                                          have q62 := @Iff.mp _ (¬Tropic.Cmp q5 q11 q8 (Tropic.Step.one q5)) (@Iff.refl _) q61
                                          have q79 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q16 q11 _ (@Tropic.Mag.strong q5 q16 q11 _ _ _ q39 _ _ (@Tropic.spot_intro q5 q16 18 _ 113 rfl rfl) q41 q7) 2) _
                                            (@Tropic.Mag.times q5 q16 q11 _ (@Tropic.Mag.strong q5 q16 q11 q11 _ _ q39 q8 _ (Tropic.spot_intro q5 q16 1 q8 113 rfl rfl) q62 q7) 9)
                                          have q81 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzPlus q5 q16 _ (@Tropic.Lin.radd q5 q16 q13 _ (@Tropic.spot_intro q5 q16 13 q13 113 rfl rfl) _ _
                                            (@Tropic.spot_intro q5 q16 14 _ 113 rfl rfl) q14 _ (Tropic.spot_intro q5 q16 15 q14 113 rfl rfl) (@Tropic.Op.subRow q5 q14 _)) _ (@Tropic.Lin.radd q5 q16 _ _
                                            (@Tropic.spot_intro q5 q16 16 _ 113 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 17 _ 113 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 14 _ 113 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                                          let q84 : (Hy ℝ) := hnatCast (Playhouse.n q2)
                                          have q86 := fun (q83 : ¬Tropic.Good q5 true false q84) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast (Playhouse.high q2).n) 0) (¬Tropic.Good q5 true true q84) (Tropic.Op.ltNot q5 q54 q84) (@And.left _ _
                                            (@Settings.on_n _)) (Tropic.Step.sign_cover _ _ q83)
                                          have q91 := And.left (@And.right _ _ (@And.right _ _ (@Playhouse.weather q2 qi1)))
                                          have q92 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Playhouse.fold q2) (q15 ^ 10)) :) (@Tropic.Op.eqSub q5 _ _) q91
                                          have q93 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q5 q16 16 _ 113 rfl rfl) (Tropic.Step.of_zero _ _ true q92)
                                          have q98 := fun (q96 : Tropic.Good q5 true true q14) => Tropic.Step.cmp_z _ _ _ _ q41 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q14 1 rfl) (@Tropic.Step.sign_zero q5 q14
                                            (@Tropic.Step.pow_even q5 _ q14 1 rfl) q96))
                                          have q103 := fun (q101 : Tropic.Good q5 false false q14) => Tropic.Step.cmp_z _ _ _ _ q41 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 _ q14 1 rfl) q101)
                                          have q108 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 0)) 12) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 18)) 2) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 113 15)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 12)) (Tropic.Pack.spot (Nat.pow 113 19)))) 10)
                                            (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 113 19)) 10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 0)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 1))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 0)))) 9)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 113 1)))) 10) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 10)))) 10) (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 113 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 15))))))))) 113 rfl rfl
                                          have q114 := Tropic.spot_intro q5 q16 9 (Tropic.Op.sub q5 q9 q10) 113 rfl rfl
                                          have q115 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q114 (Tropic.Step.of_zero _ _ true q24)
                                          have q118 := @Iff.mp _ (Tropic.Good q5 true true q12) (Tropic.Op.leSub q5 q9 q8) (@And.left _ _ (@Ej_trigger _))
                                          have q119 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q5 q16 10 q12 113 rfl rfl) q118
                                          have q120 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 10))) q119 (Tropic.Pack.spot (Nat.pow 113 9)) q25
                                          have q124 := fun (q117 : ¬Tropic.Promo q5 true q10 q8) => have q121 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q16 1 q8 113 rfl rfl) q117 :); have q122 := (Tropic.Lin.plus _ _ _ _ _
                                            (@Tropic.Lin.ofZero q5 q16 _ q10 _ q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 1))) q121 :);
                                            (Tropic.Lin.finish q5 q16 true q10 true (Tropic.Pack.spot (Nat.pow 113 4)) (Tropic.spot_intro q5 q16 4 q10 113 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 10)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 9)) (Tropic.Pack.spot (Nat.pow 113 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                               (Nat.pow 113 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 10))) (Tropic.Pack.spot (Nat.pow 113 9)))) (Tropic.Lin.plus _ _ _ _ _ q122 _ q120) 0
                                               (@Tropic.checked q5 q16 _ 113 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q5 q54 q10) (@And.left _ _ (@Q_large _))) :)
                                          have q125 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q124)
                                          have q131 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 113 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 113 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 113 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 4)))))))) 113 rfl rfl
                                          have q133 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                          have q134 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (Ej 50) (Tropic.Step.one q5)) (@Iff.refl _) q133
                                          have q135 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q5 q16 5 (Ej 50) 113 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 6 _ 113 rfl rfl) (Tropic.Step.cost_lb q5 (Ej 50))
                                            (Tropic.Step.cmp_z _ _ _ _ q134) q34
                                          have q136 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ _ _ (@Tropic.spot_intro q5 q16 6 _ 113 rfl rfl) (@Tropic.Mag.rightMark q5 _ _ _ q18)) _ q135
                                          have q137 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ (Tropic.Mag.ofOne _ _ _ q39)) _ q136
                                          have q138 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 113 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 113 5))))))) 113 rfl rfl
                                          have q139 := Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q5 q16 5 (Ej 50) 113 rfl rfl) q134 q7 _ q137 q138
                                          have q140 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 50) 55 rfl)
                                          have q141 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 50) q11 (Tropic.Step.one q5)) (@Iff.refl _) q140
                                          have q142 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q5 q16 7 q11 113 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 8 _ 113 rfl rfl) (Tropic.Step.cost_lb q5 q11)
                                            (Tropic.Step.cmp_z _ _ _ _ q141) q34
                                          have q143 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q16 _ q11 _ (@Tropic.spot_intro q5 q16 8 _ 113 rfl rfl) (@Tropic.Mag.leftMark q5 _ q11 q9 (Tropic.Mag.leftMark _ _ _ _ q18))) _ q142
                                          have q144 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q16 _ _ (Tropic.Mag.ofOne _ _ _ q39)) _ q143
                                          have q145 := Tropic.checked q5 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 113 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 113 7))))))) 113 rfl rfl
                                          have q146 := Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _ (Tropic.spot_intro q5 q16 7 q11 113 rfl rfl) q141 q7 _ q144 q145
                                          have q148 := fun (q1 : ¬0 ≤ rangeLog z (Playhouse.master q2)) => have q88 := (fun (q82 : Tropic.Good q5 true false q13) => have q87 := (Tropic.Step.prod_sign q5 q84 q13 (q84 * q13) rfl false false
                                            (Classical.byContradiction q86) q82 :); (q1 q87 :) :); have q89 := (Tropic.Lin.ofGood _ _ true q14 true _ _ (Tropic.spot_intro q5 q16 13 q13 113 rfl rfl) (Tropic.Step.sign_cover _ _ q88) :);
                                            have q90 := (Tropic.Lin.plus _ _ _ _ _ q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 13))) q89 :); have q100 := (fun (q80 : (¬Tropic.Cmp q5 q32 q14 (q15 ^ 10) :)) =>
                                            have q94 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q5 q16 17 _ 113 rfl rfl) q80 :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 113 17))) q94 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 16))) q93 :); (Tropic.Lin.finish q5 q16 true q14 true (Tropic.Pack.spot (Nat.pow 113 15))
                                            (Tropic.spot_intro q5 q16 15 q14 113 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 13)) (Tropic.Pack.spot
                                            (Nat.pow 113 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 16)) (Tropic.Pack.spot (Nat.pow 113 17)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 14))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 13)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 17)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 16))))) (Tropic.Lin.plus _ _ _ _ _ q90 _ q95) 0 (@Tropic.checked q5 q16 _ 113 rfl rfl) q98 :) :); have q104 := (Tropic.Mag.weak _ _ _ _ _ _
                                            (Tropic.spot_intro q5 q16 15 q14 113 rfl rfl) _ _ (@Tropic.spot_intro q5 q16 17 _ 113 rfl rfl) (Classical.byContradiction q100) q103 (Tropic.Mag.twoMark q5 q11) :); have q110 := (fun
                                            (q38 : Tropic.Cmp q5 q32 q8 q12) => have q65 := (fun (q60 : Tropic.Good q5 true false q12) => have q63 := (Tropic.Step.sign_zero _ _ q60 (@Iff.mp _ _ (@Tropic.Op.leSub q5 q9 q8) (@And.left _ _
                                            (@Ej_trigger _))) :); (Tropic.Step.cmp_link _ _ _ _ q38 (Tropic.Step.cmp_z _ _ _ _ q62) q63 :) :); have q67 := (fun (q46 : ¬Tropic.Promo q5 true q12 (Playhouse.fader q2)) =>
                                            have q50 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q49) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 12))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q45 q46) :);
                                            (Tropic.Lin.finish q5 q16 true q12 false (Tropic.Pack.spot (Nat.pow 113 10)) (Tropic.spot_intro q5 q16 10 q12 113 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 11)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 12))))) (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 10)) (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3)))) (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 9)) (Tropic.Pack.spot (Nat.pow 113 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3))))))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 113 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 11)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 4)) (Tropic.Pack.spot (Nat.pow 113 9)))))
                                            (Tropic.Lin.plus _ _ _ _ _ q50 _ q59) 0 (@Tropic.checked q5 q16 _ 113 rfl rfl) q65 :) :); have q68 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q67) :);
                                            have q69 := (Tropic.Step.cmp_link _ _ _ _ q38 (Tropic.Step.cmp_z _ _ _ _ q62) :); have q70 := (Tropic.Mag.ofInv _ _ _ _ q45 _ _ (Tropic.spot_intro q5 q16 19 q15 113 rfl rfl) rfl
                                            (Tropic.Step.cmp_link _ q32 _ _ q68 q69) :); have q71 := (Tropic.Mag.ofUnit _ _ q11 _ (Tropic.Mag.negUnit _ _ _ q70) :); have q74 := (fun (q72 : Tropic.Good q5 false false q15) =>
                                            Tropic.Step.cmp_link _ q32 _ _ q68 q69 (@Iff.mp _ _ (@Tropic.Step.inv_good q5 _ q15 rfl _ _) q72) :); have q75 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q16 19 q15 113 rfl rfl) _ _
                                            (@Tropic.spot_intro q5 q16 17 _ 113 rfl rfl) _ rfl q74 :); have q76 := (Tropic.Mag.times _ _ _ _ q71 10 :); have q77 := (Tropic.Mag.ofUnit _ _ q11 _ q75 :);
                                            have q78 := (Tropic.Mag.plus _ _ _ _ q44 _ (Tropic.Mag.plus _ _ _ _ q76 _ q77) :); have q105 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q16 q11 _ (@Tropic.Mag.weak q5 q16 q11 q32 q12 _
                                            (Tropic.spot_intro q5 q16 10 q12 113 rfl rfl) _ _ q45 q68 q69 (@Tropic.Mag.twoMark q5 q11)) 10) _ q104 :); have q106 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q5 q16 q11 _
                                            (@Tropic.Mag.weak q5 q16 q11 q32 q8 _ (Tropic.spot_intro q5 q16 1 q8 113 rfl rfl) q12 _ (Tropic.spot_intro q5 q16 10 q12 113 rfl rfl) q38 (Tropic.Step.cmp_z _ _ _ _ q62)
                                            (@Tropic.Mag.twoMark q5 q11)) 10) _ q105 :); have q107 := (Tropic.Mag.plus _ _ _ _ q78 _ (Tropic.Mag.plus _ _ _ _ q79 _ q106) :); have q109 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _
                                            (Tropic.spot_intro q5 q16 1 q8 113 rfl rfl) q62 q7 _ q107 q108 :); (Tropic.Mag.finish _ _ q109 :) :); have q111 := (Tropic.Lin.ofSmall _ _ true _ false _ _
                                            (Tropic.spot_intro q5 q16 10 q12 113 rfl rfl) q110 :); have q112 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q37) (Tropic.Pack.spot (Nat.pow 113 10)) q111 :); have q127 := (fun
                                            (q36 : ¬Tropic.Cmp q5 q32 q8 q10) => have q113 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q16 4 q10 113 rfl rfl) q36 :); have q116 := (Tropic.Lin.plus _ _ _ _
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 4))) q113 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 9))) q115 :); (Tropic.Lin.finish q5 q16 true q8 true (Tropic.Pack.spot (Nat.pow 113 1))
                                            (Tropic.spot_intro q5 q16 1 q8 113 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 10))
                                            (Tropic.Pack.spot (Nat.pow 113 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 113 9)) (Tropic.Pack.spot
                                            (Nat.pow 113 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 3))))) (Tropic.Pack.spot (Nat.pow 113 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 4)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 113 9))))) (Tropic.Lin.plus _ _ _ _ _ q112 _ q116) 0 (@Tropic.checked q5 q16 _ 113 rfl rfl) q125 :) :); have q128 := (Tropic.Mag.weak _ _ _ _ _ _
                                            (Tropic.spot_intro q5 q16 1 q8 113 rfl rfl) _ _ (Tropic.spot_intro q5 q16 4 q10 113 rfl rfl) (Classical.byContradiction q127) (Tropic.Step.cmp_z _ _ _ _ q62) q34 :);
                                            have q129 := (Tropic.Mag.plus _ _ _ _ q128 _ (@Tropic.Mag.weak q5 q16 _ q32 q10 _ (Tropic.spot_intro q5 q16 4 q10 113 rfl rfl) q9 _ (Tropic.spot_intro q5 q16 3 q9 113 rfl rfl) q29
                                            (Tropic.Step.cmp_z _ _ _ _ q31) q34) :); have q130 := (Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q35 _ q129) :); have q132 := (Tropic.Mag.forceOut _ _ _ _ _ _ q39 _ _
                                            (Tropic.spot_intro q5 q16 1 q8 113 rfl rfl) q62 q7 _ q130 q131 :); have q147 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q132 q139) q146 :); (Tropic.Mag.finish _ _ q147 :)
                                          exact Classical.byContradiction q148)
  have price (Y : z.cfg.Land p I) :
      ((z.flood p x).dim - (z.lock x f Y).dim).val =ₐ[z.G.v]
        z.meter p x (z.siren f Y) :=
    z.muted_meter hp h.toCued (z.valid_siren ..)
  have b := price z.cfg.sea
  rw [z.lock_sea h hp,Zone.dim_bot,sub_zero] at b
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4 qi5
   let q2 := strings z * vol (cfg z) (sea (cfg z)) (X ⊓ earth (cfg z))
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := meter z p x (siren z f X)
   let q7 := strings z * vol (cfg z) X (earth (cfg z))
   have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 6)
   let q10 := strings z * multiple (cfg z) I / hnatCast (Playhouse.n z.toPlayhouse)
   let q11 := 2 * Playhouse.bar z.toPlayhouse * (8 * q10)
   let q12 := Tropic.Op.sub q5 q6 (q7 + q11)
   let q13 := 2 * Playhouse.bar z.toPlayhouse * ((rangeLog z (Playhouse.master z.toPlayhouse) + 8) * q10 - heard z x (Knobs.id R))
   let q14 := Tropic.Step.one q5
   let q15 := Scale.R.val (Zone.dim (lock z x f X)) - q2
   let q16 := Scale.R.val (Zone.dim (flood z p x)) - (strings z * vol (cfg z) (sea (cfg z)) (X ⊓ earth (cfg z)) + q7)
   let q17 := q11 - 0
   let q18 := Scale.R.val (Zone.dim (flood z p x) - Zone.dim (lock z x f X)) - q6
   let q19 := @Tropic.Basis.mk q5 (nat_lit 39) (@Tropic.fork q5 (nat_lit 10) (Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q13 - 0) fun h => q14) (Tropic.fork q5 2 (fun h => q15) (Tropic.fork q5 3 (fun h => q12) fun h =>
     q2))) (Tropic.fork q5 7 (Tropic.fork q5 5 (fun h => q7) (Tropic.fork q5 6 (fun h => strings z * vol (cfg z) (sea (cfg z)) (X ⊓ earth (cfg z)) + q7) fun h => q16)) (Tropic.fork q5 8 (fun h => Scale.R.val (Zone.dim (flood z p x)))
     (Tropic.fork q5 9 (fun h => q17) fun h => Tropic.Step.zero q5)))) (@Tropic.fork q5 (nat_lit 16) (@Tropic.fork q5 (nat_lit 13) (@Tropic.fork q5 (nat_lit 11) (fun h => q11) (@Tropic.fork q5 (nat_lit 12) (fun (x44 : ℕ) => @HSub.hSub
     (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (Zone.dim (flood z p x))) (@meter z R qi1 p x (@siren z R qi1 I _ _ p f (sea (cfg z))))) (fun (x44 : ℕ) => @meter z R qi1 p x (@siren z R qi1 I _ _ p f
     (sea (cfg z)))))) (Tropic.fork q5 14 (fun h => q13) (Tropic.fork q5 15 (fun h => q7 + q11) fun h => q6))) (@Tropic.fork q5 (nat_lit 19) (@Tropic.fork q5 (nat_lit 17) (fun h => q6 + q2) (@Tropic.fork q5 (nat_lit 18) (fun h =>
     q6 + q2 + q13) (fun (x44 : ℕ) => @Tropic.Op.sub q5 (@meter z R qi1 p x (@siren z R qi1 I _ _ p f (sea (cfg z)))) (q6 + q2 + q13)))) (Tropic.fork q5 20 (fun h => Scale.R.val (Zone.dim (lock z x f X))) (Tropic.fork q5 21 (fun h =>
     Scale.R.val (Zone.dim (flood z p x)) - Scale.R.val (Zone.dim (lock z x f X))) fun h => q18)))))
   have q20 := Tropic.spot_intro q5 q19 6 (strings z * vol (cfg z) (sea (cfg z)) (X ⊓ earth (cfg z)) + q7) 39 rfl rfl
   have q21 := @Eq.refl (Hy ℝ) (strings z * vol (cfg z) (sea (cfg z)) (X ⊓ earth (cfg z)) + q7)
   have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q19 4 q2 39 rfl rfl) _ _ (Tropic.spot_intro q5 q19 5 q7 39 rfl rfl) _ _ q20 q21
   have q23 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q19 q16 _ (@Tropic.spot_intro q5 q19 7 q16 39 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q5 q19 8 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ _))
   have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q23
   have q25 := Tropic.spot_intro q5 q19 10 (Tropic.Step.zero q5) 39 rfl rfl
   have q26 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q19 9 q17 39 rfl rfl) _ _ q25 _ _ (Tropic.spot_intro q5 q19 11 q11 39 rfl rfl) (Tropic.Op.subRow q5 q11 (Tropic.Step.zero q5))
   have q27 := Tropic.Lin.rzPlus _ _ _ q26 _ (@Tropic.Lin.rzPlus q5 q19 _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 12 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 13 _ 39 rfl rfl) _ _
     (@Tropic.spot_intro q5 q19 8 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 0 _ 39 rfl rfl) _ _ q25 q13 _ (@Tropic.spot_intro q5 q19 14 q13 39 rfl rfl) (@Tropic.Op.subRow q5 q13 _)))
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q19 q6 _ (@Tropic.spot_intro q5 q19 16 q6 39 rfl rfl) q2 _ (Tropic.spot_intro q5 q19 4 q2 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 17 _ 39 rfl rfl) rfl) _
     (@Tropic.Lin.rzPlus q5 q19 _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 17 _ 39 rfl rfl) q13 _ (@Tropic.spot_intro q5 q19 14 q13 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 18 _ 39 rfl rfl) rfl) _
     (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 19 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 18 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 13 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q5 q19 _ (@Tropic.Lin.radd q5 q19 q7 _ (Tropic.spot_intro q5 q19 5 q7 39 rfl rfl) q11 _ (Tropic.spot_intro q5 q19 11 q11 39 rfl rfl) _ _
     (@Tropic.spot_intro q5 q19 15 _ 39 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q19 q12 _ (@Tropic.spot_intro q5 q19 3 q12 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 15 _ 39 rfl rfl) q6 _ (@Tropic.spot_intro q5 q19 16 q6 39 rfl rfl)
     (@Tropic.Op.subRow q5 q6 _))) _ q28
   have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q27) _ q29
   have q31 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) (Tropic.Step.zero q5))
   have q32 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q25 q31) 2
   let q35 := Tropic.Step.two q5
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 q15 _ (Tropic.spot_intro q5 q19 2 q15 39 rfl rfl) q2 _ (Tropic.spot_intro q5 q19 4 q2 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 20 _ 39 rfl rfl)
     (@Tropic.Op.subRow q5 _ q2))) _ q22
   have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzPlus q5 q19 _ (@Tropic.Lin.radd q5 q19 q16 _ (Tropic.spot_intro q5 q19 7 q16 39 rfl rfl) _ _ q20 _ _ (@Tropic.spot_intro q5 q19 8 _ 39 rfl rfl) (@Tropic.Op.subRow q5 _ _)) _
     (@Tropic.Lin.rzNeg q5 q19 _ q26))
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 _ _ (@Tropic.spot_intro q5 q19 21 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 20 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 8 _ 39 rfl rfl)
     (@Tropic.Op.subRow q5 _ _))) _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 q18 _ (@Tropic.spot_intro q5 q19 22 q18 39 rfl rfl) q6 _ (@Tropic.spot_intro q5 q19 16 q6 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 21 _ 39 rfl rfl)
     (@Tropic.Op.subRow q5 _ q6)))
   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 q7 _ (Tropic.spot_intro q5 q19 5 q7 39 rfl rfl) q11 _ (Tropic.spot_intro q5 q19 11 q11 39 rfl rfl) _ _
     (@Tropic.spot_intro q5 q19 15 _ 39 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q5 q19 _ (@Tropic.Lin.radd q5 q19 q12 _ (@Tropic.spot_intro q5 q19 3 q12 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 15 _ 39 rfl rfl) q6 _
     (@Tropic.spot_intro q5 q19 16 q6 39 rfl rfl) (@Tropic.Op.subRow q5 q6 _)))
   have q40 := Tropic.Lin.rzPlus _ _ _ q37 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q39)
   have q41 := Tropic.Lin.ofGood _ _ false q15 false _ _ q25 rfl
   have q45 := @Nat.le_of_ble_eq_true (Nat.succ 200000000) 300000000 rfl
   have q46 := @Iff.mp _ (¬Tropic.Cmp q5 (Q 200000000) (Q 300000000) q14) (@Iff.refl _) (Q_gap q45)
   have q47 := Tropic.Step.cmp_link q5 (Scale.v (Playhouse.high z.toPlayhouse).r) (Q 300000000) q14 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q46)
   have q59 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (G z)) q14 q18) (@Iff.refl _) (price X)
   have q89 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (meter z p x (siren z (p := p) f (sea (cfg z)))) (q6 + q2 + q13))) (@Tropic.Op.leSub q5 _ _) (@And.right _ _ (@lock_meter z R qi1 I qi2 qi3 p x f _ qi5 g r
     (@Laden.focus z R qi1 I x f h) hp X hX))
   have q90 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q5 q19 19 _ 39 rfl rfl) q89
   have q94 := @Iff.mp _ (Tropic.Good q5 true true q12) (@Tropic.Op.leSub q5 q6 _) (@And.left _ _ (@lock_meter z R qi1 I qi2 qi3 p x f _ qi5 g r (@Laden.focus z R qi1 I x f h) hp X hX))
   have q101 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v (G z)) q14 (q13 - 0)) (@Iff.refl _) (@lower_err _ _ _ _ _ _ qi4 h)
   have q102 := Tropic.checked q5 q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 3))))))) 39 rfl rfl
   have q104 := fun (q1 : ¬AlmostEq (Scale.v (G z)) (Scale.R.val (Zone.dim (lock z x f X))) q2) => have q44 := (fun (q43 : ¬Tropic.Cmp q5 (Scale.v (G z)) q14 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q43) :);
     have q48 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) q47 :); have q50 := (fun (q42 : Tropic.Cmp q5 q35 q15 q16) => have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 7 q16 39 rfl rfl) _ _
     (Tropic.spot_intro q5 q19 1 q14 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) t) (Tropic.Step.cmp_link _ _ _ _ q42 q48) _ (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.weak q5 q19 _ _ q14 _ (Tropic.spot_intro q5 q19 1 q14 39 rfl rfl) q15 _
     (Tropic.spot_intro q5 q19 2 q15 39 rfl rfl) (Classical.byContradiction q44) q47 (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q19 _ q35 q15 _ (Tropic.spot_intro q5 q19 2 q15 39 rfl rfl) q16 _
     (Tropic.spot_intro q5 q19 7 q16 39 rfl rfl) q42 q48 (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q19 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q49 :) :); have q51 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q5 q19 7 q16 39 rfl rfl) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 10)) q41 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))) q51 :); have q53 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ false q15 _ q40) _ q52 :); have q56 := (fun (q54 : Tropic.Cmp q5 q35 q15 q17) => have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 9 q17 39 rfl rfl) _ _
     (Tropic.spot_intro q5 q19 1 q14 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) (Tropic.Step.cmp_link _ _ _ _ q54 q48) _ (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.weak q5 q19 _ _ q14 _ (Tropic.spot_intro q5 q19 1 q14 39 rfl rfl) q15 _
     (Tropic.spot_intro q5 q19 2 q15 39 rfl rfl) (Classical.byContradiction q44) q47 (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q19 _ q35 q15 _ (Tropic.spot_intro q5 q19 2 q15 39 rfl rfl) q17 _
     (Tropic.spot_intro q5 q19 9 q17 39 rfl rfl) q54 q48 (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q19 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q55 :) :); have q57 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q5 q19 9 q17 39 rfl rfl) q56 :); have q61 := (fun (q58 : Tropic.Cmp q5 q35 q15 q18) => have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 22 q18 39 rfl rfl) _ _
     (Tropic.spot_intro q5 q19 1 q14 39 rfl rfl) q59 (Tropic.Step.cmp_link _ _ _ _ q58 q48) _ (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.weak q5 q19 _ _ q14 _ (Tropic.spot_intro q5 q19 1 q14 39 rfl rfl) q15 _
     (Tropic.spot_intro q5 q19 2 q15 39 rfl rfl) (Classical.byContradiction q44) q47 (@Tropic.Mag.rootMark q5 _)) _ (@Tropic.Mag.weak q5 q19 _ q35 q15 _ (Tropic.spot_intro q5 q19 2 q15 39 rfl rfl) q18 _
     (Tropic.spot_intro q5 q19 22 q18 39 rfl rfl) q58 q48 (@Tropic.Mag.twoMark q5 _))) (@Tropic.checked q5 q19 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q60 :) :); have q62 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q5 q19 22 q18 39 rfl rfl) q61 :); have q67 := (fun (q34 : ¬Tropic.Cmp q5 q35 q15 q12) => have q63 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q19 3 q12 39 rfl rfl) q34 :);
     have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 22)) q62 (Tropic.Pack.spot (Nat.pow 39 3)) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 9)) q57 _ q64 :);
     (Tropic.Lin.finish q5 q19 false q15 true (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.spot_intro q5 q19 2 q15 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4))
     (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 21)) (Tropic.Pack.spot (Nat.pow 39 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 22)) (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 21)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 15)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 22)) (Tropic.Pack.spot (Nat.pow 39 3))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q65) 0 (@Tropic.checked q5 q19 _ 39 rfl rfl) q48 :) :); have q68 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q67) q48 :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q19 1 q14 39 rfl rfl) _ _ (Tropic.spot_intro q5 q19 2 q15 39 rfl rfl) (Classical.byContradiction q44) q47 (Tropic.Mag.rootMark q5
     (Scale.v (G z))) :); have q73 := (fun (q33 : Tropic.Promo q5 false q12 q16) => have q69 := (Tropic.Step.cmp_link _ q35 _ _ (Tropic.Step.promo_cmp _ _ _ _ q33) q68 :); have q71 := (Tropic.Mag.plus _ _ _ _ q70 _
     (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.weak q5 q19 _ q35 q15 _ (Tropic.spot_intro q5 q19 2 q15 39 rfl rfl) q12 _ (Tropic.spot_intro q5 q19 3 q12 39 rfl rfl) (Classical.byContradiction q67) q48 (@Tropic.Mag.twoMark q5 _)) _
     (@Tropic.Mag.weak q5 q19 _ q35 q12 _ (Tropic.spot_intro q5 q19 3 q12 39 rfl rfl) q16 _ (Tropic.spot_intro q5 q19 7 q16 39 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q33) q68 (@Tropic.Mag.twoMark q5 _))) :);
     have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 7 q16 39 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q14 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) t) q69 _ q71 (@Tropic.checked q5 q19 _ 39 rfl rfl) :);
     (Tropic.Mag.finish _ _ q72 :) :); have q74 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 7 q16 39 rfl rfl) q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.spot (Nat.pow 39 7)) q74 :);
     have q76 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q30) _ q75 :); have q81 := (fun (q77 : Tropic.Promo q5 true q12 q17) => have q78 := (Tropic.Step.cmp_link _ q35 _ _ (Tropic.Step.promo_cmp _ _ _ _ q77) q68 :);
     have q79 := (Tropic.Mag.plus _ _ _ _ q70 _ (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.weak q5 q19 _ q35 q15 _ (Tropic.spot_intro q5 q19 2 q15 39 rfl rfl) q12 _ (Tropic.spot_intro q5 q19 3 q12 39 rfl rfl)
     (Classical.byContradiction q67) q48 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q19 _ q35 q12 _ (Tropic.spot_intro q5 q19 3 q12 39 rfl rfl) q17 _ (Tropic.spot_intro q5 q19 9 q17 39 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q77) q68 (@Tropic.Mag.twoMark q5 _))) :); have q80 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q19 9 q17 39 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q14 39 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) e) q78 _ q79 (@Tropic.checked q5 q19 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q80 :) :); have q82 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q19 9 q17 39 rfl rfl) q81 :); have q86 := (fun
     (q83 : Tropic.Promo q5 true q12 (Scale.R.val (Zone.dim (flood z p x)) - meter z p x (siren z (p := p) f (sea (cfg z))))) => have q84 := (Tropic.Mag.plus _ _ _ _ q70 _ (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.weak q5 q19 _ q35 q15 _
     (Tropic.spot_intro q5 q19 2 q15 39 rfl rfl) q12 _ (Tropic.spot_intro q5 q19 3 q12 39 rfl rfl) (Classical.byContradiction q67) q48 (@Tropic.Mag.twoMark q5 _)) _ (@Tropic.Mag.weak q5 q19 _ q35 q12 _
     (Tropic.spot_intro q5 q19 3 q12 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 12 _ 39 rfl rfl) (@Tropic.Step.promo_cmp q5 q12 _ _ q83) q68 (@Tropic.Mag.twoMark q5 _))) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q5 q19 12 _ 39 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q14 39 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) b) (@Tropic.Step.cmp_link q5 q35 q12 _ (@Tropic.Step.promo_cmp q5 q12 _ _ q83) q68) _ q84
     (@Tropic.checked q5 q19 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q85 :) :); have q87 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q5 q19 12 _ 39 rfl rfl) q86 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 39 9))) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))) q87 :); have q96 := (fun (q93 : Tropic.Good q5 true false q12) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q67) q48
     (Tropic.Step.sign_zero _ _ q93 q94) :); have q98 := (fun (q3 : ¬Tropic.Promo q5 true q12 (q13 - 0)) => have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))) (@Tropic.Lin.ofNotPromo q5 q19 q12 _ _ _
     (@Tropic.spot_intro q5 q19 0 _ 39 rfl rfl) q3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19))) q90 :); have q92 := (Tropic.Lin.plus _ _ _ _ _ q76 _ (Tropic.Lin.plus _ _ _ _ _ q88 _ q91) :);
     (Tropic.Lin.finish q5 q19 true q12 false (Tropic.Pack.spot (Nat.pow 39 3)) (@Tropic.spot_intro q5 _ 3 q12 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.spot (Nat.pow 39 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 10)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 15)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 16)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 39 19)) (Tropic.Pack.spot (Nat.pow 39 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))) 2) (Tropic.Pack.spot
     (Nat.pow 39 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19)))))) q92 0 (@Tropic.checked q5 q19 _ 39 rfl rfl) q96 :) :); have q99 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q98) :); have q100 := (Tropic.Mag.plus _ _ _ _ q70 _
     (@Tropic.Mag.plus q5 q19 _ _ (@Tropic.Mag.weak q5 q19 _ q35 q15 _ (Tropic.spot_intro q5 q19 2 q15 39 rfl rfl) q12 _ (Tropic.spot_intro q5 q19 3 q12 39 rfl rfl) (Classical.byContradiction q67) q48 (@Tropic.Mag.twoMark q5 _)) _
     (@Tropic.Mag.weak q5 q19 _ q35 q12 _ (Tropic.spot_intro q5 q19 3 q12 39 rfl rfl) _ _ (@Tropic.spot_intro q5 q19 0 _ 39 rfl rfl) q99 q68 (@Tropic.Mag.twoMark q5 _))) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q19 0 (q13 - 0) 39 rfl rfl) _ _ (Tropic.spot_intro q5 q19 1 q14 39 rfl rfl) q101 (Tropic.Step.cmp_link _ q35 _ _ q99 q68) _ q100 q102 :); (Tropic.Mag.finish _ _ q103 :)
   exact Classical.byContradiction q104)

lemma lock_earth (h : z.Laden x f) (hp : z.cfg.Has p) :
    z.lock x f (z.cfg.earth (p := p)) = z.flood p x := by
  refine Zone.eq_of_le_of_dim_ge (z.lock_le h.toCued ..) ?_
  have d := z.weight_lock g h hp Land.sea_earth
  rw [inf_idem] at d
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 _ _
   let q2 := (base z).G
   let q3 := Zone.dim (flood z p x)
   let q4 := Zone.dim (lock z (p := p) x f (earth (cfg z)))
   have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
   let q8 := Scale.R.val q3
   let q9 := Scale.R.val q4
   let q10 := Tropic.Op.sub q7 q8 q9
   let q11 := strings z * vol (cfg z) (p := p) (I := I) (sea (cfg z)) (earth (cfg z))
   let q12 := Tropic.Step.one q7
   have q13 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x)) - q11) (Tropic.fork q7 1 (fun h => q12) fun h => q10)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
     q9) fun h => q8) (Tropic.fork q7 5 (fun h => q9 - q11) fun h => q11)) }) 5 (q9 - q11) 13 rfl rfl
   have q14 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x)) - q11) (Tropic.fork q7 1 (fun h => q12) fun h => q10)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
     q9) fun h => q8) (Tropic.fork q7 5 (fun h => q9 - q11) fun h => q11)) }) 6 q11 13 rfl rfl
   have q15 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x)) - q11) (Tropic.fork q7 1 (fun h => q12) fun h => q10)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
     q9) fun h => q8) (Tropic.fork q7 5 (fun h => q9 - q11) fun h => q11)) }) 3 q9 13 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 (Tropic.Op.subRow q7 q9 q11)
   have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 _ 0 _ 13 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro q7 _ 4 q8 13 rfl rfl) (Tropic.Op.subRow q7 q8 q11)
   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q17
   have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ q10 _ (@Tropic.spot_intro q7 _ 2 q10 13 rfl rfl) q9 _ (@Tropic.spot_intro q7 _ 3 q9 13 rfl rfl) q8 _ (@Tropic.spot_intro q7 _ 4 q8 13 rfl rfl)
     (@Tropic.Op.subRow q7 q8 q9))) _ q18
   let q24 := Tropic.Step.two q7
   let q35 := Q 300000000
   have q37 := fun (q34 : Tropic.Good q7 false false q35) => @Iff.mp (0 < q35) (¬Tropic.Good q7 true true q35) (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q35) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q7 q35 true q34)
   have q38 := Tropic.Step.cmp_link q7 (Scale.v (base z).r) q35 q12 (@And.right _ _ (@QS_cmp _)) q37
   have q39 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x)) - q11) (Tropic.fork q7 1 (fun h => q12) fun h => q10)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
     q9) fun h => q8) (Tropic.fork q7 5 (fun h => q9 - q11) fun h => q11)) }) 1 q12 13 rfl rfl
   have q40 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x)) - q11) (Tropic.fork q7 1 (fun h => q12) fun h => q10)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
     q9) fun h => q8) (Tropic.fork q7 5 (fun h => q9 - q11) fun h => q11)) }) 2 q10 13 rfl rfl
   have q45 := Tropic.spot_intro q7 ({ base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x)) - q11) (Tropic.fork q7 1 (fun h => q12) fun h => q10)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
     q9) fun h => q8) (Tropic.fork q7 5 (fun h => q9 - q11) fun h => q11)) }) 0 (Scale.R.val (Zone.dim (flood z p x)) - q11) 13 rfl rfl
   have q54 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q2) q12 (Scale.R.val (Zone.dim (flood z p x)) - q11)) (@Iff.refl _) (@weight_flood _ _ _ _ _ _ _ qi1 qi2 h hp)
   have q56 := Tropic.checked q7 ({ base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x)) - q11) (Tropic.fork q7 1 (fun h => q12) fun h => q10)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h =>
     q9) fun h => q8) (Tropic.fork q7 5 (fun h => q9 - q11) fun h => q11)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
   have q58 := fun (q1 : ¬q3 ≤ q4) => have q23 := (fun (q21 : Tropic.Good q7 false false q10) => have q22 := (@Iff.mpr _ (Tropic.Good q7 true true q10) (Tropic.Op.leSub q7 q8 q9) (Tropic.Step.of_zero _ _ true q21) :); (q1 (Iff.mpr
     (@RTrop.le q2 q3 q4) q22) :) :); have q30 := (fun (q27 : q8 = q9) => have q28 := (Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q8 q9) q27) :); have q29 := (@Iff.mpr _ (Tropic.Good q7 true true q10)
     (Tropic.Op.leSub q7 q8 q9) q28 :); (q1 (Iff.mpr (@RTrop.le q2 q3 q4) q29) :) :); have q31 := (Tropic.Op.impApp _ _ (@Scale.R.gap q2 q3 q4) (Iff.mpr (@Iff.refl _) q30) :); have q33 := (fun (q26 : ¬Tropic.Cmp q7 (Scale.v q2) q12 q10) =>
     @Iff.mp _ (¬¬Grow (Scale.v q2) 1 (q8 - q9)) (@Iff.refl _) q31 (@Iff.mpr _ _ (@Iff.refl _) q26) :); have q41 := (Tropic.Mag.weak _ _ _ _ _ _ q39 _ _ q40 (Classical.byContradiction q33) q38 (Tropic.Mag.rootMark q7 (Scale.v q2)) :);
     have q44 := (fun (q20 : Tropic.Promo q7 false q10 (q9 - q11)) => have q25 := (Tropic.Step.cmp_link _ q24 _ _ (@Tropic.Step.promo_cmp q7 q10 _ _ q20) q23 :); have q42 := (Tropic.Mag.plus _ _ _ _ q41 _
     (@Tropic.Mag.weak q7 _ _ q24 q10 _ q40 _ _ q13 (@Tropic.Step.promo_cmp q7 q10 _ _ q20) q23 (@Tropic.Mag.twoMark q7 _)) :); have q43 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ (@Tropic.spot_intro q7 _ 1 q12 13 rfl rfl) (@Iff.mp _ _
     (@Iff.refl _) d) q25 _ q42 (@Tropic.checked q7 _ _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q43 :) :); have q50 := (fun (q48 : Tropic.Good q7 true true q10) => q1 (@Iff.mpr _ _ (@RTrop.le q2 q3 q4) (@Iff.mpr _ _
     (Tropic.Op.leSub q7 q8 q9) q48)) :); have q52 := (fun (q5 : ¬Tropic.Promo q7 true q10 (Scale.R.val (Zone.dim (flood z p x)) - q11)) => have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 5))
     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q13 q44) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q45 q5) :); have q47 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q19) _ q46 :);
     (Tropic.Lin.finish q7 ({ base := 13, env := Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Scale.R.val (Zone.dim (flood z p x)) - q11) (Tropic.fork q7 1 (fun h => q12) fun h => q10)) (Tropic.fork q7 4 (Tropic.fork q7 3 (fun h => q9)
     fun h => q8) (Tropic.fork q7 5 (fun h => q9 - q11) fun h => q11)) }) true q10 true (Tropic.Pack.spot (Nat.pow 13 2)) (@Tropic.spot_intro q7 _ 2 q10 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 13 5)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) q47 0 (@Tropic.checked q7 _ _ 13 rfl rfl) q50 :) :);
     have q53 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q52) :); have q55 := (Tropic.Mag.plus _ _ _ _ q41 _ (@Tropic.Mag.weak q7 _ _ q24 q10 _ q40 _ _ q45 q53 q23 (@Tropic.Mag.twoMark q7 _)) :);
     have q57 := (Tropic.Mag.forceOut _ _ _ _ _ _ q45 _ _ q39 q54 (Tropic.Step.cmp_link _ q24 _ _ q53 q23) _ q55 q56 :); (Tropic.Mag.finish _ _ q57 :)
   exact Classical.byContradiction q58)

end Run

end OAI.NumberTheory.EllipticRank.Casting
