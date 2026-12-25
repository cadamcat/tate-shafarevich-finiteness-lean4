-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.FQ.IndexLaw
public import OAI.NumberTheory.EllipticRank.Flux.Pool
public import OAI.NumberTheory.EllipticRank.HX.Biprod
public import OAI.NumberTheory.EllipticRank.ScaleEj
public import OAI.NumberTheory.EllipticRank.Scale

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
open scoped OAI.NumberTheory.EllipticRank.FQ
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

open ScaleSeq

/-- Growth bound and length precision of compiled HX. -/
abbrev compileScale := EjS 5
/-- Precision for testing ready gates. -/
abbrev activateScale := EjS 8
/-- Optimization precision; requested monotonicity precision on synchronized cuts. -/
abbrev feeScale := EjS 10
/-- Growth bound for rates and test tube arities; safety budget growth bound. -/
abbrev payScale := EjS 14
/-- Precision for synchronization (height, guard spills). -/
abbrev synchScale := EjS 17
/-- Growth bound for test count. -/
abbrev menuScale := SlackS 550000000
/-- Index set for the total stock where we request an interval. -/
abbrev Big := HFin (EjN 12)

/-- Regime used in Quiver, Flux, MIX. -/
class Regime (z : FQ.Input) : Prop where
  high : EjS 50 ≤ z.G
  discount : Ej 15 ≤ z.l
  lip_bound : (EjS 16).Mod z.L
  roll : hcard z.Ω = EjN 30
  age : (SlackN 680000000 : ℝˢ) ≼ z.A

/-- Governing width. -/
abbrev RollWidth := Ejbits 30

set_option maxHeartbeats 4000000 in
instance big_small [Regime z] : z.G.Small Big :=
  Scale.small_hFin (by (set_option backward.isDefEq.respectTransparency false in
                        rename_i qi1
                        let q2 : (Hy ℝ) := hnatCast (EjN 12)
                        have q3 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 12) 50 rfl)
                        have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                        let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                        let q6 := Tropic.Step.one q5
                        have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 12) (Ej 50) q6) (@Iff.refl _) q3
                        have q8 := Tropic.Step.cmp_link q5 (Scale.v (EjS 50)) (Ej 50) q6 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7)
                        let q9 := Tropic.Step.cost q5 (Scale.v (EjS 50))
                        have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                        let q11 := Q 510000000
                        let q12 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 6 (Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q9) (Tropic.fork q5 1 (fun h => q6) fun h => Scale.v (EjS 50))) (Tropic.fork q5 4 (Tropic.fork q5 3
                                                           (fun h => Ej 50) fun h => q2) (Tropic.fork q5 5 (fun h => Tropic.Step.cost q5 (Ej 12)) fun h => Ej 12))) (Tropic.fork q5 10 (Tropic.fork q5 8 (Tropic.fork q5 7 (fun h => 2) fun h =>
                          Tropic.Op.sub q5 2 (Scale.v (EjS 50))) (Tropic.fork q5 9 (fun h => Tropic.Step.cost q5 (Ej 50)) fun h => q11)) (Tropic.fork q5 12 (Tropic.fork q5 11 (fun h => Tropic.Op.sub q5 q2 (Ej 12)) fun h => Tropic.Op.sub q5
                          (Ej 0) (Ej 12)) (Tropic.fork q5 13 (fun h => Ej 0) fun h => Tropic.Op.sub q5 (Ej 0) q11))) }
                        have q13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q12 1 q6 15 rfl rfl)
                        have q14 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q5 (Ej 12) (Scale.v z.G)) _ (Tropic.Mag.negUnit _ _ _ q13)
                        have q15 := Tropic.spot_intro q5 q12 2 (Scale.v (EjS 50)) 15 rfl rfl
                        have q17 := Tropic.Lin.ofZero _ _ true q6 _ (@Tropic.Lin.rzPlus q5 q12 _ (@Tropic.Lin.rscale q5 q12 _ _ (@Tropic.spot_intro q5 q12 7 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q12 1 q6 15 rfl rfl) 1 2
                          (@Tropic.Op.castRow q5 2)) _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 8 _ 15 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro q5 q12 7 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ _)))
                        have q18 := Tropic.spot_intro q5 q12 8 (Tropic.Op.sub q5 2 (Scale.v (EjS 50))) 15 rfl rfl
                        have q19 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 2 (Scale.v (EjS 50)))) (Tropic.Op.leSub q5 2 (Scale.v (EjS 50))) (Scale.two_le (EjS 50))
                        have q22 := fun (q16 : ¬Tropic.Promo q5 true q6 (Scale.v (EjS 50))) => have q20 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q15 q16)
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q18 q19) :);
                          (Tropic.Lin.finish q5 q12 true q6 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q5 q12 1 q6 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                             (Nat.pow 15 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 2)))
                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))))
                             (Tropic.Lin.plus _ _ _ _ _ q17 _ q20) 1 (@Tropic.checked q5 q12 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
                        have q23 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q22)
                        let q24 := Tropic.Step.two q5
                        have q25 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Ej 12) (Scale.v z.G))
                        have q26 := Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q12 1 q6 15 rfl rfl) (@Regime.high _ qi1) (Tropic.Step.cmp_link _ q24 _ _ q23 q8) (Tropic.Mag.rightMark _ _ _ _ q25)
                        have q29 := Tropic.Mag.ofUnit _ _ q24 _ (Tropic.Mag.negUnit _ _ _ q13)
                        have q35 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q12 5 _ 15 rfl rfl) (Tropic.Mag.rootMark q5 (Ej 12))
                        have q36 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 12 rfl)
                        have q37 := @Iff.mp _ (¬Tropic.Cmp q5 (Ej 0) (Ej 12) q6) (@Iff.refl _) q36
                        have q38 := Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q12 6 (Ej 12) 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 5 _ 15 rfl rfl) (Tropic.Step.cost_lb q5 (Ej 12)) (Tropic.Step.cmp_z _ _ _ _ q37)
                          (Tropic.Mag.twoMark q5 (Ej 12))
                        have q39 := Tropic.Mag.ofUnit _ _ (Ej 12) _ q13
                        have q40 := Tropic.Mag.plus _ _ _ _ q35 _ q38
                        have q43 := Tropic.spot_intro q5 q12 11 (Tropic.Op.sub q5 q2 (Ej 12)) 15 rfl rfl
                        have q44 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@EjN_cast _))
                        have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 12 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 6 (Ej 12) 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 13 _ 15 rfl rfl)
                          (@Tropic.Op.subRow q5 _ _)) _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 14 _ 15 rfl rfl) q11 _ (Tropic.spot_intro q5 q12 10 q11 15 rfl rfl) _ _
                          (@Tropic.spot_intro q5 q12 13 _ 15 rfl rfl) (@Tropic.Op.subRow q5 _ q11)))
                        have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q12 _ (@Tropic.Lin.radd q5 q12 _ _ q43 _ _ (Tropic.spot_intro q5 q12 6 (Ej 12) 15 rfl rfl) q2 _ (Tropic.spot_intro q5 q12 4 q2 15 rfl rfl)
                          (@Tropic.Op.subRow q5 q2 _))) _ q55
                        have q59 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 _) (@EjN_cast _))
                        have q60 := Tropic.spot_intro q5 q12 12 (Tropic.Op.sub q5 (Ej 0) (Ej 12)) 15 rfl rfl
                        have q61 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 (Ej 0) (Ej 12))) (Tropic.Op.leSub q5 (Ej 0) (Ej 12)) (@And.left _ _ (@Ej_trigger _))
                        have q62 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 (Ej 0) q11)) (Tropic.Op.eqSub q5 (Ej 0) q11) (And.left (And.right (Ej_trigger 0)))
                        have q63 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q5 q12 14 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ false q62)
                        have q64 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q60 q61) (Tropic.Pack.spot (Nat.pow 15 14)) q63
                        have q65 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q43 q59) _ q64
                        have q67 := fun (q54 : ¬Tropic.Cmp q5 q24 q11 q2) => have q57 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q12 4 q2 15 rfl rfl) q54 :); have q58 := (Tropic.Lin.plus _ _ _ _ _
                          (Tropic.Lin.ofZero _ _ true q11 _ q56) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q57 :);
                          (Tropic.Lin.finish q5 q12 true q11 true (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.spot_intro q5 q12 10 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                             (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 13))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot
                             (Nat.pow 15 11)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Lin.plus _ _ _ _ _ q58 _ q65) 0 (@Tropic.checked q5 q12 _ 15 rfl rfl)
                             (@Iff.mp _ _ (@Tropic.Op.ltNot q5 _ q11) (@And.left _ _ (@Q_large _))) :)
                        have q70 := fun (q68 : Tropic.Good q5 false false q11) => @Iff.mp (0 < q11) (¬Tropic.Good q5 true true q11) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q11) (@And.left _ _ (@Q_large _))
                          (Tropic.Step.of_zero q5 q11 true q68)
                        have q71 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 10 q11 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q2 15 rfl rfl) (Classical.byContradiction q67) q70 (Tropic.Mag.twoMark q5 (Ej 12))
                        have q79 := @Iff.mp _ (¬Tropic.Cmp q5 q24 q11 q6) (@Iff.refl _) (@And.right _ _ (@Q_large _))
                        have q80 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                          (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus
                          (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))))) 15 rfl rfl
                        have q85 := fun (q83 : Tropic.Good q5 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q83)
                        have q95 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 (Ej 12) (Scale.v z.G))
                        have q100 := Tropic.checked q5 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1))
                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) 15 rfl rfl
                        have q105 := fun (q1 : ¬Scale.Mod z.G q2) => have q49 := (fun (q47 : Tropic.Good q5 true true q2) => have q48 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (EjN 12)) q47 :); (Tropic.Step.cmp_z q5
                          (Scale.v z.G) q2 q6 q1 q48 :) :); have q51 := (fun (q41 : ¬Tropic.Promo q5 true q2 (Ej 12)) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q12 6 (Ej 12) 15 rfl rfl) q41 :);
                          have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q43 q44) :);
                          have q46 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q12 _ q2 _ (@Tropic.Lin.radd q5 q12 _ _ (@Tropic.spot_intro q5 q12 11 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 6 (Ej 12) 15 rfl rfl) q2 _
                          (Tropic.spot_intro q5 q12 4 q2 15 rfl rfl) (@Tropic.Op.subRow q5 q2 _))) _ q45 :); (Tropic.Lin.finish q5 q12 true q2 true (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.spot_intro q5 q12 4 q2 15 rfl rfl)
                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                          (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))) q46 0 (@Tropic.checked q5 q12 _ 15 rfl rfl) q49 :) :); have q52 := (Tropic.Step.promo_cmp _ _ _ _
                          (Classical.byContradiction q51) :); have q53 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q12 4 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 6 (Ej 12) 15 rfl rfl) q52 (Tropic.Step.cmp_z q5
                          (Scale.v z.G) q2 q6 q1) (Tropic.Mag.twoMark q5 (Ej 12)) :); have q76 := (fun (q34 : Tropic.Cmp q5 q24 (Ej 50) q11) => have q72 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 3 (Ej 50) 15 rfl rfl) _ _
                          (Tropic.spot_intro q5 q12 10 q11 15 rfl rfl) q34 (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q5 (Ej 12)) :); have q73 := (Tropic.Mag.plus _ _ _ _ q53 _ (Tropic.Mag.plus _ _ _ _ q71 _ q72) :);
                          have q74 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) _ q73 :); have q75 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3
                          (Ej 50) 15 rfl rfl) q7 q8 _ q74 (@Tropic.checked q5 q12 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q75 :) :); have q77 := (Tropic.Mag.strong _ _ q24 _ _ _ (Tropic.spot_intro q5 q12 10 q11 15 rfl rfl) _ _
                          (Tropic.spot_intro q5 q12 3 (Ej 50) 15 rfl rfl) q76 q70 :); have q78 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q12 q24 q24 _ _ (@Tropic.spot_intro q5 q12 3 _ 15 rfl rfl) _ _
                          (@Tropic.spot_intro q5 q12 9 _ 15 rfl rfl) (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.rootMark q5 q24)) _ q77 :); have q82 := (fun (q28 : Tropic.Cmp q5 q24 (Tropic.Step.cost q5
                          (Ej 50)) q6) => have q30 := (Tropic.Mag.plus _ _ _ _ q29 _ (@Tropic.Mag.weak q5 q12 q24 q24 _ _ (@Tropic.spot_intro q5 q12 9 _ 15 rfl rfl) q6 _ (Tropic.spot_intro q5 q12 1 q6 15 rfl rfl) q28
                          (@Tropic.Step.cmp_link q5 q24 _ _ (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q7)) (@Tropic.Mag.rootMark q5 q24)) :); have q31 := (Tropic.Mag.forceMark _ _ _ _ _
                          (@Tropic.spot_intro q5 q12 9 _ 15 rfl rfl) _ q30 (@Tropic.checked q5 q12 _ 15 rfl rfl) :); have q32 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q12 9 _ 15 rfl rfl) q31 :);
                          have q33 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q24 _ q13) _ q32 :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q6 15 rfl rfl) _ _
                          (Tropic.spot_intro q5 q12 10 q11 15 rfl rfl) q79 q8 _ (Tropic.Mag.plus _ _ _ _ q33 _ q78) q80 :); (Tropic.Mag.finish _ _ q81 :) :); have q94 := (fun (q27 : Tropic.Cmp q5 q24 q9 q6) =>
                          have q86 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q9 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q6 15 rfl rfl) q27 q85 (Tropic.Mag.rootMark q5 q24) :);
                          have q87 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q5 q12 0 q9 15 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q29 _ q86) (@Tropic.checked q5 q12 _ 15 rfl rfl) :); have q88 := (Tropic.Mag.weak _ _ _ _ _ _
                          (Tropic.spot_intro q5 q12 3 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q6 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q7) q87 :); have q89 := (Tropic.Mag.plus _ _ _ _
                          (@Tropic.Mag.weak q5 q12 q24 q24 _ _ (@Tropic.spot_intro q5 q12 9 _ 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 (Ej 50) 15 rfl rfl) (@Tropic.Step.cost_ub q5 _ q82) (@Tropic.Step.cmp_link q5 q24 _ _
                          (@Tropic.Step.cost_lb q5 _) (Tropic.Step.cmp_z _ _ _ _ q7)) (@Tropic.Mag.rootMark q5 q24)) _ q88 :); have q90 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 q12 9 _ 15 rfl rfl) _
                          (Tropic.Mag.plus _ _ _ _ q29 _ q89) (@Tropic.checked q5 q12 _ 15 rfl rfl) :); have q91 := (Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q12 9 _ 15 rfl rfl) q90 :); have q92 := (Tropic.Mag.plus _ _ _ _
                          (Tropic.Mag.ofUnit _ _ q24 _ q13) _ q91 :); have q93 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q6 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 9 _ 15 rfl rfl) q82 q8 _ q92
                          (@Tropic.checked q5 q12 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q93 :) :); have q96 := (Tropic.Mag.weak _ _ _ q24 _ _ (Tropic.spot_intro q5 q12 0 q9 15 rfl rfl) _ _ q15 (Tropic.Step.cost_ub _ _ q94) q85 q95 :);
                          have q97 := (Tropic.Mag.plus _ _ _ _ q14 _ (Tropic.Mag.plus _ _ _ _ q26 _ q96) :); have q98 := (Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q5 _ 0 _ 15 rfl rfl) _ q97
                          (@Tropic.checked q5 q12 _ 15 rfl rfl) :); have q99 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q12 3 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 1 q6 15 rfl rfl) (And.right (EjS_cmp 50))
                          (Tropic.Step.cmp_z _ _ _ _ q7) q98 :); have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 3 (Ej 50) 15 rfl rfl) q7 q8 _ q99 q100 :);
                          have q102 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q5 q12 _ _ (@Tropic.Mag.ofUnit q5 q12 _ _ q13) _ (@Tropic.Mag.marked q5 q12 _ _ _ (@Tropic.spot_intro q5 q12 5 _ 15 rfl rfl)
                          (@Tropic.Mag.leftMark q5 _ _ _ q25))) _ (@Tropic.Mag.plus q5 q12 _ _ (@Tropic.Mag.weak q5 q12 _ q24 _ _ (Tropic.spot_intro q5 q12 6 (Ej 12) 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q12 5 _ 15 rfl rfl)
                          (Tropic.Step.cost_lb q5 (Ej 12)) (Tropic.Step.cmp_z _ _ _ _ q37) q95) _ (@Tropic.Mag.weak q5 q12 _ q24 q2 _ (Tropic.spot_intro q5 q12 4 q2 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 6 (Ej 12) 15 rfl rfl) q52
                          (Tropic.Step.cmp_z q5 (Scale.v z.G) q2 q6 q1) q95)) :); have q103 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q12 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q12 4 q2 15 rfl rfl) q1 q8 _ q102
                          (@Tropic.checked q5 q12 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q101 q103) :)
                        exact Classical.byContradiction q105))

variable {m : Mill z}

/-- Height-zero carrier. -/
def Bare (V : m.C.Obj) : Prop :=
  m.ht V.num = 0 ∧ m.ht V.den = 0

/-- Zero cost on graph. -/
def Clean {X Y : m.C.Obj} (f : X ⟶ₕ Y) : Prop :=
  m.ht f.graph.zone = 0

/-- Admits PP recipe. -/
def Pigment (r : Pool z) {B : z.Reg} (U : m.C.Zone B) : Prop :=
  ∃ d : r.Paint B, d.read m = U

/-- Numerator and denominator admit PP recipes. -/
def Plain (r : Pool z) (X : m.C.Obj) : Prop :=
  Pigment r X.num ∧ Pigment r X.den

/-- Zone height of a cut. -/
def charge (m : Mill z) {V : m.C.Obj} (U : V.Sub) : z.G.R :=
  m.ht U.zone

theorem legal_charge : Legal (@charge z m) := by unfold charge; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (QGauge.legal_ht m.toQGauge J_1) (Plot.app (Obj.legal_wire J_1) (Plot.app
                                                   (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Plot.app (Plot.app (Obj.Sub.legal_zone J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app
  (legal_ieval_const r J_1) (plot_id J_1)))) ‹Plot x_1›)

section
variable {V Z : m.C.Obj} {K I : NSA.Obj.{0}} [z.G.Small K] [z.G.Small I]

/-- Tube powered (switching indices). -/
def tubePow (t : Z ⟶ₕ V.pow K) : Z.pow I ⟶ₕ (V.pow I).pow K :=
  (V.powSwap K I).hom.comp (t.pow I)

/-- Pull back through a tube after duplication. -/
def probe (t : Z ⟶ₕ V.pow K) (Y : (V.pow I).Sub) : (Z.pow I).Sub :=
  (tubePow t).preimage (Y.pow K)

theorem legal_tubePow : Legal (@tubePow z m) := by unfold tubePow; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                     fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_6) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_6) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6)
  (plot_id J_6)))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (plot_proof fun i => x_5 (ieval r_5 i))))
  (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_6) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app
  (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app
  (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (plot_proof fun i => x_4 (ieval r_4 (ieval r_5 i))))) (Plot.app
  (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (plot_proof fun i => x_5 (ieval r_5 i)))) (Plot.app (Plot.app (Plot.app
  (Obj.legal_pow J_6) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app
  (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app
  (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (plot_proof fun i => x_5 (ieval r_5 i)))) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app
  (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (plot_proof fun i => x_4 (ieval r_4 (ieval r_5 i))))) (Plot.app (Plot.app (Plot.app (Obj.Iso.legal_hom J_6)
  (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_6) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app
  (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6)
                                                              (Plot.app (legal_ieval_const r_5 J_6)
                                                                 (plot_id J_6))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (plot_proof fun i => x_4 (ieval r_4 (ieval r_5 i))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (plot_proof fun i => x_5 (ieval r_5 i)))) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_6) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (plot_proof fun i => x_5 (ieval r_5 i)))) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (plot_proof fun i => x_4 (ieval r_4 (ieval r_5 i))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Obj.legal_powSwap J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (plot_proof fun i => x_4 (ieval r_4 (ieval r_5 i)))) (plot_proof fun i => x_5 (ieval r_5 i))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pow J_6) (Plot.app (Plot.asLegal ‹Plot x_1› J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))))) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_6) (Plot.app (Plot.asLegal ‹Plot x› J_6) (Plot.app (legal_ieval_const r J_6) (Plot.app (legal_ieval_const r_1 J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6))))))))) (Plot.app
  (Plot.asLegal ‹Plot x_2› J_6) (Plot.app (legal_ieval_const r_2 J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6)
    (plot_id J_6))))))) (plot_proof fun i => x_4 (ieval r_4 (ieval r_5 i))))) ‹Plot x_6›) (Plot.app (Plot.asLegal ‹Plot x_3› J_6) (Plot.app (legal_ieval_const r_3 J_6) (Plot.app (legal_ieval_const r_4 J_6) (Plot.app (legal_ieval_const r_5 J_6) (plot_id J_6)))))) (plot_proof fun i => x_5 (ieval r_5 i)))
theorem legal_probe : Legal (@probe z m) := by unfold probe; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                                 fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => plot_fun fun J_7 r_6 x_7 a => Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_preimage J_7) (Plot.app (Plot.app (Plot.app
  (Obj.legal_pow J_7) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app
  (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app
  (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (plot_proof fun i => x_5 (ieval r_5 (ieval r_6 i))))) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_7) (Plot.app (Plot.app (Plot.app
  (Obj.legal_pow J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app
  (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app
  (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (plot_proof fun i => x_5 (ieval r_5 (ieval r_6 i))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app
  (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) (plot_proof fun i => x_4 (ieval r_4
  (ieval r_5 (ieval r_6 i)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_tubePow J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7)
  (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app
  (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app
  (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app
  (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app
                                                          (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7)
                                                            (plot_id J_7))))))) (plot_proof fun i => x_4 (ieval r_4 (ieval r_5 (ieval r_6 i))))) (plot_proof fun i => x_5 (ieval r_5 (ieval r_6 i)))) (Plot.app (Plot.asLegal ‹Plot x_6› J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))) (Plot.app (Plot.app (Plot.app (Plot.app (Obj.Sub.legal_pow J_7) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (plot_proof fun i => x_5 (ieval r_5 (ieval r_6 i))))) ‹Plot x_7›) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) (plot_proof fun i => x_4 (ieval r_4 (ieval r_5 (ieval r_6 i)))))

/-- Fee paid on a cut.
Sign convention: larger is worse; we seek an interval with small fee *gain*.
`rate` times dimension subtracted from charge of pullback at zero minus that at Y. -/
def fee (t : Z ⟶ₕ V.pow K) (rate : z.G.R) (Y : (V.pow I).Sub) : z.G.R :=
  charge m (probe (I := I) t ⊥) - charge m (probe t Y) - rate * Y.dim

theorem legal_fee : Legal (@fee z m) := by unfold fee; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => plot_fun fun J_4 r_3 x_4 a => plot_fun
                                             fun J_5 r_4 x_5 a => plot_fun fun J_6 r_5 x_6 a => plot_fun fun J_7 r_6 x_7 a => plot_fun fun J_8 r_7 x_8 a => Plot.app (Plot.app (Scale.legal_sub J_8) (Plot.app (Plot.app (Scale.legal_sub J_8)
  (Plot.app (Plot.app (legal_charge J_8) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_8) (Plot.app (Plot.asLegal ‹Plot x_1› J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app
  (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8)))))))))) (Plot.app
  (Plot.asLegal ‹Plot x_3› J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8)
  (plot_id J_8)))))))) (plot_proof fun i => x_5 (ieval r_5 (ieval r_6 (ieval r_7 i)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_probe J_8) (Plot.app (Plot.asLegal ‹Plot x› J_8) (Plot.app
  (legal_ieval_const r J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app
  (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app
  (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8)))))))))) (Plot.app
  (Plot.asLegal ‹Plot x_2› J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app
  (legal_ieval_const r_7 J_8) (plot_id J_8))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app
  (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8)))))))) (plot_proof fun i => x_4 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 i)))))) (plot_proof fun i => x_5 (ieval r_5 (ieval r_6 (ieval r_7 i))))) (Plot.app
  (Plot.asLegal ‹Plot x_6› J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))) (Plot.app (Obj.Sub.legal_bot J_8) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_8) (Plot.app
  (Plot.asLegal ‹Plot x› J_8) (Plot.app (legal_ieval_const r J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app (legal_ieval_const r_2 J_8)
                                                      (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app
                                                        (legal_ieval_const r_7 J_8) (plot_id J_8))))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8)))))))) (plot_proof fun i => x_5 (ieval r_5 (ieval r_6 (ieval r_7 i))))))))) (Plot.app (Plot.app (legal_charge J_8) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_8) (Plot.app (Plot.asLegal ‹Plot x_1› J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8)))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8)))))))) (plot_proof fun i => x_5 (ieval r_5 (ieval r_6 (ieval r_7 i)))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_probe J_8) (Plot.app (Plot.asLegal ‹Plot x› J_8) (Plot.app (legal_ieval_const r J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8)))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8)))))))) (plot_proof fun i => x_4 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 i)))))) (plot_proof fun i => x_5 (ieval r_5 (ieval r_6 (ieval r_7 i))))) (Plot.app (Plot.asLegal ‹Plot x_6› J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))) ‹Plot x_8›)))) (Plot.app (Plot.app (Scale.legal_mul J_8) (Plot.app
  (Plot.asLegal ‹Plot x_7› J_8) (Plot.app (legal_ieval_const r_7 J_8)
    (plot_id J_8)))) (Plot.app (Plot.app (Obj.Sub.legal_dim J_8) (Plot.app (Plot.app (Plot.app (Obj.legal_pow J_8) (Plot.app (Plot.asLegal ‹Plot x› J_8) (Plot.app (legal_ieval_const r J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8)))))))) (plot_proof fun i => x_5 (ieval r_5 (ieval r_6 (ieval r_7 i)))))) ‹Plot x_8›))

end

/-- Stock object, guards and full set of tests (jobs will use menus, i.e., words in tests). -/
structure Request (m : Mill z) where
  V : m.C.Obj
  guards : NSA.Obj.{0}
  guardMap : guards → (V ⟶ₕ V)
  K : NSA.Obj.{0}
  [small : z.G.Small K]
  tests : NSA.Obj.{0}
  src : tests → m.C.Obj
  tube : ∀ j, src j ⟶ₕ V.pow K
  rate : tests → z.G.R
  target : tests → z.G.R

attribute [instance] Request.small

/-- Defect of stability: leak of image relative to original. -/
def spill {V : m.C.Obj} (f : V ⟶ₕ V) (Y : V.Sub) : z.G.R := (f.image Y).leak Y

theorem legal_spill : Legal (@spill z m) := by unfold spill; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Obj.Sub.legal_leak J_2) (Plot.app
                                                 (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_image J_2) (Plot.app
                                                 (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app
                                                 (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2)
                                                 (plot_id J_2)))) ‹Plot x_2›)) ‹Plot x_2›

namespace Request

variable (a : Request m) {I : NSA.Obj.{0}} [z.G.Small I]

/-- Price for a test. -/
abbrev price (j : a.tests) (Y : (a.V.pow I).Sub) : z.G.R := fee (a.tube j) (a.rate j) Y

/-- Synchronized: negligible height and guard spills. -/
def Sync (Y : (a.V.pow I).Sub) : Prop :=
  synchScale.Tiny (charge m Y).val ∧
  ∀ j : a.guards, synchScale.Tiny (spill ((a.guardMap j).pow I) Y).val

/-- Operators compiled by Flux. -/
def Good (f : a.V ⟶ₕ a.V) : Prop :=
  Clean f ∧
  (∀ i, f.comp (a.guardMap i) = (a.guardMap i).comp f) ∧
  ∃ g : ∀ j, a.src j ⟶ₕ a.src j, Legal g ∧ ∀ j,
    Clean (g j) ∧ (f.pow a.K).comp (a.tube j) = (a.tube j).comp (g j)

variable [Regime z]

/-- Large power where price caps and monotonicity requested; also room to stack. -/
abbrev total := a.V.pow Big

/-- Laws including price hypotheses on `total`, and PP presentations for use in Cash. -/
structure Valid (r : Pool z) : Prop where
  bareV : Bare a.V
  dim_mod : compileScale.Mod a.V.dim.val
  dim_visible : ¬ compileScale.Tiny a.V.dim.val
  guards_small : (EjS 18).Small a.guards
  columns_small : payScale.Small a.K
  tests_small : menuScale.Small a.tests
  exists_test : Nonempty a.tests
  legal_guard : Legal a.guardMap
  legal_src : Legal a.src
  legal_tube : Legal a.tube
  legal_rate : Legal a.rate
  legal_target : Legal a.target
  target_pos (j) : 0 < a.target j
  target_mod (j) : compileScale.Mod (a.target j).val
  target_visible (j) : ¬ compileScale.Tiny (a.target j).val
  rate_mod (j) : payScale.Mod (a.rate j).val
  epi (j) : (a.tube j).Surjective
  bare_src (j) : Bare (a.src j)
  price_top (j) :
    a.price (I := Big) j ⊤ ≤ (a.target j / 1000) * a.total.dim
  price_mono (j) {Y Y' : a.total.Sub} :
    a.Sync Y → a.Sync Y' → Y ≤ Y' →
    (a.price j Y).val ≤ₐ[feeScale.v] (a.price j Y').val
  plain_V : Plain r a.V
  -- num of src can be obtained as projection of tube graph
  plain_den : ∃ d : ∀ j, r.Paint (a.src j).wire,
    Legal d ∧ ∀ j, (d j).read m = (a.src j).den
  plain_guard : ∃ d : a.guards → r.Paint (a.V ×ₕ a.V).wire,
    Legal d ∧ ∀ i, (d i).read m = (a.guardMap i).graph.zone
  plain_tube : ∃ d : ∀ j, r.Paint (a.src j ×ₕ a.V.pow a.K).wire,
    Legal d ∧ ∀ j, (d j).read m = (a.tube j).graph.zone

end Request
end OAI.NumberTheory.EllipticRank.Flux
