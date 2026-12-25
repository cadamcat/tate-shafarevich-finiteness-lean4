-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.Flux.Clean

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Flux

open Gems FQ OAI.NumberTheory.RankCircuits NSA HX Growth
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

variable {z : FQ.Input}

abbrev lawTarget (α : Sort*) {S : Space} [Law α S] := S

open ScaleSeq
variable [Regime z] {m : Mill z}

/-- A valid request, its pool, and injectivity of doubling. -/
structure Job (m : Mill z) extends Request m where
  pool : Pool z
  ok : toRequest.Valid pool
  double : (Hom.id V + Hom.id V).Injective

namespace Job
variable (p : Job m)

theorem legal_guard : Legal p.guardMap := p.ok.legal_guard
theorem legal_src : Legal p.src := p.ok.legal_src
theorem legal_tube : Legal p.tube := p.ok.legal_tube
theorem legal_rate : Legal p.rate := p.ok.legal_rate
theorem legal_target : Legal p.target := p.ok.legal_target

instance : z.G.Small p.guards := p.ok.guards_small.mono (by (set_option backward.isDefEq.respectTransparency false in
                                                             rename_i qi1
                                                             have q2 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 18) 50 rfl)
                                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                             let q5 := Tropic.Step.one q4
                                                             have q6 := @Iff.mp _ (¬Tropic.Cmp q4 (Ej 18) (Ej 50) q5) (@Iff.refl _) q2
                                                             let q7 := Scale.v (EjS 50)
                                                             have q8 := Tropic.Step.cmp_link q4 q7 (Ej 50) q5 (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6)
                                                             let q9 := Tropic.Step.cost q4 q7
                                                             have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                             let q11 := Tropic.Op.sub q4 2 q7
                                                             let q12 : (Tropic.Basis q4) := { base := 11, env := Tropic.fork q4 2 (Tropic.fork q4 0 (fun h => q9) (Tropic.fork q4 1 (fun h => q5) fun h => q7)) (Tropic.fork q4 4
                                                               (Tropic.fork q4 3 (fun h => Ej 50) fun h => Scale.v (EjS 18)) (Tropic.fork q4 5 (fun h => 2) fun h => q11)) }
                                                             have q13 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl)
                                                             let q14 := Tropic.Mag.join q4 (Ej 18) (Scale.v z.G)
                                                             have q15 := Tropic.Mag.ofUnit _ _ q14 _ (Tropic.Mag.negUnit _ _ _ q13)
                                                             have q17 := Tropic.Lin.ofZero _ _ true q5 _ (@Tropic.Lin.rzPlus q4 q12 _ (@Tropic.Lin.rscale q4 q12 _ _ (@Tropic.spot_intro q4 q12 5 _ 11 rfl rfl) q5 _
                                                               (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q12 q11 _ (@Tropic.spot_intro q4 q12 6 q11 11 rfl rfl) q7 _
                                                               (Tropic.spot_intro q4 q12 2 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q4 q12 5 _ 11 rfl rfl) (@Tropic.Op.subRow q4 _ q7)))
                                                             have q19 := @Iff.mp _ (Tropic.Good q4 true true q11) (Tropic.Op.leSub q4 2 q7) (Scale.two_le (EjS 50))
                                                             have q20 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q4 q12 6 q11 11 rfl rfl) q19
                                                             have q23 := fun (q16 : ¬Tropic.Promo q4 true q5 q7) => have q18 := (Tropic.Lin.ofNotPromo q4 q12 q5 true q7 (Tropic.Pack.spot (Nat.pow 11 2))
                                                               (Tropic.spot_intro q4 q12 2 q7 11 rfl rfl) q16 :); have q21 := (Tropic.Lin.plus q4 q12 true q5 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q18 (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 11 6))) q20 :); (Tropic.Lin.finish q4 q12 true q5 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 11 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                             (Tropic.Pack.spot (Nat.pow 11 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot
                                                                                                             (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 6))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q21) 1
                                                                                                             (@Tropic.checked q4 q12 _ 11 rfl rfl) (Tropic.Step.pos_one q4) :)
                                                             have q24 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q23)
                                                             let q25 := Tropic.Step.two q4
                                                             have q26 := Tropic.Mag.rightMark q4 q14 (Ej 18) (Scale.v z.G) (Tropic.Mag.rootMark q4 q14)
                                                             have q27 := Tropic.Mag.weak q4 q12 q14 (Scale.v z.G) q7 (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.spot_intro q4 q12 2 q7 11 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 11 1))
                                                               (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) (@Regime.high _ qi1) (Tropic.Step.cmp_link _ q25 _ _ q24 q8) q26
                                                             have q29 := Tropic.Mag.ofUnit _ _ (Ej 18) _ (Tropic.Mag.negUnit _ _ _ q13)
                                                             have q32 := fun (q30 : Tropic.Good q4 false false q9) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q30)
                                                             have q37 := fun (q28 : Tropic.Cmp q4 q25 q9 q5) => have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q9 11 rfl rfl) _ _
                                                               (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) q28 q32 (Tropic.Mag.twoMark q4 (Ej 18)) :); have q34 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q12 0 q9 11 rfl rfl) _
                                                               (Tropic.Mag.plus _ _ _ _ q29 _ q33) (@Tropic.checked q4 q12 _ 11 rfl rfl) :); have q35 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 3 (Ej 50) 11 rfl rfl) _ _
                                                               (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q6) q34 :); have q36 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                               (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 3 (Ej 50) 11 rfl rfl) q6 q8 _ q35 (@Tropic.checked q4 q12 _ 11 rfl rfl) :);
                                                               (Tropic.Mag.finish _ _ q36 :)
                                                             have q38 := Tropic.Mag.weak q4 q12 q14 q25 q9 (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.spot_intro q4 q12 0 q9 11 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 11 2))
                                                               (Tropic.spot_intro q4 q12 2 q7 11 rfl rfl) (Tropic.Step.cost_ub _ _ q37) q32 (Tropic.Mag.twoMark q4 q14)
                                                             have q39 := Tropic.Mag.plus _ _ _ _ q15 _ (Tropic.Mag.plus _ _ _ _ q27 _ q38)
                                                             have q40 := Tropic.Mag.forceMark _ _ _ _ _ (@Tropic.spot_intro q4 _ 0 _ 11 rfl rfl) _ q39 (@Tropic.checked q4 q12 _ 11 rfl rfl)
                                                             have q41 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q12 3 (Ej 50) 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) (And.right (EjS_cmp 50))
                                                               (Tropic.Step.cmp_z _ _ _ _ q6) q40
                                                             have q42 := Tropic.checked q4 q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) 11 rfl rfl
                                                             have q43 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) _ _ (Tropic.spot_intro q4 q12 3 (Ej 50) 11 rfl rfl) q6 q8 _ q41 q42
                                                             have q44 := Tropic.spot_intro q4 q12 4 (Scale.v (EjS 18)) 11 rfl rfl
                                                             have q46 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q4 q14)
                                                             have q50 := fun (q1 : ¬EjS 18 ≤ z.G) => have q45 := (Tropic.Step.cmp_z q4 (Scale.v z.G) (Scale.v (EjS 18)) q5 q1 :); have q47 := (Tropic.Mag.weak _ _ _ _ _ _ q44 _ _
                                                               (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) (@And.left _ _ (@EjS_cmp _)) q45 q46 :); have q48 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                               (Tropic.spot_intro q4 q12 1 q5 11 rfl rfl) _ _ q44 q1 q8 _ q47 (@Tropic.checked q4 q12 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q43 q48) :)
                                                             exact Classical.byContradiction q50))
instance : z.G.Small p.tests := p.ok.tests_small.mono (by (set_option backward.isDefEq.respectTransparency false in
                                                           rename_i qi1
                                                           have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                           let q5 := Slack 550000000
                                                           have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                                                             (@Slack_growth _)) (Tropic.Step.of_zero q4 q5 true q2)
                                                           let q8 := Tropic.Step.one q4
                                                           have q9 := Tropic.Step.cmp_link q4 (Scale.v menuScale) q5 q8 (@And.right _ _ (@SlackS_cmp _)) q7
                                                           let q10 := Tropic.Step.cost q4 (Scale.v (EjS 50))
                                                           let q11 := Slack 0
                                                           let q12 := Ej 0
                                                           let q13 := Tropic.Op.sub q4 q5 q11
                                                           have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                           let q15 := Q 510000000
                                                           let q16 : (Tropic.Basis q4) := { base := 15, env := Tropic.fork q4 7 (Tropic.fork q4 3 (Tropic.fork q4 1 (Tropic.fork q4 0 (fun h => q10) fun h => q8) (Tropic.fork q4 2 (fun h =>
                                                                                              Scale.v (EjS 50)) fun h => q11)) (Tropic.fork q4 5 (Tropic.fork q4 4 (fun h => Tropic.Step.cost q4 q12) fun h => q12) (Tropic.fork q4 6 (fun h =>
                                                                                              q13) fun h => Ej 50))) (Tropic.fork q4 11 (Tropic.fork q4 9 (Tropic.fork q4 8 (fun h => Scale.v menuScale) fun h => 2) (Tropic.fork q4 10
                                                             (fun h => Tropic.Op.sub q4 2 (Scale.v (EjS 50))) fun h => q5)) (Tropic.fork q4 13 (Tropic.fork q4 12 (fun h => Tropic.Op.sub q4 q11 q15) fun h => q15) (Tropic.fork q4 14 (fun h =>
                                                             Tropic.Op.sub q4 q12 q15) fun h => Tropic.Step.cost q4 q5))) }
                                                           have q17 := Tropic.spot_intro q4 q16 4 (Tropic.Step.cost q4 q12) 15 rfl rfl
                                                           have q18 := Tropic.Mag.rootMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 q12) (Scale.v z.G))
                                                           have q19 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18)
                                                           have q20 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 _ _ _ (@Tropic.Mag.ofOne q4 _ _ (@Tropic.spot_intro q4 _ 1 q8 15 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q17 q19)
                                                           have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q4 q16 6 q13 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 3 q11 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 11 q5 15 rfl rfl)
                                                             (Tropic.Op.subRow q4 q5 q11)
                                                           have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 12 _ 15 rfl rfl) q15 _ (@Tropic.spot_intro q4 q16 13 q15 15 rfl rfl) q11 _
                                                             (Tropic.spot_intro q4 q16 3 q11 15 rfl rfl) (@Tropic.Op.subRow q4 q11 q15)) _ (@Tropic.Lin.rzNeg q4 q16 _ (@Tropic.Lin.radd q4 q16 _ _
                                                             (@Tropic.spot_intro q4 q16 14 _ 15 rfl rfl) q15 _ (@Tropic.spot_intro q4 q16 13 q15 15 rfl rfl) q12 _ (Tropic.spot_intro q4 q16 5 q12 15 rfl rfl) (@Tropic.Op.subRow q4 q12 q15)))
                                                           have q24 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
                                                           have q27 := fun (q25 : ¬Tropic.Good q4 true false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _
                                                             (@Slack_growth _)) (Tropic.Step.sign_cover _ _ q25)
                                                           have q28 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q4 q16 11 q5 15 rfl rfl) (Classical.byContradiction q27)
                                                           have q29 := Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.spot (Nat.pow 15 11)) q28
                                                           have q30 := And.right (And.right (And.right (Slack_growth 0)))
                                                           have q31 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q11 q15)) (Tropic.Op.eqSub q4 q11 q15) q30
                                                           have q32 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q4 q16 12 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ true q31)
                                                           have q34 := @Iff.mp _ (Tropic.Good q4 false false (Tropic.Op.sub q4 q12 q15)) (Tropic.Op.eqSub q4 q12 q15) (And.left (And.right (Ej_trigger 0)))
                                                           have q35 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q4 q16 14 _ 15 rfl rfl) (Tropic.Step.of_zero _ _ false q34)
                                                           let q40 := Tropic.Step.two q4
                                                           have q42 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q4 q16 1 q8 15 rfl rfl)
                                                           have q43 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q4 q16 15 _ 15 rfl rfl) (Tropic.Mag.rootMark q4 q5)
                                                           have q44 := Tropic.Mag.ofUnit _ _ q5 _ q42
                                                           have q45 := @Nat.le_of_ble_eq_true (Nat.succ 0) 550000000 rfl
                                                           have q46 := @Iff.mp _ (¬Tropic.Cmp q4 q5 q11 q8) (@Iff.refl _) (Slack_gap q45)
                                                           have q50 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 15))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))))) 15 rfl rfl
                                                           have q52 := fun (q41 : Tropic.Cmp q4 q40 q11 q5) => have q47 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 3 q11 15 rfl rfl) _ _
                                                             (Tropic.spot_intro q4 q16 11 q5 15 rfl rfl) q41 (Tropic.Step.cmp_z _ _ _ _ q46) (Tropic.Mag.twoMark q4 q5) :); have q48 := (Tropic.Mag.plus _ _ _ _
                                                             (@Tropic.Mag.weak q4 q16 q5 q40 q5 _ (Tropic.spot_intro q4 q16 11 q5 15 rfl rfl) _ _ (@Tropic.spot_intro q4 q16 15 _ 15 rfl rfl) (@Tropic.Step.cost_lb q4 q5) q7
                                                             (@Tropic.Mag.twoMark q4 q5)) _ q47 :); have q49 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q44 _ q43) _ q48 :); have q51 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                             (Tropic.spot_intro q4 q16 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 3 q11 15 rfl rfl) q46 q9 _ q49 q50 :); (Tropic.Mag.finish _ _ q51 :)
                                                           have q53 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q4 q16 11 q5 15 rfl rfl) q52
                                                           have q58 := fun (q39 : ¬Tropic.Cmp q4 q40 q11 q13) => have q54 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q4 q16 6 q13 15 rfl rfl) q39 :);
                                                             have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) q53 (Tropic.Pack.spot (Nat.pow 15 6)) q54 :); have q56 := (Tropic.Lin.plus _ _ _ _ _
                                                             (@Tropic.Lin.ofZero q4 q16 _ q11 _ (@Tropic.Lin.rzNeg q4 q16 _ q22)) _ q55 :);
                                                             (Tropic.Lin.finish q4 q16 true q11 true (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro q4 q16 3 q11 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))) (Tropic.Pack.plus
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.spot (Nat.pow 15 6)))) q56 0 (@Tropic.checked q4 q16 _ 15 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q4 _ q11)
                                                             (@And.left _ _ (Slack_growth 0))) :)
                                                           have q59 := And.left (And.right (And.right (Slack_growth 550000000)))
                                                           have q60 := @Iff.mp _ (Tropic.Good q4 true true q13) (Tropic.Op.leSub q4 q5 q11) q59
                                                           have q62 := fun (q38 : Tropic.Good q4 true false q13) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) (Tropic.Step.cmp_z _ _ _ _ q46)
                                                             (Tropic.Step.sign_zero _ _ q38 q60)
                                                           have q64 := fun (q21 : ¬Tropic.Promo q4 true q13 q12) => have q33 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q4 q16 5 q12 15 rfl rfl) q21 :);
                                                             have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q33 (Tropic.Pack.spot (Nat.pow 15 14)) q35 :); have q37 := (Tropic.Lin.plus _ _ _ _
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) q32 _ q36 :);
                                                             (Tropic.Lin.finish q4 q16 true q13 false (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q4 q16 6 q13 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11))))
                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 12)) (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                (Nat.pow 15 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 14)) (Tropic.Pack.spot (Nat.pow 15 13))) (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 15 5))))))) (Tropic.Pack.spot (Nat.pow 15 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 12))) (Tropic.Pack.plus
                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.spot (Nat.pow 15 14))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q37) 0 (@Tropic.checked q4 q16 _ 15 rfl rfl) q62 :)
                                                           have q65 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64)
                                                           have q66 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) (Tropic.Step.cmp_z _ _ _ _ q46)
                                                           have q67 := Tropic.Mag.twoMark q4 (Tropic.Mag.join q4 (Tropic.Mag.join q4 q5 q12) (Scale.v z.G))
                                                           have q68 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q4 q16 5 q12 15 rfl rfl) _ _ q17 (Tropic.Step.cost_lb q4 q12) (Tropic.Step.cmp_link _ q40 _ _ q65 q66) q67
                                                           have q69 := Tropic.Mag.plus _ _ _ _ q68 _ (@Tropic.Mag.plus q4 q16 _ _ (@Tropic.Mag.weak q4 q16 _ q40 q13 _ (Tropic.spot_intro q4 q16 6 q13 15 rfl rfl) q12 _
                                                             (Tropic.spot_intro q4 q16 5 q12 15 rfl rfl) q65 q66 q67) _ (@Tropic.Mag.weak q4 q16 _ q40 q11 _ (Tropic.spot_intro q4 q16 3 q11 15 rfl rfl) q13 _
                                                             (Tropic.spot_intro q4 q16 6 q13 15 rfl rfl) (Classical.byContradiction q58) (Tropic.Step.cmp_z _ _ _ _ q46) q67))
                                                           have q70 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))))))) 15 rfl rfl
                                                           have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 3 q11 15 rfl rfl) q46 q9 _
                                                             (Tropic.Mag.plus _ _ _ _ q20 _ q69) q70
                                                           have q72 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
                                                           have q73 := @Iff.mp _ (¬Tropic.Cmp q4 q12 (Ej 50) q8) (@Iff.refl _) q72
                                                           have q74 := Tropic.spot_intro q4 q16 2 (Scale.v (EjS 50)) 15 rfl rfl
                                                           have q76 := Tropic.Lin.ofZero _ _ true q8 _ (@Tropic.Lin.rzPlus q4 q16 _ (@Tropic.Lin.rscale q4 q16 _ _ (@Tropic.spot_intro q4 q16 9 _ 15 rfl rfl) q8 _
                                                             (Tropic.spot_intro q4 q16 1 q8 15 rfl rfl) 1 2 (@Tropic.Op.castRow q4 2)) _ (@Tropic.Lin.radd q4 q16 _ _ (@Tropic.spot_intro q4 q16 10 _ 15 rfl rfl) _ _ q74 _ _
                                                             (@Tropic.spot_intro q4 q16 9 _ 15 rfl rfl) (@Tropic.Op.subRow q4 _ _)))
                                                           have q77 := Tropic.spot_intro q4 q16 10 (Tropic.Op.sub q4 2 (Scale.v (EjS 50))) 15 rfl rfl
                                                           have q78 := @Iff.mp _ (Tropic.Good q4 true true (Tropic.Op.sub q4 2 (Scale.v (EjS 50)))) (Tropic.Op.leSub q4 2 (Scale.v (EjS 50))) (Scale.two_le (EjS 50))
                                                           have q81 := fun (q75 : ¬Tropic.Promo q4 true q8 (Scale.v (EjS 50))) => have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))
                                                             (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q74 q75) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q77 q78) :);
                                                             (Tropic.Lin.finish q4 q16 true q8 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q4 q16 1 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 10))))) (Tropic.Lin.plus _ _ _ _ _ q76 _ q79) 1 (@Tropic.checked q4 q16 _ 15 rfl rfl)
                                                                (Tropic.Step.pos_one q4) :)
                                                           have q82 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q81)
                                                           have q83 := Tropic.Mag.weak _ _ _ _ _ _ q74 _ _ (Tropic.spot_intro q4 q16 1 q8 15 rfl rfl) (@Regime.high _ qi1) (Tropic.Step.cmp_link _ q40 _ _ q82 q9)
                                                             (@Tropic.Mag.rightMark q4 _ _ _ q18)
                                                           have q85 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q42)
                                                           have q88 := fun (q86 : Tropic.Good q4 false false q10) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q86)
                                                           have q93 := fun (q84 : Tropic.Cmp q4 q40 q10 q8) => have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q10 15 rfl rfl) _ _
                                                             (Tropic.spot_intro q4 q16 1 q8 15 rfl rfl) q84 q88 (Tropic.Mag.twoMark q4 q12) :); have q90 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q10 15 rfl rfl) _
                                                             (Tropic.Mag.plus _ _ _ _ q85 _ q89) (@Tropic.checked q4 q16 _ 15 rfl rfl) :); have q91 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 7 (Ej 50) 15 rfl rfl) _ _
                                                             (Tropic.spot_intro q4 q16 1 q8 15 rfl rfl) (@And.right _ _ (@EjS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q73) q90 :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                             (Tropic.spot_intro q4 q16 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 7 (Ej 50) 15 rfl rfl) q73 q9 _ q91 (@Tropic.checked q4 q16 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q92 :)
                                                           have q94 := Tropic.Mag.weak _ _ _ q40 _ _ (Tropic.spot_intro q4 q16 0 q10 15 rfl rfl) _ _ q74 (Tropic.Step.cost_ub _ _ q93) q88 q67
                                                           have q95 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q4 q16 _ _ (@Tropic.Mag.negUnit q4 q16 _ q42)) _ (Tropic.Mag.plus _ _ _ _ q83 _ q94)
                                                           have q96 := Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q4 q16 0 q10 15 rfl rfl) _ q95 (@Tropic.checked q4 q16 _ 15 rfl rfl)
                                                           have q97 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q4 q16 7 (Ej 50) 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 1 q8 15 rfl rfl) (@And.right _ _ (@EjS_cmp _))
                                                             (Tropic.Step.cmp_z _ _ _ _ q73) q96
                                                           have q98 := Tropic.checked q4 q16 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))))) 15 rfl rfl
                                                           have q99 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q8 15 rfl rfl) _ _ (Tropic.spot_intro q4 q16 7 (Ej 50) 15 rfl rfl) q73 q9 _ q97 q98
                                                           have q100 := Tropic.spot_intro q4 q16 8 (Scale.v menuScale) 15 rfl rfl
                                                           have q103 := fun (q1 : ¬menuScale ≤ z.G) => have q101 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q4 q16 1 q8 15 rfl rfl) _ _ q100 q1 q9 _
                                                             (@Tropic.Mag.weak q4 q16 _ q5 _ _ q100 q8 _ (Tropic.spot_intro q4 q16 1 q8 15 rfl rfl) (@And.left _ _ (@SlackS_cmp _)) (@Tropic.Step.cmp_z q4 _ _ q8 q1)
                                                             (@Tropic.Mag.leftMark q4 _ q5 q12 (Tropic.Mag.leftMark _ _ _ _ q18))) (@Tropic.checked q4 q16 _ 15 rfl rfl) :); have q102 := (Tropic.Mag.joinOut _ _ _ _
                                                             (Tropic.Mag.joinOut _ _ _ _ q71 q99) q101 :); (Tropic.Mag.finish _ _ q102 :)
                                                           exact Classical.byContradiction q103))

/-- Seats over a Job, to splice and evaluate at cuts. -/
structure Seat where
  X : m.C.Obj
  guardMap : p.guards → (X ⟶ₕ X)
  src : p.tests → m.C.Obj
  tube : ∀ j, src j ⟶ₕ X.pow p.K
  bare : Bare X
  bare_src : ∀ j, Bare (src j)
  epi : ∀ j, (tube j).Surjective
  guards_ok : Legal guardMap
  src_ok : Legal src
  tube_ok : Legal tube

namespace Seat

instance : Law p.Seat (lawTarget (Σ X : m.C.Obj, (p.guards → (X ⟶ₕ X)) ×
    (Σ S : p.tests → m.C.Obj, ∀ j, S j ⟶ₕ X.pow p.K))) :=
  Law.pull (β := Σ X : m.C.Obj, (p.guards → (X ⟶ₕ X)) ×
    (Σ S : p.tests → m.C.Obj, ∀ j, S j ⟶ₕ X.pow p.K))
    (fun s => ⟨s.X,s.guardMap,s.src,s.tube⟩)

instance : AllLegal p.Seat :=
  ⟨fun s i => ⟨legal_all s.X i,s.guards_ok i,s.src_ok i,s.tube_ok i⟩⟩

theorem legal_mk : Legal (@mk z _ m p) := by
  suffices h : ∀ (I : Probe) (x : NSA.Obj.El ↑I → HX.Obj m.C), Plot (α := fun i => HX.Obj m.C) (S := Space.prod (internalSpace Dyn) (Space.prod m.C.zoneSpace m.C.zoneSpace)) x → ∀ (x_1 : (i : NSA.Obj.El ↑I) → NSA.Obj.El p.guards → Hom (x i)
    (x i)), Plot (α := fun i => NSA.Obj.El p.guards → Hom (x i) (x i)) (S := Space.hom (internalSpace Dyn) m.C.zoneSpace) x_1 → ∀ (x_2 : NSA.Obj.El ↑I → NSA.Obj.El p.tests → HX.Obj m.C), Plot (α := fun i => NSA.Obj.El p.tests → HX.Obj m.C)
    (S := Space.hom (internalSpace Dyn) (Space.prod (internalSpace Dyn) (Space.prod m.C.zoneSpace m.C.zoneSpace))) x_2 → ∀ (x_3 : (i : NSA.Obj.El ↑I) → (j : NSA.Obj.El p.tests) → Hom (x_2 i j) (Obj.pow (x i) p.K)), Plot (α := fun i =>
    (j : NSA.Obj.El p.tests) → Hom (x_2 i j) (Obj.pow (x i) p.K)) (S := Space.hom (internalSpace Dyn) m.C.zoneSpace) x_3 → ∀ (x_4 : ∀ (i : NSA.Obj.El ↑I), Bare (x i)), Plot (α := fun i => Bare (x i))
    (S := trivialSpace Unit) x_4 → ∀ (x_5 : ∀ (i : NSA.Obj.El ↑I) (j : NSA.Obj.El p.tests), Bare (x_2 i j)), Plot (α := fun i => ∀ (j : NSA.Obj.El p.tests), Bare (x_2 i j)) (S := trivialSpace Unit) x_5 → ∀ (x_6 : ∀ (i : NSA.Obj.El ↑I)
    (j : NSA.Obj.El p.tests), Hom.Surjective (x_3 i j)), Plot (α := fun i => ∀ (j : NSA.Obj.El p.tests), Hom.Surjective (x_3 i j)) (S := trivialSpace Unit) x_6 → ∀ (x_7 : ∀ (i : NSA.Obj.El ↑I), Legal (x_1 i)), Plot (α := fun i => Legal
    (x_1 i)) (S := trivialSpace Unit) x_7 → ∀ (x_8 : ∀ (i : NSA.Obj.El ↑I), Legal (x_2 i)), Plot (α := fun i => Legal (x_2 i)) (S := trivialSpace Unit) x_8 → ∀ (x_9 : ∀ (i : NSA.Obj.El ↑I), Legal (x_3 i)), Plot (α := fun i => Legal (x_3 i))
    (S := trivialSpace Unit) x_9 → Plot (α := fun i => Seat p) (S := lawTarget ((X : HX.Obj m.C) × (NSA.Obj.El p.guards → Hom X X) × (S : NSA.Obj.El p.tests → HX.Obj m.C) × ((j : NSA.Obj.El p.tests) → Hom (S j) (Obj.pow X p.K)))) fun i =>
    { X := x i, guardMap := x_1 i, src := x_2 i, tube := x_3 i, bare := x_4 i, bare_src := x_5 i, epi := x_6 i, guards_ok := x_7 i, src_ok := x_8 i, tube_ok := x_9 i } from fun I => plot_fun (α := fun i => HX.Obj m.C) (β := fun i x =>
    (guardMap : NSA.Obj.El p.guards → Hom x x) → (src : NSA.Obj.El p.tests → HX.Obj m.C) → (tube : (j : NSA.Obj.El p.tests) → Hom (src j) (Obj.pow x p.K)) → Bare x → (∀ (j : NSA.Obj.El p.tests), Bare
    (src j)) → (∀ (j : NSA.Obj.El p.tests), Hom.Surjective (tube j)) → Legal guardMap → Legal src → Legal tube → Seat p) fun J r x a => plot_fun (α := fun i => NSA.Obj.El p.guards → Hom (x i) (x i)) (β := fun i x_1 =>
    (src : NSA.Obj.El p.tests → HX.Obj m.C) → (tube : (j : NSA.Obj.El p.tests) → Hom (src j) (Obj.pow (x i) p.K)) → Bare (x i) → (∀ (j : NSA.Obj.El p.tests), Bare (src j)) → (∀ (j : NSA.Obj.El p.tests), Hom.Surjective
    (tube j)) → Legal x_1 → Legal src → Legal tube → Seat p) fun J_1 r x_1 a_1 => plot_fun (α := fun i => NSA.Obj.El p.tests → HX.Obj m.C) (β := fun i x_2 => (tube : (j : NSA.Obj.El p.tests) → Hom (x_2 j) (Obj.pow (x
    (ieval r i)) p.K)) → Bare (x (ieval r i)) → (∀ (j : NSA.Obj.El p.tests), Bare
    (x_2 j)) → (∀ (j : NSA.Obj.El p.tests), Hom.Surjective (tube j)) → Legal (x_1 i) → Legal x_2 → Legal tube → Seat p) fun J_2 r_1 x_2 a_2 => plot_fun (α := fun i => (j : NSA.Obj.El p.tests) → Hom (x_2 i j) (Obj.pow (x (ieval r (ieval r_1 i))) p.K)) (β := fun i x_3 => Bare (x (ieval r (ieval r_1 i))) → (∀ (j : NSA.Obj.El p.tests), Bare (x_2 i j)) → (∀ (j : NSA.Obj.El p.tests), Hom.Surjective (x_3 j)) → Legal (α := NSA.Obj.El p.guards → Hom (x (ieval r (ieval r_1 i))) (x (ieval r (ieval r_1 i)))) (x_1 (ieval r_1 i)) → Legal (x_2 i) → Legal x_3 → Seat p) fun J_3 r_2 x_3 a_3 => plot_fun (α := fun i => Bare (x (ieval r (ieval r_1 (ieval r_2 i))))) (β := fun i x_4 => (∀ (j : NSA.Obj.El p.tests), Bare (x_2 (ieval r_2 i) j)) → (∀ (j : NSA.Obj.El p.tests), Hom.Surjective (x_3 i j)) → Legal (α := NSA.Obj.El p.guards → Hom (x (ieval r (ieval r_1 (ieval r_2 i)))) (x (ieval r (ieval r_1 (ieval r_2 i))))) (x_1 (ieval r_1 (ieval r_2 i))) → Legal (x_2 (ieval r_2 i)) → Legal (x_3 i) → Seat p) fun J_4 r_3 x_4 a_4 => plot_fun (α := fun i => ∀ (j : NSA.Obj.El p.tests), Bare (x_2 (ieval r_2 (ieval r_3 i)) j)) (β := fun i x_5 => (∀ (j : NSA.Obj.El p.tests), Hom.Surjective (X := x_2 (ieval r_2 (ieval r_3 i)) j) (x_3 (ieval r_3 i) j)) → Legal (α := NSA.Obj.El p.guards → Hom (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 i)))) → Legal (x_2 (ieval r_2 (ieval r_3 i))) → Legal (α := (j : NSA.Obj.El p.tests) → Hom (x_2 (ieval r_2 (ieval r_3 i)) j) (Obj.pow (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i))))) p.K)) (x_3 (ieval r_3 i)) → Seat p) fun J_5 r_4 x_5 a_5 => plot_fun (α := fun i => ∀ (j : NSA.Obj.El p.tests), Hom.Surjective (X := x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))) j) (x_3 (ieval r_3 (ieval r_4 i)) j)) (β := fun i x_6 => Legal (α := NSA.Obj.El p.guards → Hom (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i))))) → Legal (x_2 (ieval r_2 (ieval r_3 (ieval r_4 i)))) → Legal (α := (j : NSA.Obj.El p.tests) → Hom (x_2 (ieval r_2 (ieval r_3 (ieval r_4 i))) j) (Obj.pow (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 i)))))) p.K)) (x_3 (ieval r_3 (ieval r_4 i))) → Seat p) fun J_6 r_5 x_6 a_6 => plot_fun (α := fun i => Legal (α := NSA.Obj.El p.guards → Hom (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) (β := fun i x_7 => Legal (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))) → Legal (α := (j : NSA.Obj.El p.tests) → Hom (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))) j) (Obj.pow (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i))))))) p.K)) (x_3 (ieval r_3 (ieval r_4 (ieval r_5 i)))) → Seat p) fun J_7 r_6 x_7 a_7 => plot_fun
    (α := fun i => Legal (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i))))))) (β := fun i x_8 => Legal (α := (j : NSA.Obj.El p.tests) → Hom (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i))))) j) (Obj.pow (x
      (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i)))))))) p.K)) (x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i))))) → Seat p) fun J_8 r_7 x_8 a_8 => plot_fun (α := fun i => Legal
      (α := (j : NSA.Obj.El p.tests) → Hom (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 i)))))) j) (Obj.pow (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 i))))))))) p.K))
      (x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 i))))))) (β := fun i x => Seat p) fun J_9 r_8 x_9 a_9 => h J_9 (fun j => x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7
      (ieval r_8 j)))))))))) (Plot.reindex (α := fun j => HX.Obj m.C) (Plot.reindex (α := fun j => HX.Obj m.C) (Plot.reindex (α := fun j => HX.Obj m.C) (Plot.reindex (α := fun j => HX.Obj m.C) (Plot.reindex (α := fun j => HX.Obj m.C)
      (Plot.reindex (α := fun j => HX.Obj m.C) (Plot.reindex (α := fun j => HX.Obj m.C) (Plot.reindex (α := fun j => HX.Obj m.C) (Plot.reindex (α := fun i => HX.Obj m.C) a r) r_1) r_2) r_3) r_4) r_5) r_6) r_7) r_8) (fun j => x_1 (ieval r_1
      (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 j))))))))) (Plot.reindex (α := fun j => NSA.Obj.El p.guards → Hom (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6
      (ieval r_7 j))))))))) (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 j)))))))))) (Plot.reindex (α := fun j => NSA.Obj.El p.guards → Hom (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4
      (ieval r_5 (ieval r_6 j)))))))) (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 j))))))))) (Plot.reindex (α := fun j => NSA.Obj.El p.guards → Hom (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4
      (ieval r_5 j))))))) (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j)))))))) (Plot.reindex (α := fun j => NSA.Obj.El p.guards → Hom (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j)))))) (x (ieval r
      (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))))) (Plot.reindex (α := fun j => NSA.Obj.El p.guards → Hom (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j)))))) (Plot.reindex
      (α := fun j => NSA.Obj.El p.guards → Hom (x (ieval r (ieval r_1 (ieval r_2 j)))) (x (ieval r (ieval r_1 (ieval r_2 j))))) (Plot.reindex (α := fun j => NSA.Obj.El p.guards → Hom (x (ieval r (ieval r_1 j))) (x (ieval r (ieval r_1 j))))
      (Plot.reindex (α := fun i => NSA.Obj.El p.guards → Hom (x (ieval r i)) (x (ieval r i))) a_1 r_1) r_2) r_3) r_4) r_5) r_6) r_7) r_8) (fun j => x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 j))))))))
      (Plot.reindex
    (α := fun j => NSA.Obj.El p.tests → HX.Obj m.C) (Plot.reindex (α := fun j => NSA.Obj.El p.tests → HX.Obj m.C) (Plot.reindex (α := fun j => NSA.Obj.El p.tests → HX.Obj m.C) (Plot.reindex (α := fun j => NSA.Obj.El p.tests → HX.Obj m.C)
      (Plot.reindex (α := fun j => NSA.Obj.El p.tests → HX.Obj m.C) (Plot.reindex (α := fun j => NSA.Obj.El p.tests → HX.Obj m.C) (Plot.reindex (α := fun i =>
      NSA.Obj.El p.tests → HX.Obj m.C) a_2 r_2) r_3) r_4) r_5) r_6) r_7) r_8) (fun j => x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 j))))))) (Plot.reindex (α := fun j => (j_1 : NSA.Obj.El p.tests) → Hom (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 j)))))) j_1) (Obj.pow (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 j))))))))) p.K)) (Plot.reindex (α := fun j => (j_1 : NSA.Obj.El p.tests) → Hom (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 j))))) j_1) (Obj.pow (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 j)))))))) p.K)) (Plot.reindex (α := fun j => (j_1 : NSA.Obj.El p.tests) → Hom (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j)))) j_1) (Obj.pow (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j))))))) p.K)) (Plot.reindex (α := fun j => (j_1 : NSA.Obj.El p.tests) → Hom (x_2 (ieval r_2 (ieval r_3 (ieval r_4 j))) j_1) (Obj.pow (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j)))))) p.K)) (Plot.reindex (α := fun j => (j_1 : NSA.Obj.El p.tests) → Hom (x_2 (ieval r_2 (ieval r_3 j)) j_1) (Obj.pow (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 j))))) p.K)) (Plot.reindex (α := fun i => (j : NSA.Obj.El p.tests) → Hom (x_2 (ieval r_2 i) j) (Obj.pow (x (ieval r (ieval r_1 (ieval r_2 i)))) p.K)) a_3 r_3) r_4) r_5) r_6) r_7) r_8) (fun j => x_4 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 j)))))) (Plot.reindex (α := fun j => Bare (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 j)))))))))) (Plot.reindex (α := fun j => Bare (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 j))))))))) (Plot.reindex (α := fun j => Bare (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j)))))))) (Plot.reindex (α := fun j => Bare (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 j))))))) (Plot.reindex (α := fun i => Bare (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 i)))))) a_4 r_4) r_5) r_6) r_7) r_8) (fun j => x_5 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 j))))) (Plot.reindex (α := fun j => ∀ (j_1 : NSA.Obj.El p.tests), Bare (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 j)))))) j_1)) (Plot.reindex (α := fun j => ∀ (j_1 : NSA.Obj.El p.tests), Bare (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 j))))) j_1)) (Plot.reindex (α := fun j => ∀ (j_1 : NSA.Obj.El p.tests), Bare (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 j)))) j_1)) (Plot.reindex (α := fun i => ∀ (j : NSA.Obj.El p.tests), Bare (x_2
    (ieval r_2 (ieval r_3 (ieval r_4 i))) j)) a_5 r_5) r_6) r_7) r_8) (fun j => x_6 (ieval r_6 (ieval r_7 (ieval r_8 j)))) (Plot.reindex (α := fun j => ∀ (j_1 : NSA.Obj.El p.tests), Hom.Surjective (X := x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 j)))))) j_1) (x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 j))))) j_1)) (Plot.reindex (α := fun j => ∀ (j_1 : NSA.Obj.El p.tests), Hom.Surjective (X := x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 j))))) j_1) (x_3 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 j)))) j_1)) (Plot.reindex (α := fun i => ∀ (j : NSA.Obj.El p.tests), Hom.Surjective (X := x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 i)))) j) (x_3 (ieval r_3 (ieval r_4 (ieval r_5 i))) j)) a_6 r_6) r_7) r_8) (fun j => x_7 (ieval r_7 (ieval r_8 j))) (Plot.reindex (α := fun j => Legal (α := NSA.Obj.El p.guards → Hom (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 j))))))))) (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 j)))))))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 j))))))))) (Plot.reindex (α := fun i => Legal (α := NSA.Obj.El p.guards → Hom (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i)))))))) (x (ieval r (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i))))))))) (x_1 (ieval r_1 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 i)))))))) a_7 r_7) r_8) (fun j => x_8 (ieval r_8 j)) (Plot.reindex (α := fun i => Legal (x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 i)))))))) a_8 r_8) x_9 a_9
  refine fun I x hx g hg s hs t ht b hb u hu v hv y hy n hn a ha =>
    (?_ : Plot (α := fun i => Seat p) (S := lawTarget ((X : HX.Obj m.C) × (NSA.Obj.El p.guards → Hom X X) × (S : NSA.Obj.El p.tests → HX.Obj m.C) × ((j : NSA.Obj.El p.tests) → Hom (S j) (Obj.pow X p.K)))) fun i =>
       { X := x i, guardMap := g i, src := s i, tube := t i, bare := b i, bare_src := u i, epi := v i, guards_ok := y i, src_ok := n i, tube_ok := a i })
  exact ⟨hx,hg,hs,ht⟩

theorem legal_X : Legal (@X z _ m p) := legal_fun fun _ _ h => h.1
theorem legal_guardMap : Legal (@guardMap z _ m p) := legal_fun fun _ _ h => h.2.1
theorem legal_src : Legal (@src z _ m p) := legal_fun fun _ _ h => h.2.2.1
theorem legal_tube : Legal (@tube z _ m p) := legal_fun fun _ _ h => h.2.2.2

end Seat

/-- Original stock. -/
abbrev base : p.Seat where
  X := p.V
  guardMap := p.guardMap
  src := p.src
  tube := p.tube
  bare := p.ok.bareV
  bare_src := p.ok.bare_src
  epi := p.ok.epi
  guards_ok := p.ok.legal_guard
  src_ok := p.ok.legal_src
  tube_ok := p.ok.legal_tube

variable {p}

/-- Powers of a seat. -/
abbrev Seat.pow (a : p.Seat) (I : NSA.Obj.{0}) [z.G.Small I] : p.Seat where
  X := a.X.pow I
  guardMap i := (a.guardMap i).pow I
  src j := (a.src j).pow I
  tube j := tubePow (a.tube j)
  bare := a.bare.pow I
  bare_src j := (a.bare_src j).pow I
  epi j := (a.X.powSwap ..).surjective.comp (by
    rw [← Hom.range_eq_top_iff,Hom.pow_range,(a.epi j).range]
    exact HX.Obj.Sub.pi_top (by exact fun I_1 => plot_fun fun J r x a_1 => legal_auto (Obj.pow a.X p.K) J))
  guards_ok := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_pow J) (legal_auto a.X J)) (legal_auto a.X J)) (Plot.app (Plot.app (legal_guardMap p J) (legal_auto a J)) a_1))
                    (legal_auto I J)) (plot_proof fun i => ‹Scale.Small z.G I›)
  src_ok := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Obj.legal_pow J) (Plot.app (Plot.app (legal_src p J) (legal_auto a J)) a_1)) (legal_auto I J)) (plot_proof fun i => ‹Scale.Small z.G I›)
  tube_ok := by exact fun I_1 => plot_fun fun J r x a_1 => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_tubePow J) (legal_auto a.X J)) (Plot.app (Plot.app (legal_src p J) (legal_auto a J)) a_1))
                  (legal_auto p.K J)) (legal_auto I J)) (plot_proof fun i => p.small)) (plot_proof fun i => ‹Scale.Small z.G I›)) (Plot.app (Plot.app (legal_tube p J) (legal_auto a J)) a_1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem Seat.legal_pow : Legal (@Seat.pow z _ m p) := by unfold Seat.pow; (set_option backward.isDefEq.respectTransparency false in
                                                                                    rename_i qi1
                                                                                    have q6 := Input.instLightGMarks z
                                                                                    let q7 := m.C
                                                                                    let q8 := p.guards
                                                                                    let q9 := p.tests
                                                                                    let q10 := p.K
                                                                                    have q11 := @Request.small z m p.toRequest
                                                                                    let q12 := q7.zoneSpace
                                                                                    let q13 := Space.prod (internalSpace Dyn) (Space.prod q12 q12)
                                                                                    let q14 := internalSpace Dyn
                                                                                    let q15 := fun (a : NSA.Obj.El q9) => HX.Obj q7
                                                                                    let q16 := lawTarget ((X : HX.Obj q7) × (NSA.Obj.El q8 → Hom X X) × (S : NSA.Obj.El q9 → HX.Obj q7) × ((j : NSA.Obj.El q9) → Hom (S j) (Obj.pow X q10)))
                                                                                    have q194 := fun (q191 : Seat p) (q192 : Obj) [q193 : Scale.Small z.G q192] => @Bare.pow _ _ _ (@bare _ qi1 m p q191) _ q193
                                                                                    have q200 := fun (q195 : Seat p) (q196 : Obj) [q197 : Scale.Small z.G q196] (q198 : NSA.Obj.El q9) => @Bare.pow _ _ _ (@bare_src _ qi1 m p q195 q198) _ q197
                                                                                    have q223 : (∀ (q201 : Seat p) (q202 : Obj) [q203 : Scale.Small z.G q202] (q204 : NSA.Obj.El q9), Hom.Surjective (Hom.comp (Obj.powSwap q201.X q10 q202).hom
                                                                                      (Hom.pow (q201.tube q204) q202))) := fun (q201 : Seat p) (q202 : Obj) [q203 : Scale.Small z.G q202] (q204 : NSA.Obj.El q9) =>
                                                                                      let q205 := (Obj.pow q201.X q10 :); have q206 := (@Obj.Iso.surjective z.G (Input.sig z) q7 (Obj.pow q205 q202) (Obj.pow (Obj.pow q201.X q202) q10)
                                                                                      (Obj.powSwap q201.X q10 q202) :); have q207 := (@Hom.range_eq_top_iff z.G (Input.sig z) q7 (Obj.pow (q201.src q204) q202) (Obj.pow q205 q202) (Hom.pow
                                                                                      (q201.tube q204) q202) :); have q208 := (@congrArg _ Prop _ _ (fun _a => _a) (Eq.symm (propext q207)) :); have q209 := (@Hom.pow_range _
                                                                                      (Input.sig z) q7 _ (q201.src q204) q205 q203 (q201.tube q204) :); have q210 := (id (@congrArg _ Prop _ _ (fun _a => _a = ⊤) q209) :);
                                                                                      have q211 := (@congrArg _ Prop _ _ (fun _a => Obj.Sub.pow _a q202 = ⊤) (Hom.Surjective.range (@epi _ qi1 m p q201 q204)) :); have q220 := (fun
                                                                                      (q212 : Probe) => have q218 := (fun (q213 : Probe) (q214 : NSA.Obj.El (Arr q213.obj q212.obj)) (q215 : NSA.Obj.El q213.obj → NSA.Obj.El q202)
                                                                                      (q216 : Plot q215) => @legal_auto _ _ _ (@Obj.instAllLegal z.G (Input.sig z) q7) q205 q213 :); (@plot_fun q212 (fun i => NSA.Obj.El q202) (fun i x =>
                                                                                      HX.Obj q7) q14 q13 (fun i => instLawElInternalSpaceDyn q202) (fun i x => Obj.instLawProdInternalSpaceDynZoneSpace) (fun i x => q205) q218 :) :);
                                                                                      have q221 := (Eq.mpr (id q211) (@Obj.Sub.pi_top _ _ _ _ q203 _ q220) :); (Hom.Surjective.comp q206 (Eq.mpr (id q208) (Eq.mpr q210 q221)) :)
                                                                                    have q242 := fun (q224 : Seat p) (q225 : Obj) [q226 : Scale.Small z.G q225] (q227 : Probe) => have q240 := (fun (q228 : Probe) (q229 : NSA.Obj.El
                                                                                      (Arr q228.obj q227.obj)) (q230 : NSA.Obj.El q228.obj → NSA.Obj.El q8) (q231 : Plot q230) => have q232 := (@legal_auto _ _ _ (@Obj.instAllLegal z.G
                                                                                      (Input.sig z) q7) q224.X q228 :); have q233 := (Plot.app (@Hom.legal_pow z.G (Input.sig z) q7 q228) q232 :); have q234 := (@legal_auto _ _ _
                                                                                      (@instAllLegal _ qi1 m p) q224 q228 :); have q235 := (Plot.app (Plot.app (@legal_guardMap _ qi1 m p q228) q234) q231 :); have q236 := (Plot.app (Plot.app
                                                                                      (Plot.app q233 q232) q235) (@legal_auto _ _ _ indexAllLegal q225 q228) :); have q238 := (plot_proof (fun (q237 : NSA.Obj.El q228.obj) => q226) :);
                                                                                      (@Plot.app _ _ _ _ _ _ _ _ q236 (fun (q237 : NSA.Obj.El q228.obj) => q226) q238 :) :);
                                                                                      (@plot_fun q227 (fun i => NSA.Obj.El q8) (fun i x => Hom (Obj.pow q224.X q225) (Obj.pow q224.X q225)) q14 q12 (fun i => instLawElInternalSpaceDyn q8)
                                                                                         (fun i x => Hom.instLawZoneSpace) (fun i i_1 => Hom.pow (q224.guardMap i_1) q225) q240 :)
                                                                                    have q260 := fun (q243 : Seat p) (q244 : Obj) [q245 : Scale.Small z.G q244] (q246 : Probe) => have q258 := (fun (q247 : Probe) (q248 : NSA.Obj.El
                                                                                      (Arr q247.obj q246.obj)) (q249 : NSA.Obj.El q247.obj → NSA.Obj.El q9) (q250 : Plot q249) => have q251 := (@legal_auto _ _ _
                                                                                      (@instAllLegal _ qi1 m p) q243 q247 :); have q252 := (Plot.app (Plot.app (@legal_src _ qi1 m p q247) q251) q250 :); have q253 := (Plot.app
                                                                                      (@Obj.legal_pow z.G (Input.sig z) q7 q247) q252 :); have q254 := (Plot.app q253 (@legal_auto _ _ _ indexAllLegal q244 q247) :); have q256 := (plot_proof
                                                                                      (fun (q255 : NSA.Obj.El q247.obj) => q245) :); (@Plot.app _ _ _ _ _ _ _ _ q254 (fun (q255 : NSA.Obj.El q247.obj) => q245) q256 :) :);
                                                                                      (@plot_fun q246 (fun i => NSA.Obj.El q9) (fun i => q15) q14 q13 (fun i => instLawElInternalSpaceDyn q9) (fun i x =>
                                                                                         Obj.instLawProdInternalSpaceDynZoneSpace) (fun i j => Obj.pow (q243.src j) q244) q258 :)
                                                                                    have q284 := fun (q261 : Seat p) (q262 : Obj) [q263 : Scale.Small z.G q262] (q264 : Probe) => have q282 := (fun (q265 : Probe) (q266 : NSA.Obj.El
                                                                                      (Arr q265.obj q264.obj)) (q267 : NSA.Obj.El q265.obj → NSA.Obj.El q9) (q268 : Plot q267) => have q269 := (@legal_auto _ _ _ (@Obj.instAllLegal z.G
                                                                                      (Input.sig z) q7) q261.X q265 :); have q270 := (@legal_auto _ _ _ (@instAllLegal _ qi1 m p) q261 q265 :); have q271 := (Plot.app (Plot.app
                                                                                      (@legal_src _ qi1 m p q265) q270) q268 :); have q272 := (Plot.app (Plot.app (@legal_tubePow z m q265) q269) q271 :); have q273 := (Plot.app q272
                                                                                      (@legal_auto _ _ _ indexAllLegal q10 q265) :); have q274 := (Plot.app q273 (@legal_auto _ _ _ indexAllLegal q262 q265) :); have q276 := (plot_proof (fun
                                                                                      (q275 : NSA.Obj.El q265.obj) => q11) :); have q277 := (@Plot.app _ _ _ _ _ _ _ _ q274 (fun (q275 : NSA.Obj.El q265.obj) => q11) q276 :);
                                                                                      have q279 := (plot_proof (fun (q278 : NSA.Obj.El q265.obj) => q263) :); have q280 := (@Plot.app _ _ _ _ _ _ _ _ q277 (fun (q278 : NSA.Obj.El q265.obj) =>
                                                                                      q263) q279 :); have q281 := (Plot.app (Plot.app (@legal_tube _ qi1 m p q265) q270) q268 :); (Plot.app q280 q281 :) :);
                                                                                      (@plot_fun q264 (fun i => NSA.Obj.El q9) (fun i x => Hom (Obj.pow (q261.src x) q262) (Obj.pow (Obj.pow q261.X q262) q10)) q14 q12 (fun i =>
                                                                                         instLawElInternalSpaceDyn q9) (fun i x => Hom.instLawZoneSpace) (fun i j => tubePow (q261.tube j)) q282 :)
                                                                                    let q287 := Space.hom (trivialSpace Unit) q16
                                                                                    exact fun (q1 : Probe) => have q289 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → Seat p) (q5 : Plot q4) =>
                                                                                      have q286 := (fun (q17 : Probe) (q18 : NSA.Obj.El (Arr q17.obj q2.obj)) (q19 : NSA.Obj.El.{3} (Probe.obj q17) → Obj.{0}) (q20 : Plot q19) =>
                                                                                      have q190 := (fun (q21 : Probe) (q22 : NSA.Obj.El (Arr q21.obj q17.obj)) (q23 : ∀ (j : NSA.Obj.El q21.obj), Scale.Small z.G (q19 (ieval q22 j)))
                                                                                      (q24 : Plot q23) => have q25 := (Plot.app (@legal_ieval_const q21.obj q17.obj q22 q21) (plot_id q21) :); have q26 := (Plot.app
                                                                                      (@legal_ieval_const q17.obj q2.obj q18 q21) q25 :); have q27 := (Plot.app (@legal_X _ qi1 m p q21) (Plot.app (Plot.asLegal q5 q21) q26) :);
                                                                                      have q28 := (Plot.app (@Obj.legal_pow z.G (Input.sig z) q7 q21) q27 :); have q29 := (Plot.app q28 (Plot.app (Plot.asLegal q20 q21) q25) :);
                                                                                      have q31 := (plot_proof (fun (q30 : NSA.Obj.El q21.obj) => q23 q30) :); have q32 := (@Plot.app _ _ _ _ _ _ _ _ q29 (fun (q30 : NSA.Obj.El q21.obj) =>
                                                                                      q23 q30) q31 :); have q47 := (fun (q33 : Probe) (q34 : NSA.Obj.El (Arr q33.obj q21.obj)) (q35 : NSA.Obj.El q33.obj → NSA.Obj.El q8) (q36 : Plot q35) =>
                                                                                      have q37 := (Plot.app (@legal_ieval_const q33.obj q21.obj q34 q33) (plot_id q33) :); have q38 := (Plot.app
                                                                                      (@legal_ieval_const q21.obj q17.obj q22 q33) q37 :); have q39 := (Plot.app (@legal_ieval_const q17.obj q2.obj q18 q33) q38 :); have q40 := (Plot.app
                                                                                      (@legal_X _ qi1 m p q33) (Plot.app (Plot.asLegal q5 q33) q39) :); have q41 := (Plot.app (@Hom.legal_pow z.G (Input.sig z) q7 q33) q40 :);
                                                                                      have q42 := (Plot.app (@legal_guardMap _ qi1 m p q33) (Plot.app (Plot.asLegal q5 q33) q39) :); have q43 := (Plot.app (Plot.app (Plot.app q41 q40)
                                                                                      (Plot.app q42 q36)) (Plot.app (Plot.asLegal q20 q33) q38) :); have q45 := (fun (q44 : NSA.Obj.El q33.obj) => q23 (ieval q34 q44) :);
                                                                                      (@Plot.app _ _ _ _ _ _ _ _ q43 q45 (@plot_proof q33 _ q45) :) :); have q48 := (@plot_fun q21 (fun i => NSA.Obj.El q8) (fun i x => Hom (Obj.pow (q4
                                                                                      (ieval q18 (ieval q22 i))).X (q19 (ieval q22 i))) (Obj.pow (q4 (ieval q18 (ieval q22 i))).X (q19 (ieval q22 i)))) q14 q12 (fun i =>
                                                                                      instLawElInternalSpaceDyn q8) (fun i x => Hom.instLawZoneSpace) (fun i i_1 => Hom.pow ((q4 (ieval q18 (ieval q22 i))).guardMap i_1) (q19
                                                                                      (ieval q22 i))) q47 :); have q49 := (Plot.app (Plot.app (@legal_mk _ qi1 m p q21) q32) q48 :); have q63 := (fun (q50 : Probe) (q51 : NSA.Obj.El
                                                                                      (Arr q50.obj q21.obj)) (q52 : NSA.Obj.El q50.obj → NSA.Obj.El q9) (q53 : Plot q52) => have q54 := (Plot.app (@legal_ieval_const q50.obj q21.obj q51 q50)
                                                                                      (plot_id q50) :); have q55 := (Plot.app (@legal_ieval_const q21.obj q17.obj q22 q50) q54 :); have q56 := (Plot.app
                                                                                      (@legal_ieval_const q17.obj q2.obj q18 q50) q55 :); have q57 := (Plot.app (@legal_src _ qi1 m p q50) (Plot.app (Plot.asLegal q5 q50) q56) :);
                                                                                      have q58 := (Plot.app (@Obj.legal_pow z.G (Input.sig z) q7 q50) (Plot.app q57 q53) :); have q59 := (Plot.app q58 (Plot.app (Plot.asLegal q20 q50) q55) :);
                                                                                      have q61 := (fun (q60 : NSA.Obj.El q50.obj) => q23 (ieval q51 q60) :); (@Plot.app _ _ _ _ _ _ _ _ q59 q61 (@plot_proof q50 _ q61) :) :);
                                                                                      have q64 := (@plot_fun q21 (fun i => NSA.Obj.El q9) (fun i => q15) q14 q13 (fun i => instLawElInternalSpaceDyn q9) (fun i x =>
                                                                                      Obj.instLawProdInternalSpaceDynZoneSpace) (fun i j => Obj.pow ((q4 (ieval q18 (ieval q22 i))).src j) (q19 (ieval q22 i))) q63 :); have q84 := (fun
                                                                                      (q65 : Probe) (q66 : NSA.Obj.El (Arr q65.obj q21.obj)) (q67 : NSA.Obj.El q65.obj → NSA.Obj.El q9) (q68 : Plot q67) => have q69 := (Plot.app
                                                                                      (@legal_ieval_const q65.obj q21.obj q66 q65) (plot_id q65) :); have q70 := (Plot.app (@legal_ieval_const q21.obj q17.obj q22 q65) q69 :);
                                                                                      have q71 := (Plot.app (@legal_ieval_const q17.obj q2.obj q18 q65) q70 :); have q72 := (Plot.app (@legal_X _ qi1 m p q65) (Plot.app
                                                                                      (Plot.asLegal q5 q65) q71) :); have q73 := (Plot.app (@legal_src _ qi1 m p q65) (Plot.app (Plot.asLegal q5 q65) q71) :); have q74 := (Plot.app (Plot.app
                                                                                      (@legal_tubePow z m q65) q72) (Plot.app q73 q68) :); have q75 := (Plot.app q74 (@legal_auto _ _ _ indexAllLegal q10 q65) :); have q76 := (Plot.app q75
                                                                                      (Plot.app (Plot.asLegal q20 q65) q70) :); have q78 := (plot_proof (fun (q77 : NSA.Obj.El q65.obj) => q11) :); have q79 := (@Plot.app _ _ _ _ _ _ _ _ q76
                                                                                      (fun (q77 : NSA.Obj.El q65.obj) => q11) q78 :); have q81 := (fun (q80 : NSA.Obj.El q65.obj) => q23 (ieval q66 q80) :);
                                                                                      have q82 := (@Plot.app _ _ _ _ _ _ _ _ q79 q81 (@plot_proof q65 _ q81) :); have q83 := (Plot.app (@legal_tube _ qi1 m p q65) (Plot.app
                                                                                      (Plot.asLegal q5 q65) q71) :); (Plot.app q82 (Plot.app q83 q68) :) :); have q85 := (@plot_fun q21 (fun i => NSA.Obj.El q9) (fun i x => Hom (Obj.pow ((q4
                                                                                      (ieval q18 (ieval q22 i))).src x) (q19 (ieval q22 i))) (Obj.pow (Obj.pow (q4 (ieval q18 (ieval q22 i))).X (q19 (ieval q22 i))) q10)) q14 q12 (fun i =>
                                                                                      instLawElInternalSpaceDyn q9) (fun i x => Hom.instLawZoneSpace) (fun i j => tubePow ((q4 (ieval q18 (ieval q22 i))).tube j)) q84 :); have q88 := (fun
                                                                                      (q86 : NSA.Obj.El q21.obj) => @Bare.pow _ _ _ (@bare _ qi1 m p (q4 (ieval q18 (ieval q22 q86)))) _ (q23 q86) :); have q89 := (@Plot.app _ _ _ _ _ _ _ _
                                                                                      (Plot.app (Plot.app q49 q64) q85) q88 (@plot_proof q21 _ q88) :); have q94 := (fun (q90 : NSA.Obj.El q21.obj) => fun (q91 : NSA.Obj.El q9) =>
                                                                                      have q92 := (@bare_src _ qi1 m p (q4 (ieval q18 (ieval q22 q90))) q91 :); (@Bare.pow _ _ _ q92 _ (q23 q90) :) :);
                                                                                      have q95 := (@Plot.app _ _ _ _ _ _ _ _ q89 q94 (@plot_proof q21 _ q94) :);
                                                                                      have q120 : (∀ (q96 : NSA.Obj.El q21.obj) (q97 : NSA.Obj.El q9), Hom.Surjective (Hom.comp (Obj.powSwap (q4 (ieval q18 (ieval q22 q96))).X q10 (q19
                                                                                        (ieval q22 q96))).hom (Hom.pow ((q4 (ieval q18 (ieval q22 q96))).tube q97) (q19 (ieval q22 q96))))) := (fun (q96 : NSA.Obj.El q21.obj) => let q98 := (q4
                                                                                      (ieval q18 (ieval q22 q96)) :); let q99 := (q19 (ieval q22 q96) :); have q100 := (q23 q96 :); let q101 := (Obj.pow q98.X q10 :); have q115 := (fun
                                                                                      (q107 : Probe) => have q113 := (fun (q108 : Probe) (q109 : NSA.Obj.El (Arr q108.obj q107.obj)) (q110 : NSA.Obj.El q108.obj → NSA.Obj.El q99)
                                                                                      (q111 : Plot q110) => @legal_auto _ _ _ (@Obj.instAllLegal z.G (Input.sig z) q7) q101 q108 :); (@plot_fun q107 (fun i => NSA.Obj.El q99) (fun i x =>
                                                                                      HX.Obj q7) q14 q13 (fun i => instLawElInternalSpaceDyn q99) (fun i x => Obj.instLawProdInternalSpaceDynZoneSpace) (fun i x => q101) q113 :) :);
                                                                                      have q117 := (@Obj.Iso.surjective z.G (Input.sig z) q7 (Obj.pow q101 q99) (Obj.pow (Obj.pow q98.X q99) q10) (Obj.powSwap q98.X q10 q99) :); (fun
                                                                                      (q97 : NSA.Obj.El q9) => have q102 := (@Hom.range_eq_top_iff z.G (Input.sig z) q7 (Obj.pow (q98.src q97) q99) (Obj.pow q101 q99) (Hom.pow
                                                                                      (q98.tube q97) q99) :); have q103 := (@congrArg _ Prop _ _ (fun _a => _a) (Eq.symm (propext q102)) :); have q104 := (@Hom.pow_range _ (Input.sig z) q7 _
                                                                                      (q98.src q97) q101 q100 (q98.tube q97) :); have q105 := (id (@congrArg _ Prop _ _ (fun _a => _a = ⊤) q104) :); have q106 := (@congrArg _ Prop _ _
                                                                                      (fun _a => Obj.Sub.pow _a q99 = ⊤) (Hom.Surjective.range (@epi _ qi1 m p q98 q97)) :); have q116 := (Eq.mpr (id q106)
                                                                                      (@Obj.Sub.pi_top _ _ _ _ q100 _ q115) :); (Hom.Surjective.comp q117 (Eq.mpr (id q103) (Eq.mpr q105 q116)) :) :) :);
                                                                                      have q121 := (@Plot.app _ _ _ _ _ _ _ _ q95 q120 (@plot_proof q21 _ q120) :);
                                                                                      have q143 : (∀ (q122 : NSA.Obj.El q21.obj) (q123 : Probe), Plot fun (i : NSA.Obj.El q123.obj) (i_1 : NSA.Obj.El q8) => Hom.pow ((q4 (ieval q18
                                                                                        (ieval q22 q122))).guardMap i_1) (q19 (ieval q22 q122))) := (fun (q122 : NSA.Obj.El q21.obj) => let q128 := (q4 (ieval q18 (ieval q22 q122)) :);
                                                                                      have q139 := (q23 q122 :); let q140 := (Obj.pow q128.X (q19 (ieval q22 q122)) :); (fun (q123 : Probe) => have q138 := (fun (q124 : Probe)
                                                                                      (q125 : NSA.Obj.El (Arr q124.obj q123.obj)) (q126 : NSA.Obj.El q124.obj → NSA.Obj.El q8) (q127 : Plot q126) => have q129 := (@legal_auto _ _ _
                                                                                      (@Obj.instAllLegal z.G (Input.sig z) q7) q128.X q124 :); have q130 := (Plot.app (@Hom.legal_pow z.G (Input.sig z) q7 q124) q129 :);
                                                                                      have q131 := (@legal_auto _ _ _ (@instAllLegal _ qi1 m p) q128 q124 :); have q132 := (Plot.app (Plot.app (@legal_guardMap _ qi1 m p q124) q131) q127 :);
                                                                                      have q133 := (@legal_auto _ _ _ indexAllLegal (q19 (ieval q22 q122)) q124 :); have q134 := (Plot.app (Plot.app (Plot.app q130 q129) q132) q133 :);
                                                                                      have q136 := (plot_proof (fun (q135 : NSA.Obj.El q124.obj) => q23 q122) :); (@Plot.app _ _ _ _ _ _ _ _ q134 (fun (q135 : NSA.Obj.El q124.obj) =>
                                                                                      q23 q122) q136 :) :); (@plot_fun q123 (fun i => NSA.Obj.El q8) (fun i x => Hom q140 q140) q14 q12 (fun i => instLawElInternalSpaceDyn q8) (fun i x =>
                                                                                      Hom.instLawZoneSpace) (fun i i_1 => Hom.pow (q128.guardMap i_1) (q19 (ieval q22 q122))) q138 :) :) :); have q144 := (@Plot.app _ _ _ _ _ _ _ _ q121 q143
                                                                                      (@plot_proof q21 _ q143) :); have q162 := (fun (q145 : NSA.Obj.El q21.obj) => have q159 := (q23 q145 :); (fun (q146 : Probe) => have q158 := (fun
                                                                                      (q147 : Probe) (q148 : NSA.Obj.El (Arr q147.obj q146.obj)) (q149 : NSA.Obj.El q147.obj → NSA.Obj.El q9) (q150 : Plot q149) =>
                                                                                      have q151 := (@legal_auto _ _ _ (@instAllLegal _ qi1 m p) (q4 (ieval q18 (ieval q22 q145))) q147 :); have q152 := (Plot.app (Plot.app
                                                                                      (@legal_src _ qi1 m p q147) q151) q150 :); have q153 := (Plot.app (@Obj.legal_pow z.G (Input.sig z) q7 q147) q152 :);
                                                                                      have q154 := (@legal_auto _ _ _ indexAllLegal (q19 (ieval q22 q145)) q147 :); have q156 := (plot_proof (fun (q155 : NSA.Obj.El q147.obj) => q23 q145) :);
                                                                                      (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q153 q154) (fun (q155 : NSA.Obj.El q147.obj) => q23 q145) q156 :) :); (@plot_fun q146 (fun i => NSA.Obj.El q9)
                                                                                      (fun i => q15) q14 q13 (fun i => instLawElInternalSpaceDyn q9) (fun i x => Obj.instLawProdInternalSpaceDynZoneSpace) (fun i j => Obj.pow ((q4 (ieval q18
                                                                                      (ieval q22 q145))).src j) (q19 (ieval q22 q145))) q158 :) :) :); have q163 := (@Plot.app _ _ _ _ _ _ _ _ q144 q162 (@plot_proof q21 _ q162) :);
                                                                                      have q188 : (∀ (q164 : NSA.Obj.El q21.obj) (q165 : Probe), Plot (α := fun (i : NSA.Obj.El q165.obj) => (x : NSA.Obj.El q9) → Hom (Obj.pow ((q4 (ieval q18
                                                                                        (ieval q22 q164))).src x) (q19 (ieval q22 q164))) (Obj.pow (Obj.pow (q4 (ieval q18 (ieval q22 q164))).X (q19 (ieval q22 q164))) q10))
                                                                                        (S := Space.hom q14 q12) fun (i : NSA.Obj.El q165.obj) (j : NSA.Obj.El q9) => tubePow ((q4 (ieval q18 (ieval q22 q164))).tube j)) := (fun
                                                                                      (q164 : NSA.Obj.El q21.obj) => let q170 := (q4 (ieval q18 (ieval q22 q164)) :); have q185 := (q23 q164 :); (fun (q165 : Probe) => have q184 := (fun
                                                                                      (q166 : Probe) (q167 : NSA.Obj.El (Arr q166.obj q165.obj)) (q168 : NSA.Obj.El q166.obj → NSA.Obj.El q9) (q169 : Plot q168) =>
                                                                                      have q171 := (@legal_auto _ _ _ (@Obj.instAllLegal z.G (Input.sig z) q7) q170.X q166 :); have q172 := (@legal_auto _ _ _
                                                                                      (@instAllLegal _ qi1 m p) q170 q166 :); have q173 := (Plot.app (Plot.app (@legal_src _ qi1 m p q166) q172) q169 :); have q174 := (Plot.app (Plot.app
                                                                                      (@legal_tubePow z m q166) q171) q173 :); have q175 := (Plot.app q174 (@legal_auto _ _ _ indexAllLegal q10 q166) :);
                                                                                      have q176 := (@legal_auto _ _ _ indexAllLegal (q19 (ieval q22 q164)) q166 :); have q178 := (plot_proof (fun (q177 : NSA.Obj.El q166.obj) => q11) :);
                                                                                      have q179 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app q175 q176) (fun (q177 : NSA.Obj.El q166.obj) => q11) q178 :); have q181 := (plot_proof (fun
                                                                                      (q180 : NSA.Obj.El q166.obj) => q23 q164) :); have q182 := (@Plot.app _ _ _ _ _ _ _ _ q179 (fun (q180 : NSA.Obj.El q166.obj) => q23 q164) q181 :);
                                                                                      have q183 := (Plot.app (Plot.app (@legal_tube _ qi1 m p q166) q172) q169 :); (Plot.app q182 q183 :) :); (@plot_fun q165 (fun i => NSA.Obj.El q9)
                                                                                      (fun i x => Hom (Obj.pow (q170.src x) (q19 (ieval q22 q164))) (Obj.pow (Obj.pow q170.X (q19 (ieval q22 q164))) q10)) q14 q12 (fun i =>
                                                                                      instLawElInternalSpaceDyn q9) (fun i x => Hom.instLawZoneSpace) (fun i j => tubePow (q170.tube j)) q184 :) :) :); (@Plot.app _ _ _ _ _ _ _ _ q163 q188
                                                                                      (@plot_proof q21 _ q188) :) :); (@plot_fun q17 (fun i => Scale.Small z.G (q19 i)) (fun i x => Seat p) (trivialSpace Unit) q16 (fun i =>
                                                                                      instLawTrivialSpaceUnit (Scale.Small z.G (q19 i))) (fun i x => instLawLawTargetSigmaObjCProdForallElGuardsHomForallTestsForallPowK p)
                                                                                      (fun i [Scale.Small z.G (q19 i)] => { X := Obj.pow (q4 (ieval q18 i)).X (q19 i), guardMap := fun i_1 => Hom.pow ((q4 (ieval q18 i)).guardMap i_1)
                                                                                                                              (q19 i), src := fun j => Obj.pow ((q4 (ieval q18 i)).src j) (q19 i), tube := fun j => tubePow ((q4
                                                                                                                              (ieval q18 i)).tube j), bare := q194 (q4 (ieval q18 i)) (q19 i), bare_src := q200 (q4 (ieval q18 i))
                                                                                                                              (q19 i), epi := q223 (q4 (ieval q18 i)) (q19 i), guards_ok := q242 (q4 (ieval q18 i)) (q19 i), src_ok := q260 (q4
                                                                                                                              (ieval q18 i)) (q19 i), tube_ok := q284 (q4 (ieval q18 i)) (q19 i) }) q190 :) :); (@plot_fun q2 (fun i => Obj)
                                                                                      (fun i x => [Scale.Small z.G x] → Seat p) (internalSpace Dyn) q287 (fun i => indexLaw) (fun i x => instLawForallHom) (fun i I [Scale.Small z.G I] =>
                                                                                      { X := Obj.pow (q4 i).X I, guardMap := fun i_1 => Hom.pow ((q4 i).guardMap i_1) I, src := fun j => Obj.pow ((q4 i).src j) I, tube := fun j => tubePow
                                                                                          ((q4 i).tube j), bare := q194 (q4 i) I, bare_src := q200 (q4 i) I, epi := q223 (q4 i) I, guards_ok := q242 (q4 i) I, src_ok := q260
                                                                                          (q4 i) I, tube_ok := q284 (q4 i) I }) q286 :) :); (@plot_fun q1 (fun i => Seat p) (fun i x => (I : Obj) → [Scale.Small z.G I] → Seat p) q16
                                                                                                                                               (Space.hom.{2, 2} (internalSpace.{2} Dyn.{1}) q287) (fun i =>
                                                                                                                                               instLawLawTargetSigmaObjCProdForallElGuardsHomForallTestsForallPowK p) (fun i x =>
                                                                                                                                               instLawForallHom) (fun i a I [Scale.Small z.G I] =>
                                                                                                                                               { X := Obj.pow a.X I, guardMap := fun i => Hom.pow (a.guardMap i) I, src := fun j => Obj.pow
                                                                                                                                                   (a.src j) I, tube := fun j => tubePow
                                                                                                                                                   (a.tube j), bare := q194 a I, bare_src := q200 a I, epi := q223 a I, guards_ok := q242 a I, src_ok := q260 a I, tube_ok := q284 a I }) q289 :))

/-- Seat for a power of the stock. -/
abbrev deck (p : Job m) (I : NSA.Obj.{0}) [z.G.Small I] := p.base.pow I

/-- Compatibility for splicing. -/
structure Moves (a b : p.Seat) (f : a.X ⟶ₕ b.X) : Prop where
  clean : Clean f
  guards (i) : f.comp (a.guardMap i) = (b.guardMap i).comp f
  lift (j) : ∃ g : a.src j ⟶ₕ b.src j, Clean g ∧
    (f.pow p.K).comp (a.tube j) = (b.tube j).comp g

namespace Moves

theorem good {f : p.V ⟶ₕ p.V} (h : p.Good f) : Moves p.base p.base f :=
  ⟨h.1,h.2.1,fun j =>
   let ⟨g, _, hg⟩ := h.2.2
   ⟨g j, hg j⟩⟩

theorem id (a : p.Seat) : Moves a a (Hom.id a.X) :=
  ⟨.id a.bare,by simp,fun j => ⟨_,.id (a.bare_src j),by simp⟩⟩

theorem zero (a b : p.Seat) : Moves a b 0 :=
  ⟨.zero a.bare b.bare,fun i => by ext; simp,
    fun j => ⟨_,.zero (a.bare_src j) (b.bare_src j),by ext; simp⟩⟩

variable {a b c : p.Seat} {f : a.X ⟶ₕ b.X}

theorem comp {g : b.X ⟶ₕ c.X} (k : Moves b c g) (h : Moves a b f) :
    Moves a c (g.comp f) where
  clean := k.clean.comp h.clean a.bare c.bare
  guards i := by rw [Hom.comp_assoc,h.guards,← Hom.comp_assoc,k.guards,Hom.comp_assoc]
  lift j := by
    obtain ⟨_, cf, ef⟩ := h.lift j
    obtain ⟨_, cg, eg⟩ := k.lift j
    exact ⟨_,cg.comp cf (a.bare_src j) (c.bare_src j),by
      rw [←Hom.pow_comp,Hom.comp_assoc,ef,← Hom.comp_assoc,eg,Hom.comp_assoc]⟩
