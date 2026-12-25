-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.EllipticRank.Down.SlotCode
public import OAI.NumberTheory.RankCircuits.Square.STA.Rent

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

namespace Station
open Params Chassis Sheets Plates Trial Factory

namespace Terrace

variable (z : Station)

def Here (x : ℝˢ) := z.floorWide ≤ x ∧ x ≤ z.d.v^2

def clamp (x : ℝˢ) := max z.floorWide (min x (z.d.v^2))

theorem legal_clamp : Legal (clamp z) := by unfold clamp; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ)
  (fun ρ => ℝ) (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (floorWide z.toParams)) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => min ρ.1.2 ρ.2)
  (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) a) (legal_auto (Scale.v (Params.d z.toParams) ^ 2) J))))

theorem here_start : Here z z.floorWide := by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := z.toParams
                                               let q3 := floorWide q2
                                               have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                               let q6 := Scale.v (Params.d q2)
                                               let q7 := Tropic.Step.one q5
                                               have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q3 q6 q7) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                               let q9 := Tropic.Step.two q5
                                               let q10 := q2.toSettings
                                               have q11 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (Scale.v q10.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                               have q12 := Tropic.Step.cmp_link q5 (Scale.v q10.sharp) (Scale.v q10.G) q7 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q11)
                                               let q13 := q6 ^ 2
                                               let q14 := Tropic.Op.sub q5 q3 q3
                                               let q15 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q6) fun h => q13)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h =>
                                                 Tropic.Step.cost q5 q3) fun h => q3) (Tropic.fork q5 5 (fun h => Tropic.Op.sub q5 q3 q13) fun h => q14)) }
                                               have q16 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q15 0 q7 15 rfl rfl)
                                               have q17 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q3 _ q16) 2
                                               have q18 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q10.u) q6 q7) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                               have q19 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q5 q15 1 q6 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 2 q13 15 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q18)
                                               have q20 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q19)
                                               have q21 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q15 3 _ 15 rfl rfl) (Tropic.Mag.rootMark q5 q3)
                                               have q22 := Tropic.Mag.plus _ _ _ _ q17 _ (Tropic.Mag.plus _ _ _ _ q20 _ q21)
                                               have q23 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q10.u) q3 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                               have q24 := Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q5 q15 4 q3 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q15 3 _ 15 rfl rfl) (Tropic.Step.cost_lb q5 q3) (Tropic.Step.cmp_z _ _ _ _ q23)
                                                 (Tropic.Mag.twoMark q5 q3)
                                               have q25 := Tropic.Mag.strong _ _ q3 _ _ _ (Tropic.spot_intro q5 q15 0 q7 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 1 q6 15 rfl rfl) q8 q12
                                               have q27 := Tropic.Lin.ofZero _ _ true q13 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _ (@Tropic.spot_intro q5 q15 5 _ 15 rfl rfl) q13 _
                                                 (Tropic.spot_intro q5 q15 2 q13 15 rfl rfl) q3 _ (Tropic.spot_intro q5 q15 4 q3 15 rfl rfl) (@Tropic.Op.subRow q5 q3 q13)))
                                               have q31 := Tropic.Lin.ofZero _ _ true q14 _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 q14 _ (Tropic.spot_intro q5 q15 6 q14 15 rfl rfl) q3 _
                                                 (Tropic.spot_intro q5 q15 4 q3 15 rfl rfl) q3 _ (Tropic.spot_intro q5 q15 4 q3 15 rfl rfl) (@Tropic.Op.subRow q5 q3 q3)))
                                               have q33 := fun (q30 : ¬Tropic.Good q5 true true q14) => Tropic.Lin.finish q5 q15 true q14 true (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.spot_intro q5 q15 6 q14 15 rfl rfl) (Tropic.Pack.swap
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) q31 0
                                                 (@Tropic.checked q5 q15 _ 15 rfl rfl) q30
                                               have q34 := @Iff.mpr _ (Tropic.Good q5 true true q14) (Tropic.Op.leSub q5 q3 q3) (Classical.byContradiction q33)
                                               have q41 := fun (q39 : Tropic.Good q5 true true q13) => Tropic.Step.cmp_z _ _ _ _ q18 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q6 q13 1 rfl) (@Tropic.Step.sign_zero q5 q13
                                                 (@Tropic.Step.pow_even q5 q6 q13 1 rfl) q39))
                                               have q47 := fun (q45 : Tropic.Good q5 false false q13) => Tropic.Step.cmp_z _ _ _ _ q18 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q5 q6 q13 1 rfl) q45)
                                               have q51 := fun (q1 : ¬Here z q3) => have q36 := (fun (q29 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q3 q13)) => have q35 := (And.intro q34 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q3 q13)
                                                 (@Tropic.Step.sign_cover q5 _ q29)) :); (q1 q35 :) :); have q37 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q5 q15 5 _ 15 rfl rfl) (Classical.byContradiction q36) :);
                                                 have q43 := (fun (q26 : ¬Tropic.Promo q5 true q13 q3) => have q28 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q15 4 q3 15 rfl rfl) q26 :); have q38 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q28 (Tropic.Pack.spot (Nat.pow 15 5)) q37 :); (Tropic.Lin.finish q5 q15 true q13 true (Tropic.Pack.spot (Nat.pow 15 2))
                                                 (Tropic.spot_intro q5 q15 2 q13 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 2)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.spot (Nat.pow 15 5))))
                                                 (Tropic.Lin.plus _ _ _ _ _ q27 _ q38) 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) q41 :) :); have q44 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q43) :);
                                                 have q48 := (Tropic.Mag.weak _ _ _ q9 _ _ (Tropic.spot_intro q5 q15 2 q13 15 rfl rfl) _ _ (Tropic.spot_intro q5 q15 4 q3 15 rfl rfl) q44 q47 (Tropic.Mag.twoMark q5 q3) :);
                                                 have q49 := (Tropic.Mag.plus _ _ _ _ q24 _ (Tropic.Mag.plus _ _ _ _ q25 _ q48) :); have q50 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _
                                                 (@Tropic.spot_intro _ _ 1 _ 15 rfl rfl) q8 q12 _ (Tropic.Mag.plus _ _ _ _ q22 _ q49) (@Tropic.checked q5 q15 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q50 :)
                                               exact Classical.byContradiction q51)
theorem here_clamp (x : ℝˢ) : Here z (clamp z x) := by unfold clamp; (set_option backward.isDefEq.respectTransparency false in
                                                                      let q2 := z.toParams
                                                                      let q3 := floorWide q2
                                                                      let q4 := Scale.v (Params.d q2)
                                                                      let q5 := q4 ^ 2
                                                                      let q6 := max q3 (min x q5)
                                                                      have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                      let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                      let q9 := Tropic.Step.one q8
                                                                      have q10 := @Iff.mp _ (¬Tropic.Cmp q8 q3 q4 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                                      let q11 := Tropic.Step.two q8
                                                                      let q12 := q2.toSettings
                                                                      have q13 := @Iff.mp _ (¬Tropic.Cmp q8 q11 (Scale.v q12.G) q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                                      have q14 := Tropic.Step.cmp_link q8 (Scale.v q12.sharp) (Scale.v q12.G) q9 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q13)
                                                                      let q15 := Tropic.Op.sub q8 q6 q3
                                                                      let q16 := Tropic.Op.sub q8 q6 q5
                                                                      let q17 := Tropic.Op.sub q8 q3 q6
                                                                      let q18 : (Tropic.Basis q8) := { base := 15, env := Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => q9) (Tropic.fork q8 1 (fun h => q4) fun h => q5))
                                                                                                         (Tropic.fork q8 3 (fun h => Tropic.Step.cost q8 q3) (Tropic.fork q8 4 (fun h => q3) fun h => q15))) (Tropic.fork q8 8 (Tropic.fork q8 6
                                                                        (fun h => q6) (Tropic.fork q8 7 (fun h => q16) fun h => q17)) (Tropic.fork q8 9 (fun h => Tropic.Op.sub q8 q5 (min x q5)) (Tropic.fork q8 10 (fun h => min x q5)
                                                                        fun h => Tropic.Op.sub q8 q6 (min x q5)))) }
                                                                      have q19 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q18 0 q9 15 rfl rfl)
                                                                      have q20 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q3 _ q19) 2
                                                                      have q21 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q12.u) q4 q9) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                                                      have q22 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q8 q18 1 q4 15 rfl rfl) _ _ (Tropic.spot_intro q8 q18 2 q5 15 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q21)
                                                                      have q23 := Tropic.Mag.ofUnit _ _ q3 _ (Tropic.Mag.negUnit _ _ _ q22)
                                                                      have q24 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q18 3 _ 15 rfl rfl) (Tropic.Mag.rootMark q8 q3)
                                                                      have q25 := Tropic.Mag.plus _ _ _ _ q20 _ (Tropic.Mag.plus _ _ _ _ q23 _ q24)
                                                                      have q26 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q12.u) q3 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                                      have q27 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q8 q18 4 q3 15 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 3 _ 15 rfl rfl) (Tropic.Step.cost_lb q8 q3)
                                                                        (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q8 q3)
                                                                      have q28 := Tropic.Mag.strong _ _ q3 _ _ _ (Tropic.spot_intro q8 q18 0 q9 15 rfl rfl) _ _ (Tropic.spot_intro q8 q18 1 q4 15 rfl rfl) q10 q14
                                                                      have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q18 5 q15 15 rfl rfl) _ _ (Tropic.spot_intro q8 q18 4 q3 15 rfl rfl) _ _
                                                                        (Tropic.spot_intro q8 q18 6 q6 15 rfl rfl) (Tropic.Op.subRow q8 q6 q3)
                                                                      have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 q16 _ (@Tropic.spot_intro q8 q18 7 q16 15 rfl rfl) q5 _
                                                                        (Tropic.spot_intro q8 q18 2 q5 15 rfl rfl) q6 _ (Tropic.spot_intro q8 q18 6 q6 15 rfl rfl) (@Tropic.Op.subRow q8 q6 q5)))
                                                                      have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 11 _ 15 rfl rfl) _ _ (@Tropic.spot_intro q8 q18 10 _ 15 rfl rfl) q6 _
                                                                        (Tropic.spot_intro q8 q18 6 q6 15 rfl rfl) (@Tropic.Op.subRow q8 q6 _)) _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 q16 _
                                                                        (Tropic.spot_intro q8 q18 7 q16 15 rfl rfl) q5 _ (Tropic.spot_intro q8 q18 2 q5 15 rfl rfl) q6 _ (Tropic.spot_intro q8 q18 6 q6 15 rfl rfl)
                                                                        (@Tropic.Op.subRow q8 q6 q5)))
                                                                      have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 _ _ (@Tropic.spot_intro q8 q18 9 _ 15 rfl rfl) _ _
                                                                        (@Tropic.spot_intro q8 q18 10 _ 15 rfl rfl) q5 _ (Tropic.spot_intro q8 q18 2 q5 15 rfl rfl) (@Tropic.Op.subRow q8 q5 _))) _ q35
                                                                      have q37 := Tropic.Lin.ofGood _ _ true q16 false _ _ (@Tropic.spot_intro q8 q18 9 _ 15 rfl rfl) (Tropic.Op.minY q8 x q5)
                                                                      have q38 := Tropic.spot_intro q8 q18 11 (Tropic.Op.sub q8 q6 (min x q5)) 15 rfl rfl
                                                                      have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q18 _ q30) _ (@Tropic.Lin.rzNeg q8 q18 _ (@Tropic.Lin.radd q8 q18 q17 _
                                                                        (@Tropic.spot_intro q8 q18 8 q17 15 rfl rfl) q6 _ (Tropic.spot_intro q8 q18 6 q6 15 rfl rfl) q3 _ (Tropic.spot_intro q8 q18 4 q3 15 rfl rfl)
                                                                        (@Tropic.Op.subRow q8 q3 q6)))
                                                                      have q62 := Tropic.Lin.ofGood _ _ true q17 false _ _ (Tropic.spot_intro q8 q18 5 q15 15 rfl rfl) (@Tropic.Op.maxX q8 q3 _)
                                                                      have q63 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q8 q18 _ q17 _ q44) (Tropic.Pack.spot (Nat.pow 15 5)) q62
                                                                      have q64 := Tropic.checked q8 q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.spot (Nat.pow 15 5)))
                                                                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))) 1))) 15 rfl rfl
                                                                      have q66 := fun (q61 : ¬Tropic.Good q8 true true q17) => Tropic.Lin.finish q8 q18 true q17 true (Tropic.Pack.spot (Nat.pow 15 8))
                                                                        (Tropic.spot_intro q8 q18 8 q17 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                                                                        (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.spot (Nat.pow 15 5))) q63 0 q64 q61
                                                                      have q67 := @Iff.mpr _ (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q3 q6) (Classical.byContradiction q66)
                                                                      have q74 := fun (q72 : Tropic.Good q8 true true q5) => Tropic.Step.cmp_z _ _ _ _ q21 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q4 q5 1 rfl)
                                                                        (@Tropic.Step.sign_zero q8 q5 (@Tropic.Step.pow_even q8 q4 q5 1 rfl) q72))
                                                                      have q80 := fun (q78 : Tropic.Good q8 false false q5) => Tropic.Step.cmp_z _ _ _ _ q21 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q8 q4 q5 1 rfl) q78)
                                                                      have q84 := fun (q1 : ¬Here z q6) => have q57 := (fun (q34 : ¬Tropic.Good q8 false false q15) => have q39 := (Tropic.Step.of_zero _ _ true
                                                                        (@Tropic.Op.maxComp q8 q3 _ q34) :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 9)) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 11)))
                                                                        (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q38 q39) :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q36) _ q40 :); have q49 := (fun
                                                                        (q47 : Tropic.Good q8 true true q15) => have q48 := (Tropic.Step.sign_zero _ _ (@Tropic.Op.maxX q8 q3 _) q47 :); (q34 q48 :) :); have q51 := (fun
                                                                        (q43 : ¬Tropic.Promo q8 false q15 q17) => have q45 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q18 8 q17 15 rfl rfl) q43 :);
                                                                        have q46 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q44) (Tropic.Pack.spot (Nat.pow 15 8)) q45 :); (Tropic.Lin.finish q8 q18 true q15 true
                                                                        (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro q8 q18 5 q15 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.spot
                                                                        (Nat.pow 15 8))) q46 0 (@Tropic.checked q8 q18 _ 15 rfl rfl) q49 :) :); have q52 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q51) :);
                                                                        have q53 := (@Iff.mpr _ (Tropic.Good q8 true true q17) (Tropic.Op.leSub q8 q3 q6) (Tropic.Step.sign_cover _ _ q52) :); have q55 := (fun
                                                                        (q42 : Tropic.Good q8 true true q16) => have q54 := (And.intro q53 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q6 q5) q42) :); (q1 q54 :) :);
                                                                        (Tropic.Lin.finish q8 q18 true q16 true (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro q8 q18 7 q16 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 11)) (Tropic.Pack.spot (Nat.pow 15 10))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 2)))
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 15 11))))) q41 0 (@Tropic.checked q8 q18 _ 15 rfl rfl) q55 :) :); have q58 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q57) :);
                                                                        have q59 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q8 q18 5 q15 15 rfl rfl) q58 :); have q69 := (fun (q60 : ¬Tropic.Good q8 true false q16) =>
                                                                        have q68 := (And.intro q67 (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q6 q5) (@Tropic.Step.sign_cover q8 q16 q60)) :); (q1 q68 :) :);
                                                                        have q70 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro q8 q18 7 q16 15 rfl rfl) (Classical.byContradiction q69) :); have q71 := (Tropic.Lin.plus _ _ _ _
                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q59 (Tropic.Pack.spot (Nat.pow 15 7)) q70 :); have q76 := (fun (q29 : ¬Tropic.Promo q8 true q5 q3) =>
                                                                        have q32 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q18 4 q3 15 rfl rfl) q29 :); have q33 := (Tropic.Lin.plus _ _ _ _ _
                                                                        (Tropic.Lin.ofZero _ _ true q5 _ q31) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) q32 :); (Tropic.Lin.finish q8 q18 true q5 true (Tropic.Pack.spot
                                                                        (Nat.pow 15 2)) (Tropic.spot_intro q8 q18 2 q5 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                        (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q71) 0
                                                                        (@Tropic.checked q8 q18 _ 15 rfl rfl) q74 :) :); have q77 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q76) :);
                                                                        have q81 := (Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q8 q18 2 q5 15 rfl rfl) _ _ (Tropic.spot_intro q8 q18 4 q3 15 rfl rfl) q77 q80
                                                                        (Tropic.Mag.twoMark q8 q3) :); have q82 := (Tropic.Mag.plus _ _ _ _ q27 _ (Tropic.Mag.plus _ _ _ _ q28 _ q81) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                        (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q4 15 rfl rfl) q10 q14 _ (Tropic.Mag.plus _ _ _ _ q25 _ q82)
                                                                        (@Tropic.checked q8 q18 _ 15 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :)
                                                                      exact Classical.byContradiction q84)

variable {z}

theorem Here.clamp_eq {x} (h : Here z x) : clamp z x = x := by unfold clamp; (set_option backward.isDefEq.respectTransparency false in
                                                                              let q2 := z.toParams
                                                                              let q3 := floorWide q2
                                                                              let q4 := Scale.v (Params.d q2) ^ 2
                                                                              let q5 := min x q4
                                                                              let q6 := max q3 q5
                                                                              have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                              let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                                                              let q9 := Tropic.Op.sub q8 q6 x
                                                                              let q10 := Tropic.Op.sub q8 q3 x
                                                                              let q11 := Tropic.Op.sub q8 x q4
                                                                              let q12 : (Tropic.Basis q8) := { base := 17, env := Tropic.fork q8 5 (Tropic.fork q8 2 (Tropic.fork q8 0 (fun h => Tropic.Op.sub q8 q6 q3) (Tropic.fork q8 1
                                                                                                                 (fun h => q3) fun h => q6)) (Tropic.fork q8 3 (fun h => q9) (Tropic.fork q8 4 (fun h => x) fun h => q10))) (Tropic.fork q8 8
                                                                                (Tropic.fork q8 6 (fun h => Tropic.Op.sub q8 x q5) (Tropic.fork q8 7 (fun h => q5) fun h => Tropic.Op.sub q8 q6 q5)) (Tropic.fork q8 9 (fun h =>
                                                                                Tropic.Op.sub q8 q4 q5) (Tropic.fork q8 10 (fun h => q4) fun h => q11))) }
                                                                              have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 3 q9 17 rfl rfl) _ _ (Tropic.spot_intro q8 q12 4 x 17 rfl rfl) _ _
                                                                                (Tropic.spot_intro q8 q12 2 q6 17 rfl rfl) (Tropic.Op.subRow q8 q6 x)
                                                                              have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q12 5 q10 17 rfl rfl) _ _ (Tropic.spot_intro q8 q12 4 x 17 rfl rfl) _ _
                                                                                (Tropic.spot_intro q8 q12 1 q3 17 rfl rfl) (Tropic.Op.subRow q8 q3 x)
                                                                              have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q14
                                                                              have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q8 q12 0 _ 17 rfl rfl) _ _ (Tropic.spot_intro q8 q12 1 q3 17 rfl rfl) _ _
                                                                                (Tropic.spot_intro q8 q12 2 q6 17 rfl rfl) (Tropic.Op.subRow q8 q6 q3)
                                                                              have q17 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q15)
                                                                              have q19 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 6 _ 17 rfl rfl) q5 _
                                                                                (@Tropic.spot_intro q8 q12 7 q5 17 rfl rfl) x _ (Tropic.spot_intro q8 q12 4 x 17 rfl rfl) (@Tropic.Op.subRow q8 x q5))) _ (@Tropic.Lin.rzPlus q8 q12 _
                                                                                (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 8 _ 17 rfl rfl) q5 _ (@Tropic.spot_intro q8 q12 7 q5 17 rfl rfl) q6 _
                                                                                (Tropic.spot_intro q8 q12 2 q6 17 rfl rfl) (@Tropic.Op.subRow q8 q6 q5)) _ (Tropic.Lin.rzNeg _ _ _ q13))
                                                                              have q20 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q8 q12 6 _ 17 rfl rfl) (Tropic.Op.minX q8 x q4)
                                                                              have q21 := Tropic.spot_intro q8 q12 8 (Tropic.Op.sub q8 q6 q5) 17 rfl rfl
                                                                              have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 9 _ 17 rfl rfl) q5 _ (@Tropic.spot_intro q8 q12 7 q5 17 rfl rfl) q4 _
                                                                                (@Tropic.spot_intro q8 q12 10 q4 17 rfl rfl) (@Tropic.Op.subRow q8 q4 q5)) _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 _ _ q21 q5 _
                                                                                (@Tropic.spot_intro q8 q12 7 q5 17 rfl rfl) q6 _ (Tropic.spot_intro q8 q12 2 q6 17 rfl rfl) (@Tropic.Op.subRow q8 q6 q5)))
                                                                              have q28 := Tropic.Lin.rzPlus _ _ _ q27 _ (@Tropic.Lin.rzPlus q8 q12 _ q13 _ (@Tropic.Lin.radd q8 q12 q11 _ (@Tropic.spot_intro q8 q12 11 q11 17 rfl rfl) q4 _
                                                                                (@Tropic.spot_intro q8 q12 10 q4 17 rfl rfl) x _ (Tropic.spot_intro q8 q12 4 x 17 rfl rfl) (@Tropic.Op.subRow q8 x q4)))
                                                                              have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q8 q12 _ (@Tropic.Lin.radd q8 q12 _ _ q21 q5 _ (@Tropic.spot_intro q8 q12 7 q5 17 rfl rfl) q6 _
                                                                                (Tropic.spot_intro q8 q12 2 q6 17 rfl rfl) (@Tropic.Op.subRow q8 q6 q5))) _ q13
                                                                              have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q12 _ _ (@Tropic.spot_intro q8 q12 6 _ 17 rfl rfl) q5 _ (@Tropic.spot_intro q8 q12 7 q5 17 rfl rfl) x _
                                                                                (Tropic.spot_intro q8 q12 4 x 17 rfl rfl) (@Tropic.Op.subRow q8 x q5)) _ q30
                                                                              have q33 := Tropic.Lin.ofGood _ _ true q9 false _ _ q21 (Tropic.Op.maxY q8 q3 q5)
                                                                              have q44 := @Iff.mp _ (Tropic.Good q8 true true q11) (Tropic.Op.leSub q8 x q4) (@And.right _ _ h)
                                                                              have q45 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q8 q12 11 q11 17 rfl rfl) q44
                                                                              have q46 := Tropic.Lin.plus q8 q12 true q9 (Tropic.Pack.spot (Nat.pow 17 8)) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))) q45
                                                                              have q56 := @Iff.mp _ (Tropic.Good q8 true true q10) (Tropic.Op.leSub q8 q3 x) (@And.left _ _ h)
                                                                              have q57 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q8 q12 5 q10 17 rfl rfl) q56
                                                                              have q60 := fun (q1 : ¬q6 = x) => have q39 := (fun (q38 : Tropic.Good q8 false false q9) => q1 (@Iff.mpr _ _ (Tropic.Op.eqSub q8 q6 x) q38) :); have q48 := (fun
                                                                                (q26 : ¬Tropic.Good q8 true false q9) => have q37 := (fun (q29 : ¬Tropic.Cmp q8 (Tropic.Step.two q8) q9 (Tropic.Op.sub q8 x q5)) =>
                                                                                have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q8 q12 6 _ 17 rfl rfl) q29 :); have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 17 6))) q32 (Tropic.Pack.spot (Nat.pow 17 8)) q33 :); have q35 := (Tropic.Lin.plus _ _ _ _ _
                                                                                (Tropic.Lin.ofZero _ _ true q9 _ q31) _ q34 :); (Tropic.Lin.finish q8 q12 true q9 false (Tropic.Pack.spot (Nat.pow 17 3))
                                                                                (Tropic.spot_intro q8 q12 3 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6))
                                                                                (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.spot (Nat.pow 17 8)))) q35 0 (@Tropic.checked q8 q12 _ 17 rfl rfl) q26 :) :);
                                                                                have q40 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q39 :); have q41 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q8 x q4 q40) :);
                                                                                have q42 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q8 q12 9 _ 17 rfl rfl) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _
                                                                                (Tropic.Lin.ofZero _ _ true q9 _ q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9))) q42 :); (Tropic.Lin.finish q8 q12 true q9 false (Tropic.Pack.spot
                                                                                (Nat.pow 17 3)) (Tropic.spot_intro q8 q12 3 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10)))) (Tropic.Pack.swap
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))))
                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                (Nat.pow 17 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 17 11))))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q46) 0 (@Tropic.checked q8 q12 _ 17 rfl rfl) q26 :) :); have q51 := (fun
                                                                                (q25 : Tropic.Good q8 true true q9) => have q49 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q48) q25 :); have q50 := (@Iff.mpr _
                                                                                (Tropic.Good q8 false false q9) (Tropic.Op.eqSub q8 q6 x) q49 :); (q1 q50 :) :); have q53 := (fun (q18 : ¬Tropic.Good q8 false false
                                                                                (Tropic.Op.sub q8 q6 q3)) => have q22 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q8 q3 q5 q18) :); have q23 := (Tropic.Lin.plus _ _ _ _
                                                                                (Tropic.Pack.spot (Nat.pow 17 6)) q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q21 q22) :);
                                                                                have q24 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q19) _ q23 :); (Tropic.Lin.finish q8 q12 true q9 true (Tropic.Pack.spot (Nat.pow 17 3))
                                                                                (Tropic.spot_intro q8 q12 3 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))))
                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))) q24 0
                                                                                (@Tropic.checked q8 q12 _ 17 rfl rfl) q51 :) :); have q54 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q53) :);
                                                                                have q55 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro q8 q12 0 _ 17 rfl rfl) q54 :); have q58 := (Tropic.Lin.plus q8 q12 true q9 (Tropic.Pack.swap
                                                                                (Tropic.Pack.spot (Nat.pow 17 0))) q55 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q57 :);
                                                                                (Tropic.Lin.finish q8 q12 true q9 true (Tropic.Pack.spot (Nat.pow 17 3)) (@Tropic.spot_intro _ _ 3 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot
                                                                                   (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5))
                                                                                   (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Lin.plus _ _ _ _ _ q17 _ q58) 0 (@Tropic.checked q8 q12 _ 17 rfl rfl) q51 :)
                                                                              exact Classical.byContradiction q60)

theorem Here.ticket {x s} (h : Here z x) (hs : z.Live s) : z.Ticket s x 0 :=
  ⟨hs,by (set_option backward.isDefEq.respectTransparency false in
          let q2 := z.toParams
          have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
          let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
          let q6 := Tropic.Step.two q5
          let q7 := Params.d q2
          let q8 := Scale.v q7
          let q10 := Tropic.Step.one q5
          let q13 := floorWide q2
          let q14 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => Tropic.Op.sub q5 x (q8 ^ 2)) fun h => q8 ^ 2) (Tropic.fork q5 2 (fun h => x) fun h => q10)) (Tropic.fork q5 5
            (Tropic.fork q5 4 (fun h => Tropic.Step.cost q5 q8) fun h => q8) (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 q13 x) (Tropic.fork q5 7 (fun h => q13) fun h => Tropic.Op.sub q5 q13 q10))) }
          have q15 := Tropic.spot_intro q5 q14 6 (Tropic.Op.sub q5 q13 x) 15 rfl rfl
          have q16 := Tropic.Lin.radd _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q14 2 x 15 rfl rfl) _ _ (Tropic.spot_intro q5 q14 7 q13 15 rfl rfl) (Tropic.Op.subRow q5 q13 x)
          have q17 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q5 q14 _ _ (@Tropic.spot_intro q5 q14 8 _ 15 rfl rfl) q10 _ (@Tropic.spot_intro q5 q14 3 q10 15 rfl rfl) q13 _ (Tropic.spot_intro q5 q14 7 q13 15 rfl rfl)
            (@Tropic.Op.subRow q5 q13 q10))
          have q18 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q17)
          have q23 := fun (q21 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q13 q10)) => @Iff.mp (1 < q13) _ (Tropic.Op.ltNot q5 q10 q13) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q13 q10)
            (@Tropic.Step.sign_cover q5 _ q21))
          have q24 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro q5 q14 8 _ 15 rfl rfl) (Classical.byContradiction q23)
          have q25 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 q13 x)) (Tropic.Op.leSub q5 q13 x) (@And.left _ _ h)
          have q26 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q15 q25) (Tropic.Pack.spot (Nat.pow 15 8)) q24
          have q28 := fun (q12 : ¬Tropic.Promo q5 true q10 x) => have q19 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 2 x 15 rfl rfl) q12 :); have q20 := (Tropic.Lin.plus _ _ _ _ _ q18 (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 15 2))) q19 :); (Tropic.Lin.finish q5 q14 true q10 true (Tropic.Pack.spot (Nat.pow 15 3)) (@Tropic.spot_intro q5 _ 3 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus
                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q26) 0 (@Tropic.checked q5 q14 _ 15 rfl rfl) (Tropic.Step.pos_one q5) :)
          have q30 := fun (q11 : ¬Tropic.Good q5 true false x) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q28) (Tropic.Step.sign_cover _ _ q11)
          let q34 := q2.toSettings
          have q35 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Scale.v q34.G) q10) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
          have q36 := Tropic.Step.cmp_link q5 (Scale.v q34.sharp) (Scale.v q34.G) q10 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q35)
          have q37 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q14 3 q10 15 rfl rfl)
          have q38 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q14 4 _ 15 rfl rfl) (Tropic.Mag.rootMark q5 q8)
          have q39 := Tropic.Mag.ofUnit _ _ q8 _ q37
          have q40 := Tropic.Mag.times _ _ _ _ q38 2
          have q41 := @Iff.mp _ (¬Tropic.Cmp q5 q13 q8 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
          have q42 := Tropic.Mag.weak _ _ _ q6 _ _ (Tropic.spot_intro q5 q14 5 q8 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 4 _ 15 rfl rfl) (Tropic.Step.cost_lb q5 q8) (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.twoMark q5 q8)
          have q46 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
            (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) 2)
            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 5)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 15 2)))))))) 15 rfl rfl
          have q50 := Tropic.spot_intro q5 q14 0 (Tropic.Op.sub q5 x (q8 ^ 2)) 15 rfl rfl
          have q51 := @Iff.mp _ (Tropic.Good q5 true true (Tropic.Op.sub q5 x (q8 ^ 2))) (@Tropic.Op.leSub q5 x _) (@And.right _ _ h)
          have q53 := Tropic.Lin.ofZero _ _ true x _ (@Tropic.Lin.radd q5 q14 _ _ q50 _ _ (Tropic.spot_intro q5 q14 1 (q8 ^ 2) 15 rfl rfl) x _ (Tropic.spot_intro q5 q14 2 x 15 rfl rfl) (@Tropic.Op.subRow q5 x _))
          have q54 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q28)
          have q55 := Tropic.checked q5 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))
            (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 15 2))) 1))) 15 rfl rfl
          have q57 := fun (q1 : ¬Wide q2 x) => have q33 := (fun (q9 : Tropic.Cmp q5 q8 x q10) => have q31 := (@And.intro (0 ≤ x) (Scale.Mod q7 x) (Classical.byContradiction q30) q9 :); (q1 (@And.intro (Width q2 x) _ q31
            (@And.left _ _ h)) :) :); have q48 := (fun (q3 : Tropic.Cmp q5 q6 x (q8 ^ 2)) => have q43 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q14 q8 _ (@Tropic.Mag.ofPow q5 q14 q8 _ (Tropic.spot_intro q5 q14 5 q8 15 rfl rfl) _ _
            (@Tropic.spot_intro q5 q14 1 _ 15 rfl rfl) 2 rfl (Tropic.Step.cmp_z _ _ _ _ q41))) _ (@Tropic.Mag.weak q5 q14 q8 q6 x _ (Tropic.spot_intro q5 q14 2 x 15 rfl rfl) _ _ (@Tropic.spot_intro q5 q14 1 _ 15 rfl rfl) q3
            (@Tropic.Step.cmp_link q5 q6 q10 x (@Tropic.Step.promo_cmp q5 q10 x _ (Classical.byContradiction q28)) q36) (Tropic.Mag.twoMark q5 q8)) :); have q44 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q42 2) _ q43 :);
            have q45 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q40) _ q44 :); have q47 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q10 15 rfl rfl) _ _
            (Tropic.spot_intro q5 q14 2 x 15 rfl rfl) q33 q36 _ q45 q46 :); (Tropic.Mag.finish _ _ q47 :) :); have q49 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 1 (q8 ^ 2) 15 rfl rfl) q48 :);
            have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) q49 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Lin.ofGood _ _ _ x _ _ _ q50 q51) :);
            (Tropic.Lin.finish q5 q14 true x true (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro q5 q14 2 x 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot
               (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0)))))
               (Tropic.Lin.plus _ _ _ _ _ q53 _ q52) 0 q55 q54 :)
          exact Classical.byContradiction q57),z.seat_zero⟩


set_option maxHeartbeats 4000000 in
def Here.rate {x s} (h : Here z x) (hs : z.Live s) : z.G.R :=
  (h.ticket hs).rent - z.G.res' (x/z.d.v) (by (set_option backward.isDefEq.respectTransparency false in
                                               let q2 := z.toParams
                                               let q3 := q2.toSettings
                                               let q4 := q3.G
                                               let q5 := Scale.v (Params.d q2)
                                               let q6 := x / q5
                                               have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                               let q8 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q7 }
                                               let q9 := q3.bar
                                               let q10 := Tropic.Step.one q8
                                               have q11 := @Iff.mp _ (¬Tropic.Cmp q8 (Scale.v q3.u) q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                               let q12 := Scale.v q3.r
                                               have q13 := Tropic.Step.cmp_link q8 q12 q9 q10 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q11)
                                               let q14 := Scale.v q4
                                               let q15 := floorWide q2
                                               let q16 := Scale.v q3.h
                                               let q17 := Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q14 q15) q5) q12) q16
                                               let q18 := Tropic.Op.sub q8 q15 q10
                                               let q19 := Tropic.Op.sub q8 q15 x
                                               let q20 : (Tropic.Basis q8) := { base := 19, env := Tropic.fork q8 7 (Tropic.fork q8 3 (Tropic.fork q8 1 (Tropic.fork q8 0 (fun h => q10) fun h => q6) (Tropic.fork q8 2 (fun h => q5) fun h =>
                                                                                  Tropic.Op.inv q8 q5)) (Tropic.fork q8 5 (Tropic.fork q8 4 (fun h => x) fun h => Tropic.Step.cost q8 q15) (Tropic.fork q8 6 (fun h => q15) fun h => q18)))
                                                                                  (Tropic.fork q8 11 (Tropic.fork q8 9 (Tropic.fork q8 8 (fun h => Tropic.Step.cost q8 q5) fun h => q9) (Tropic.fork q8 10 (fun h => q16) fun h =>
                                                 Tropic.Step.cost q8 q16)) (Tropic.fork q8 13 (Tropic.fork q8 12 (fun h => q14) fun h => Tropic.Step.cost q8 q14) (Tropic.fork q8 14 (fun h => q19) (Tropic.fork q8 15 (fun h =>
                                                 Tropic.Op.sub q8 x (q5 ^ 2)) fun h => q5 ^ 2)))) }
                                               have q21 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl)
                                               have q22 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q21) 2
                                               have q23 := @Iff.mp _ (¬Tropic.Cmp q8 q15 q5 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                               have q24 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q8 q20 2 q5 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 3 _ 19 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q23)
                                               have q25 := Tropic.Mag.ofUnit _ _ q17 _ (Tropic.Mag.negUnit _ _ _ q24)
                                               have q26 := Tropic.Mag.strong _ _ q17 _ _ _ (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q8 q20 2 q5 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                 (@gaps_d q2))) q13
                                               have q29 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q8 q17 _ q12 (@Tropic.Mag.leftMark q8 q17 _ q16 (@Tropic.Mag.rootMark q8 q17)))
                                               have q30 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q20 5 _ 19 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q29)
                                               have q31 := @Iff.mp _ (¬Tropic.Cmp q8 (slotCap q2) q15 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                               let q32 := Tropic.Step.two q8
                                               have q33 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q8 q20 6 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 5 _ 19 rfl rfl) (Tropic.Step.cost_lb q8 q15) (Tropic.Step.cmp_z _ _ _ _ q31)
                                                 (Tropic.Mag.twoMark q8 q17)
                                               have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q8 q20 14 q19 19 rfl rfl) _ _ (Tropic.spot_intro q8 q20 4 x 19 rfl rfl) _ _ (Tropic.spot_intro q8 q20 6 q15 19 rfl rfl)
                                                 (Tropic.Op.subRow q8 q15 x)
                                               have q36 := Tropic.Lin.rzPlus _ _ _ q35 _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q18 _ (Tropic.spot_intro q8 q20 7 q18 19 rfl rfl) q10 _
                                                 (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) q15 _ (Tropic.spot_intro q8 q20 6 q15 19 rfl rfl) (@Tropic.Op.subRow q8 q15 q10)))
                                               have q38 := Tropic.Mag.strong _ _ q14 _ _ _ (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q8 q20 2 q5 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                 (@gaps_d q2))) q13
                                               have q51 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q14 q5) q12) q16) _ (@Tropic.Mag.ofPow q8 q20 q5 _ (Tropic.spot_intro q8 q20 2 q5 19 rfl rfl) _ _
                                                 (@Tropic.spot_intro q8 q20 16 _ 19 rfl rfl) 2 rfl (Tropic.Step.cmp_z _ _ _ _ q23))
                                               have q53 := Tropic.Mag.rootMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q14 q5) q12) q16)
                                               have q54 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q53)
                                               have q55 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q20 8 _ 19 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q54)
                                               have q56 := Tropic.Mag.plus _ _ _ _ q55 _ (@Tropic.Mag.weak q8 q20 _ q32 q5 _ (Tropic.spot_intro q8 q20 2 q5 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 8 _ 19 rfl rfl)
                                                 (@Tropic.Step.cost_lb q8 q5) (Tropic.Step.cmp_z _ _ _ _ q23) (@Tropic.Mag.twoMark q8 _))
                                               have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q8 q20 _ _ (@Tropic.spot_intro q8 q20 15 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 16 _ 19 rfl rfl) x _
                                                 (Tropic.spot_intro q8 q20 4 x 19 rfl rfl) (@Tropic.Op.subRow q8 x _)) _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q18 _ (Tropic.spot_intro q8 q20 7 q18 19 rfl rfl) q10 _
                                                 (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) q15 _ (Tropic.spot_intro q8 q20 6 q15 19 rfl rfl) (@Tropic.Op.subRow q8 q15 q10)))
                                               have q59 := Tropic.Lin.ofZero _ _ true q19 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q58)
                                               have q62 := fun (q60 : ¬Tropic.Good q8 true false q10) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q60)
                                               have q63 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) (Classical.byContradiction q62)
                                               have q64 := Tropic.Lin.plus _ _ _ _ _ q59 (Tropic.Pack.spot (Nat.pow 19 0)) q63
                                               have q67 := fun (q65 : ¬Tropic.Good q8 true false q18) => @Iff.mp (1 < q15) _ (Tropic.Op.ltNot q8 q10 q15) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q15 q10)
                                                 (@Tropic.Step.sign_cover q8 q18 q65))
                                               have q68 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q8 q20 7 q18 19 rfl rfl) (Classical.byContradiction q67)
                                               have q69 := Tropic.spot_intro q8 q20 15 (Tropic.Op.sub q8 x (q5 ^ 2)) 19 rfl rfl
                                               have q70 := @Iff.mp _ (Tropic.Good q8 true true (Tropic.Op.sub q8 x (q5 ^ 2))) (@Tropic.Op.leSub q8 x _) (@And.right _ _ h)
                                               have q71 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q69 q70) (Tropic.Pack.spot (Nat.pow 19 7)) q68
                                               have q79 := Tropic.Mag.twoMark q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q14 q5) q12) q16)
                                               have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q8 q20 9 q9 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                 (@gaps_d q2))) q13 _ (@Tropic.Mag.weak q8 q20 _ q12 q9 _ (Tropic.spot_intro q8 q20 9 q9 19 rfl rfl) q10 _ (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                 (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q8 _ _ q12 (Tropic.Mag.leftMark _ _ _ _ q53))) (@Tropic.checked q8 q20 _ 19 rfl rfl)
                                               have q85 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                               have q86 := @Iff.mp _ (¬Tropic.Cmp q8 q12 q16 q10) (@Iff.refl _) (And.left (And.right q85))
                                               have q87 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q20 _ _ q21) _ (@Tropic.Mag.plus q8 q20 _ _ (@Tropic.Mag.marked q8 q20 _ q16 _ (@Tropic.spot_intro q8 q20 11 _ 19 rfl rfl)
                                                 (@Tropic.Mag.rightMark q8 _ _ q16 q53)) _ (@Tropic.Mag.weak q8 q20 _ q32 q16 _ (Tropic.spot_intro q8 q20 10 q16 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 11 _ 19 rfl rfl)
                                                 (@Tropic.Step.cost_lb q8 q16) (@Tropic.Step.cmp_z q8 q12 q16 q10 q86) q79))
                                               have q88 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q8 q20 10 q16 19 rfl rfl) q86 q13 _ q87 (@Tropic.checked q8 q20 _ 19 rfl rfl)
                                               have q90 := @Iff.mp _ (¬Tropic.Cmp q8 q16 q14 q10) (@Iff.refl _) (@And.right _ _ (And.right q85))
                                               have q91 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q8 q20 12 q14 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 13 _ 19 rfl rfl) (Tropic.Step.cost_lb q8 q14)
                                                 (Tropic.Step.cmp_z _ _ _ _ q90) q79
                                               have q92 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q8 q20 _ q14 _ (@Tropic.spot_intro q8 q20 13 _ 19 rfl rfl) (@Tropic.Mag.leftMark q8 _ q14 q5 q54)) _ q91
                                               have q93 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q20 _ _ q21) _ q92
                                               have q94 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q8 q20 12 q14 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                 (And.right q85))) q13 _ q93 (@Tropic.checked q8 q20 _ 19 rfl rfl)
                                               have q104 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q8 q20 _ (@Tropic.Lin.radd q8 q20 q18 _ (Tropic.spot_intro q8 q20 7 q18 19 rfl rfl) q10 _
                                                 (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) q15 _ (Tropic.spot_intro q8 q20 6 q15 19 rfl rfl) (@Tropic.Op.subRow q8 q15 q10)))
                                               have q105 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) (Classical.byContradiction q62)
                                               have q110 := fun (q108 : Tropic.Good q8 true true q18) => @Iff.mp (1 < q15) _ (Tropic.Op.ltNot q8 q10 q15) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q8 q15 q10) q108)
                                               have q112 := fun (q103 : ¬Tropic.Promo q8 true q18 q15) => have q106 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q8 q20 6 q15 19 rfl rfl) q103 :);
                                                 have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q105 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q106 :);
                                                 (Tropic.Lin.finish q8 q20 true q18 true (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q8 q20 7 q18 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Lin.plus _ _ _ _ _ q104 _ q107) 0 (@Tropic.checked q8 q20 _ 19 rfl rfl) q110 :)
                                               have q113 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q112)
                                               have q117 := fun (q114 : Tropic.Good q8 false false q18) => have q115 := (@Iff.mpr _ (Tropic.Good q8 true true q18) (Tropic.Op.leSub q8 q15 q10) (Tropic.Step.of_zero _ _ true q114) :);
                                                 (@Iff.mp (1 < q15) _ (Tropic.Op.ltNot q8 q10 q15) (And.left (gaps_floorWide q2)) q115 :)
                                               have q118 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q8 q20 7 q18 19 rfl rfl) _ _ (Tropic.spot_intro q8 q20 6 q15 19 rfl rfl) q113 q117 (Tropic.Mag.twoMark q8 q17)
                                               have q120 := Tropic.checked q8 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 0)) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.spot
                                                 (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                 (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 19 7)))))))) 19 rfl rfl
                                               have q122 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q8 q17 _ q12 (@Tropic.Mag.leftMark q8 q17 _ q16 (@Tropic.Mag.rootMark q8 q17)))
                                               have q123 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q20 8 _ 19 rfl rfl) q122
                                               have q124 := Tropic.Mag.plus _ _ _ _ q123 _ (@Tropic.Mag.weak q8 q20 q17 q32 q5 _ (Tropic.spot_intro q8 q20 2 q5 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 8 _ 19 rfl rfl)
                                                 (@Tropic.Step.cost_lb q8 q5) (Tropic.Step.cmp_z _ _ _ _ q23) (Tropic.Mag.twoMark q8 q17))
                                               have q125 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q21) _ q124
                                               have q126 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q8 q20 2 q5 19 rfl rfl) q23 q13 _ q125 (@Tropic.checked q8 q20 _ 19 rfl rfl)
                                               have q127 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 9 q9 19 rfl rfl) _ _ (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                 (Tropic.Step.cmp_z _ _ _ _ q11) (@Tropic.Mag.rightMark q8 q17 _ q12 (@Tropic.Mag.leftMark q8 q17 _ q16 (@Tropic.Mag.rootMark q8 q17)))
                                               have q128 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q8 q20 9 q9 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                 (@gaps_d q2))) q13 _ q127 (@Tropic.checked q8 q20 _ 19 rfl rfl)
                                               have q130 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q8 q20 11 _ 19 rfl rfl) (@Tropic.Mag.rightMark q8 q17 _ q16 (@Tropic.Mag.rootMark q8 q17))
                                               have q131 := Tropic.Mag.plus _ _ _ _ q130 _ (@Tropic.Mag.weak q8 q20 q17 q32 q16 _ (Tropic.spot_intro q8 q20 10 q16 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 11 _ 19 rfl rfl)
                                                 (@Tropic.Step.cost_lb q8 q16) (@Tropic.Step.cmp_z q8 q12 q16 q10 q86) (Tropic.Mag.twoMark q8 q17))
                                               have q132 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q21) _ q131
                                               have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q8 q20 10 q16 19 rfl rfl) q86 q13 _ q132 (@Tropic.checked q8 q20 _ 19 rfl rfl)
                                               have q134 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q21) _ (@Tropic.Mag.plus q8 q20 q17 _ (@Tropic.Mag.marked q8 q20 q17 q14 _ (@Tropic.spot_intro q8 q20 13 _ 19 rfl rfl)
                                                 (@Tropic.Mag.leftMark q8 q17 q14 q15 q29)) _ (@Tropic.Mag.weak q8 q20 q17 q32 q14 _ (Tropic.spot_intro q8 q20 12 q14 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 13 _ 19 rfl rfl)
                                                 (Tropic.Step.cost_lb q8 q14) (Tropic.Step.cmp_z _ _ _ _ q90) (Tropic.Mag.twoMark q8 q17)))
                                               have q135 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q8 q20 12 q14 19 rfl rfl) q90 q13 _ q134 (@Tropic.checked q8 q20 _ 19 rfl rfl)
                                               have q137 := fun (q1 : ¬Scale.Mod q4 q6) => have q27 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q8 q20 q17 _ (@Tropic.Mag.ofMul q8 q20 x _ (@Tropic.spot_intro q8 q20 4 x 19 rfl rfl) _ _
                                                 (@Tropic.spot_intro q8 q20 3 _ 19 rfl rfl) q6 _ (@Tropic.spot_intro q8 q20 1 q6 19 rfl rfl) (@Tropic.Op.divRow q8 x q5) (@Tropic.Step.cmp_z q8 q14 q6 q10 q1))) _ q26 :);
                                                 have q28 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q22 _ q25) _ q27 :); have q41 := (fun (q39 : Tropic.Good q8 false false x) => Tropic.Step.cmp_z q8 q14 q6 q10 q1
                                                 (@Tropic.Step.prod_left q8 x _ q6 (@Tropic.Op.divRow q8 x q5) q39) :); have q46 := (fun (q37 : Tropic.Cmp q8 q32 x q10) => have q42 := (Tropic.Mag.weak _ _ _ _ _ _
                                                 (Tropic.spot_intro q8 q20 4 x 19 rfl rfl) _ _ (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) q37 q41 (Tropic.Mag.twoMark q8 q14) :); have q43 := (Tropic.Mag.plus _ _ _ _
                                                 (@Tropic.Mag.ofUnit q8 q20 q14 _ (@Tropic.Mag.ofMul q8 q20 x _ (Tropic.spot_intro q8 q20 4 x 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 3 _ 19 rfl rfl) q6 _
                                                 (Tropic.spot_intro q8 q20 1 q6 19 rfl rfl) (@Tropic.Op.divRow q8 x q5) (@Tropic.Step.cmp_z q8 q14 q6 q10 q1))) _ (Tropic.Mag.plus _ _ _ _ q38 _ q42) :); have q44 := (Tropic.Mag.plus _ _ _ _
                                                 (@Tropic.Mag.plus q8 q20 q14 _ (@Tropic.Mag.ofUnit q8 q20 q14 _ q21) _ (@Tropic.Mag.ofUnit q8 q20 q14 _ (Tropic.Mag.negUnit _ _ _ q24))) _ q43 :); have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                 (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q6 19 rfl rfl) q1 q13 _ q44 (@Tropic.checked q8 q20 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q45 :) :);
                                                 have q47 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false x _ q36)
                                                 (Tropic.Pack.spot (Nat.pow 19 0)) q47 :); have q50 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q8 (Tropic.Mag.join q8 (Tropic.Mag.join q8 q14 q5) q12) q16) _ (@Tropic.Mag.ofMul q8 q20 x _
                                                 (Tropic.spot_intro q8 q20 4 x 19 rfl rfl) _ _ (@Tropic.spot_intro q8 q20 3 _ 19 rfl rfl) q6 _ (Tropic.spot_intro q8 q20 1 q6 19 rfl rfl) (@Tropic.Op.divRow q8 x q5)
                                                 (@Tropic.Step.cmp_z q8 q14 q6 q10 q1)) :); have q52 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q8 q20 _ _ (@Tropic.Mag.ofUnit q8 q20 _ _ q21) _ (@Tropic.Mag.ofUnit q8 q20 _ _
                                                 (Tropic.Mag.negUnit _ _ _ q24))) _ (Tropic.Mag.plus _ _ _ _ q50 _ q51) :); have q96 := (fun (q49 : Tropic.Cmp q8 q32 x q19) => have q76 := (fun (q74 : Tropic.Good q8 true false q19) =>
                                                 have q75 := (Tropic.Step.sign_zero _ _ q74 (@Iff.mp _ _ (@Tropic.Op.leSub q8 q15 x) (@And.left _ _ h)) :); (Tropic.Step.cmp_link _ _ _ _ q49 q41 q75 :) :); have q78 := (fun
                                                 (q57 : ¬Tropic.Cmp q8 q32 q19 (q5 ^ 2)) => have q72 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q8 q20 16 _ 19 rfl rfl) q57 :); have q73 := (Tropic.Lin.plus _ _ _ _
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))) q72 _ q71 :); (Tropic.Lin.finish q8 q20 true q19 false (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.spot_intro q8 q20 14 q19 19 rfl rfl)
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 19 6))))))) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q73) 0 (@Tropic.checked q8 q20 _ 19 rfl rfl) q76 :) :);
                                                 have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 14 q19 19 rfl rfl) _ _ (Tropic.spot_intro q8 q20 16 (q5 ^ 2) 19 rfl rfl) (Classical.byContradiction q78)
                                                 (Tropic.Step.cmp_link _ _ _ _ q49 q41) q79 :); have q81 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q8 q20 _ q32 x _ (Tropic.spot_intro q8 q20 4 x 19 rfl rfl) q19 _
                                                 (Tropic.spot_intro q8 q20 14 q19 19 rfl rfl) q49 q41 (@Tropic.Mag.twoMark q8 _)) _ q80 :); have q82 := (Tropic.Mag.plus _ _ _ _ q52 _ (Tropic.Mag.plus _ _ _ _ q56 _ q81) :);
                                                 have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q6 19 rfl rfl) q1 q13 _ q82 (@Tropic.checked q8 q20 _ 19 rfl rfl) :);
                                                 have q89 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q83 q84) q88 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q89 q94) :) :);
                                                 have q97 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q8 q20 14 q19 19 rfl rfl) q96 :); have q101 := (fun (q34 : ¬Tropic.Cmp q8 q32 x q18) =>
                                                 have q98 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q8 q20 7 q18 19 rfl rfl) q34 :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 19 14))) q97 (Tropic.Pack.spot (Nat.pow 19 7)) q98 :); (Tropic.Lin.finish q8 q20 false x false (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q8 q20 4 x 19 rfl rfl)
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 19 6)))))) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Pack.spot (Nat.pow 19 7))))
                                                 (Tropic.Lin.plus _ _ _ _ _ q48 _ q99) 0 (@Tropic.checked q8 q20 _ 19 rfl rfl) q41 :) :); have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q8 q20 4 x 19 rfl rfl) _ _
                                                 (Tropic.spot_intro q8 q20 7 q18 19 rfl rfl) (Classical.byContradiction q101) q41 (Tropic.Mag.twoMark q8 q17) :); have q119 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q30 _ q33) _
                                                 (Tropic.Mag.plus _ _ _ _ q102 _ q118) :); have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q8 q20 0 q10 19 rfl rfl) _ _ (Tropic.spot_intro q8 q20 1 q6 19 rfl rfl) q1 q13 _
                                                 (Tropic.Mag.plus _ _ _ _ q28 _ q119) q120 :); have q129 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q121 q126) q128 :); have q136 := (Tropic.Mag.joinOut _ _ _ _
                                                 (Tropic.Mag.joinOut _ _ _ _ q129 q133) q135 :); (Tropic.Mag.finish _ _ q136 :)
                                               exact Classical.byContradiction q137))

set_option maxHeartbeats 20000000 in
theorem legal_rate : Legal (@Here.rate z) := by unfold Here.rate; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_fun fun J_2 r_1 x_2 a_2 => plot_fun fun J_3 r_2 x_3 a_3 =>
                                                  (Plot.app (Plot.app (Scale.legal_sub J_3) (Plot.app (Plot.app (Plot.app (Plot.app (Ticket.legal_rent J_3) (Plot.app (Plot.asLegal a_1 J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                     (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
                                                     (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :) :) (legal_auto 0 J_3) :) (plot_proof fun i => Here.ticket (x_2 (ieval r_2 i)) (x_3 i)) :) :) (Plot.app (Plot.app
  (Scale.legal_res' J_3) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 / ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
  (legal_auto Transfer.Prog.empty J_3) (Plot.app (Plot.asLegal a J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3) :) :) :) :)) (legal_auto (Scale.v
  (Params.d z.toParams)) J_3))) :) (plot_proof fun i => Here.rate._proof_1 (x_2 (ieval r_2 i))) :) :)

set_option maxHeartbeats 4000000 in
theorem Here.code_rate {x s t} (h : Here z x) (hs : z.Live s) (ht : z.Live t)
    (e : z.slotCode s = z.slotCode t) : h.rate hs = h.rate ht := by
  unfold Here.rate Ticket.rent Scale.res'
  have a := h.ticket hs
  have b := h.ticket ht
  have ker := z.ker_same_slot hs ht a.wide.width e
  have nu := (z.near_slot hs ht e).2.2.2
  rw [le_antisymm (a.base_le_base_code b ker) (b.base_le_base_code a ker.symm)]
  rw [Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                         let q2 := z.toParams
                         let q3 := q2.toSettings
                         let q4 := q3.G
                         have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                         let q7 := q3.bar
                         let q8 := Tropic.Step.one q6
                         have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.u) q7 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                         let q10 := Scale.v q3.r
                         have q11 := Tropic.Step.cmp_link q6 q10 q7 q8 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q9)
                         let q12 := Scale.v q3.h
                         let q13 := Scale.v q4
                         let q14 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v (Params.d q2)) q10) q12) q13
                         have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q14)
                         have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                         let q17 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q7) fun h => q12)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h =>
                           Tropic.Step.cost q6 q12) fun h => q13) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q13) fun h => x)) }
                         have q18 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl) (And.right (Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q9) q16
                         have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q11 _ q18
                           (@Tropic.checked q6 q17 _ 7 rfl rfl)
                         have q20 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                         have q21 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q12 q8) (@Iff.refl _) (And.left (And.right q20))
                         have q22 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl)
                         have q23 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q22) _ (@Tropic.Mag.plus q6 q17 q14 _ (@Tropic.Mag.marked q6 q17 q14 q12 _ (@Tropic.spot_intro q6 q17 3 _ 7 rfl rfl)
                           (@Tropic.Mag.rightMark q6 q14 _ q12 q15)) _ (@Tropic.Mag.weak q6 q17 q14 _ q12 _ (Tropic.spot_intro q6 q17 2 q12 7 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 3 _ 7 rfl rfl) (@Tropic.Step.cost_lb q6 q12)
                           (@Tropic.Step.cmp_z q6 q10 q12 q8 q21) (@Tropic.Mag.twoMark q6 q14)))
                         have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q12 7 rfl rfl) q21 q11 _ q23 (@Tropic.checked q6 q17 _ 7 rfl rfl)
                         have q25 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q17 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q6 q14 _ q13 (Tropic.Mag.rootMark q6 q14))
                         have q26 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q13 q8) (@Iff.refl _) (@And.right _ _ (And.right q20))
                         have q27 := Tropic.spot_intro q6 q17 5 (Tropic.Step.cost q6 q13) 7 rfl rfl
                         have q28 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q6) _ _ (Tropic.spot_intro q6 q17 4 q13 7 rfl rfl) _ _ q27 (Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.twoMark q6 q14)
                         have q29 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q22) _ (Tropic.Mag.plus _ _ _ _ q25 _ q28)
                         have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 q13 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q20))) q11 _ q29
                           (@Tropic.checked q6 q17 _ 7 rfl rfl)
                         have q31 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q24) q30
                         have q32 := And.right (@And.left _ _ (@Tropic.Op.impApp _ _ (@Ticket.wide z t x _) b))
                         have q36 := fun (q1 : ¬Scale.Mod q4 x) => have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 6 x 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl) q32 (Tropic.Step.cmp_z q6 q13 x q8 q1)
                           (@Tropic.Mag.leftMark q6 q14 _ q10 (Tropic.Mag.leftMark _ _ _ _ q15)) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl) _ _
                           (Tropic.spot_intro q6 q17 6 x 7 rfl rfl) q1 q11 _ q33 (@Tropic.checked q6 q17 _ 7 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q34) :)
                         exact Classical.byContradiction q36)) (by (set_option backward.isDefEq.respectTransparency false in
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
                                                                    let q13 := Scale.v q4
                                                                    let q14 := slotCap q2
                                                                    let q15 := floorWide q2
                                                                    let q16 := Scale.v (Params.d q2)
                                                                    let q17 := Scale.v q3.h
                                                                    let q18 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q13 q14) q15) q16) q11) q17
                                                                    have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q18)
                                                                    have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
                                                                    have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
                                                                    let q22 := HB.ell (Slot.I t)
                                                                    let q23 := Slot.t t * Slot.ell t
                                                                    let q24 := (Slot.a t)⁻¹
                                                                    let q25 := Slot.mu t / Slot.a t
                                                                    let q26 := Tropic.Op.sub q6 (Slot.nu t) q25
                                                                    let q27 := Slot.mu s / Slot.b s
                                                                    let q28 := Tropic.Op.sub q6 q27 (Slot.nu s)
                                                                    let q29 := HB.b (Slot.I s)
                                                                    have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                    let q31 := 2 * Slot.a s
                                                                    let q32 := Tropic.Op.sub q6 q29 q31
                                                                    let q33 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q9) (Tropic.fork q6 1 (fun h =>
                                                                                                       Slot.nu s) fun h => Tropic.Step.cost q6 q14)) (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q14) fun h => Slot.t t) (Tropic.fork q6 5
                                                                                                       (fun h => q22) fun h => q23))) (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7 (fun h => q24) fun h => q25) (Tropic.fork q6 9
                                                                                                       (fun h => q26) fun h => q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Tropic.Step.cost q6 q15) fun h => q16) (Tropic.fork q6 13
                                                                                                       (fun h => Tropic.Step.cost q6 q16) fun h => q8)))) (Tropic.fork q6 22 (Tropic.fork q6 18 (Tropic.fork q6 16 (Tropic.fork q6 15 (fun h =>
                                                                      q17) fun h => Tropic.Step.cost q6 q17) (Tropic.fork q6 17 (fun h => q13) fun h => Tropic.Step.cost q6 q13)) (Tropic.fork q6 20 (Tropic.fork q6 19 (fun h =>
                                                                      Slot.nu s - Slot.nu t) fun h => Slot.nu t) (Tropic.fork q6 21 (fun h => Tropic.Op.sub q6 q24 q14) fun h => Tropic.Op.sub q6 (Slot.t t) q14))) (Tropic.fork q6 26
                                                                      (Tropic.fork q6 24 (Tropic.fork q6 23 (fun h => Tropic.Op.sub q6 q9 q22) fun h => q28) (Tropic.fork q6 25 (fun h => q27) fun h => Tropic.Op.sub q6 q29 (HB.a (Slot.I s))))
                                                                      (Tropic.fork q6 28 (Tropic.fork q6 27 (fun h => HB.a (Slot.I s)) fun h => q29) (Tropic.fork q6 29 (fun h => q31) fun h => q32)))) }
                                                                    have q34 := Tropic.spot_intro q6 q33 2 (Tropic.Step.cost q6 q14) 25 rfl rfl
                                                                    have q35 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q34 q21) 2
                                                                    have q36 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q14 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                                    let q37 := Tropic.Step.two q6
                                                                    have q38 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q33 3 q14 25 rfl rfl) _ _ q34 (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                                      (Tropic.Mag.twoMark q6 q18)
                                                                    have q39 := Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.times _ _ _ _ q38 2)
                                                                    let q41 := Tropic.Step.zero q6
                                                                    have q43 := fun (q40 : Tropic.Good q6 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q6 true true (Slot.t t)) (Tropic.Op.ltNot q6 q41 (Slot.t t))
                                                                      (Slot.t_pos t) (Tropic.Step.of_zero q6 (Slot.t t) true q40)
                                                                    have q46 := fun (q44 : Tropic.Good q6 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q6 true true q22) (Tropic.Op.ltNot q6 q41 q22) (HB.ell_pos (Slot.I t))
                                                                      (Tropic.Step.of_zero q6 q22 true q44)
                                                                    have q47 := Tropic.Step.prod_nz q6 (Slot.t t) q22 q23 rfl q43 q46
                                                                    have q48 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q33 4 (Slot.t t) 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 5 q22 25 rfl rfl) _ _
                                                                      (Tropic.spot_intro q6 q33 6 q23 25 rfl rfl) rfl q47
                                                                    have q51 := fun (q49 : Tropic.Good q6 false false q24) => @Iff.mp (0 < HB.a (Slot.I t)) (¬Tropic.Good q6 true true (HB.a (Slot.I t))) (Tropic.Op.ltNot q6 q41 (HB.a
                                                                      (Slot.I t))) (HB.a_pos (Slot.I t)) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ q24 rfl _ _) (@Tropic.Step.of_zero q6 q24 _ q49))
                                                                    have q52 := Tropic.Step.prod_nz q6 q23 q24 q25 (Tropic.Op.divRow q6 q23 (HB.a (Slot.I t))) q47 q51
                                                                    have q53 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q33 6 q23 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 7 q24 25 rfl rfl) _ _
                                                                      (Tropic.spot_intro q6 q33 8 q25 25 rfl rfl) (Tropic.Op.divRow q6 q23 (HB.a (Slot.I t))) q52
                                                                    have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q48) _ (Tropic.Mag.ofUnit _ _ q18 _ q53)
                                                                    have q55 := Tropic.spot_intro q6 q33 1 (Slot.nu s) 25 rfl rfl
                                                                    have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q33 _ (@Tropic.Lin.radd q6 q33 _ _ (@Tropic.spot_intro q6 q33 19 _ 25 rfl rfl) _ _
                                                                      (@Tropic.spot_intro q6 q33 20 _ 25 rfl rfl) _ _ q55 (@Tropic.Op.subRow q6 _ _))) _ (@Tropic.Lin.rzNeg q6 q33 _ (@Tropic.Lin.radd q6 q33 q26 _
                                                                      (Tropic.spot_intro q6 q33 9 q26 25 rfl rfl) q25 _ (Tropic.spot_intro q6 q33 8 q25 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q33 20 _ 25 rfl rfl)
                                                                      (@Tropic.Op.subRow q6 _ q25)))
                                                                    have q58 := Tropic.spot_intro q6 q33 19 (Slot.nu s - Slot.nu t) 25 rfl rfl
                                                                    have q70 := And.left (@And.right _ _ (@Tropic.Op.impApp _ _ (@Ticket.live z t x _) b))
                                                                    have q71 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q24 q14)) (Tropic.Op.leSub q6 q24 q14) q70
                                                                    have q72 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q6 q33 21 _ 25 rfl rfl) q71
                                                                    have q77 := fun (q75 : Tropic.Good q6 true true q24) => @Iff.mp (0 < HB.a (Slot.I t)) (¬Tropic.Good q6 true true (HB.a (Slot.I t))) (Tropic.Op.ltNot q6 q41 (HB.a
                                                                      (Slot.I t))) (HB.a_pos (Slot.I t)) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ q24 rfl _ _) q75)
                                                                    have q79 := fun (q68 : ¬Tropic.Promo q6 true q24 q14) => have q69 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q33 3 q14 25 rfl rfl) q68 :);
                                                                      have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))) q72 :);
                                                                      have q74 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q33 _ q24 _ (@Tropic.Lin.radd q6 q33 _ _ (@Tropic.spot_intro q6 q33 21 _ 25 rfl rfl) q14 _
                                                                      (Tropic.spot_intro q6 q33 3 q14 25 rfl rfl) q24 _ (Tropic.spot_intro q6 q33 7 q24 25 rfl rfl) (@Tropic.Op.subRow q6 q24 q14))) _ q73 :);
                                                                      (Tropic.Lin.finish q6 q33 true q24 true (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.spot_intro q6 q33 7 q24 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 21)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))))) q74 0 (@Tropic.checked q6 q33 _ 25 rfl rfl) q77 :)
                                                                    have q80 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q79)
                                                                    have q81 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q33 7 q24 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 3 q14 25 rfl rfl) q80 q51 (Tropic.Mag.twoMark q6 q18)
                                                                    have q84 := And.right (@And.right _ _ (@Tropic.Op.impApp _ _ (@Ticket.live z t x _) b))
                                                                    have q85 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t t) q14)) (Tropic.Op.leSub q6 (Slot.t t) q14) q84
                                                                    have q86 := Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ (@Tropic.spot_intro q6 q33 22 _ 25 rfl rfl) q85
                                                                    have q90 := fun (q82 : ¬Tropic.Cmp q6 q37 (Slot.t t) q14) => have q83 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q33 3 q14 25 rfl rfl) q82 :);
                                                                      have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q83 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22))) q86 :);
                                                                      have q88 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q33 _ _ _ (@Tropic.Lin.radd q6 q33 _ _ (@Tropic.spot_intro q6 q33 22 _ 25 rfl rfl) q14 _
                                                                      (Tropic.spot_intro q6 q33 3 q14 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 4 (Slot.t t) 25 rfl rfl) (@Tropic.Op.subRow q6 _ q14))) _ q87 :);
                                                                      (Tropic.Lin.finish q6 q33 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.spot_intro q6 q33 4 (Slot.t t) 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 22)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus
                                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22))))) q88 0 (@Tropic.checked q6 q33 _ 25 rfl rfl) (@Iff.mp _ _
                                                                      (Tropic.Op.ltNot q6 q41 (Slot.t t)) (Slot.t_pos t)) :)
                                                                    have q91 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q33 4 (Slot.t t) 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 3 q14 25 rfl rfl)
                                                                      (Classical.byContradiction q90) q43 (Tropic.Mag.twoMark q6 q18)
                                                                    have q93 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzNeg q6 q33 _ (@Tropic.Lin.radd q6 q33 _ _ (@Tropic.spot_intro q6 q33 23 _ 25 rfl rfl) q22 _
                                                                      (Tropic.spot_intro q6 q33 5 q22 25 rfl rfl) q9 _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) (@Tropic.Op.subRow q6 q9 q22)))
                                                                    have q97 := fun (q95 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q9 q22)) => @Iff.mp (q22 < 1) _ (Tropic.Op.ltNot q6 q22 q9) (Slot.ell_lt t) (@Iff.mpr _ _
                                                                      (@Tropic.Op.leSub q6 q9 q22) (@Tropic.Step.sign_cover q6 _ q95))
                                                                    have q98 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q6 q33 23 _ 25 rfl rfl) (Classical.byContradiction q97)
                                                                    have q101 := fun (q92 : ¬Tropic.Cmp q6 q37 q22 q9) => have q94 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) q92 :);
                                                                      have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q94 (Tropic.Pack.spot (Nat.pow 25 23)) q98 :);
                                                                      (Tropic.Lin.finish q6 q33 true q22 true (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.spot_intro q6 q33 5 q22 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 23)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.spot (Nat.pow 25 23)))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q99) 0
                                                                         (@Tropic.checked q6 q33 _ 25 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q6 q41 q22) (HB.ell_pos (Slot.I t))) :)
                                                                    have q102 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q33 5 q22 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) (Classical.byContradiction q101) q46
                                                                      (Tropic.Mag.twoMark q6 q18)
                                                                    have q106 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q15 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                                    have q107 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl)
                                                                    have q108 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q107) _ (@Tropic.Mag.plus q6 q33 q18 _ (@Tropic.Mag.marked q6 q33 q18 q15 _
                                                                      (@Tropic.spot_intro q6 q33 11 _ 25 rfl rfl) (@Tropic.Mag.rightMark q6 q18 _ q15 q20)) _ (@Tropic.Mag.weak q6 q33 q18 q37 q15 _
                                                                      (Tropic.spot_intro q6 q33 10 q15 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q33 11 _ 25 rfl rfl) (@Tropic.Step.cost_lb q6 q15) (@Tropic.Step.cmp_z q6 q14 q15 q9 q106)
                                                                      (Tropic.Mag.twoMark q6 q18)))
                                                                    have q109 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 10 q15 25 rfl rfl) q106 q12 _ q108
                                                                      (@Tropic.checked q6 q33 _ 25 rfl rfl)
                                                                    have q110 := @Iff.mp _ (¬Tropic.Cmp q6 q15 q16 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                                    have q111 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q33 13 _ 25 rfl rfl) (@Tropic.Mag.rightMark q6 q18 _ q16 (Tropic.Mag.leftMark _ _ _ _ q19))
                                                                    have q112 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q16 q9) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                                                    have q113 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q33 12 q16 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q33 13 _ 25 rfl rfl) (Tropic.Step.cost_lb q6 q16)
                                                                      (Tropic.Step.cmp_z _ _ _ _ q112) (Tropic.Mag.twoMark q6 q18)
                                                                    have q114 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q107) _ (Tropic.Mag.plus _ _ _ _ q111 _ q113)
                                                                    have q115 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 12 q16 25 rfl rfl) q110 q12 _ q114
                                                                      (@Tropic.checked q6 q33 _ 25 rfl rfl)
                                                                    have q117 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q33 14 q8 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                                      (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q6 q18 _ q11 q19)
                                                                    have q118 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 14 q8 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                      (@And.right _ _ (@gaps_d q2))) q12 _ q117 (@Tropic.checked q6 q33 _ 25 rfl rfl)
                                                                    have q119 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                    have q120 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q17 q9) (@Iff.refl _) (And.left (And.right q119))
                                                                    have q121 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q107) _ (@Tropic.Mag.plus q6 q33 q18 _ (@Tropic.Mag.marked q6 q33 q18 q17 _
                                                                      (@Tropic.spot_intro q6 q33 16 _ 25 rfl rfl) (@Tropic.Mag.rightMark q6 q18 _ q17 (Tropic.Mag.rootMark q6 q18))) _ (@Tropic.Mag.weak q6 q33 q18 q37 q17 _
                                                                      (Tropic.spot_intro q6 q33 15 q17 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q33 16 _ 25 rfl rfl) (@Tropic.Step.cost_lb q6 q17) (@Tropic.Step.cmp_z q6 q11 q17 q9 q120)
                                                                      (Tropic.Mag.twoMark q6 q18)))
                                                                    have q122 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 15 q17 25 rfl rfl) q120 q12 _ q121
                                                                      (@Tropic.checked q6 q33 _ 25 rfl rfl)
                                                                    have q124 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
                                                                    have q125 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q33 18 _ 25 rfl rfl) q124
                                                                    have q126 := @Iff.mp _ (¬Tropic.Cmp q6 q17 q13 q9) (@Iff.refl _) (@And.right _ _ (And.right q119))
                                                                    have q127 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q33 17 q13 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q33 18 _ 25 rfl rfl) (Tropic.Step.cost_lb q6 q13)
                                                                      (Tropic.Step.cmp_z _ _ _ _ q126) (Tropic.Mag.twoMark q6 q18)
                                                                    have q128 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q107) _ (Tropic.Mag.plus _ _ _ _ q125 _ q127)
                                                                    have q129 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 17 q13 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                      (@And.right _ _ (And.right q119))) q12 _ q128 (@Tropic.checked q6 q33 _ 25 rfl rfl)
                                                                    have q139 := Tropic.spot_intro q6 q33 20 (Slot.nu t) 25 rfl rfl
                                                                    have q140 := Tropic.Lin.radd _ _ _ _ q58 _ _ q139 _ _ q55 (Tropic.Op.subRow q6 (Slot.nu s) (Slot.nu t))
                                                                    have q141 := Tropic.Lin.rzPlus _ _ _ q140 _ (@Tropic.Lin.rzPlus q6 q33 _ (@Tropic.Lin.radd q6 q33 q28 _ (@Tropic.spot_intro q6 q33 24 q28 25 rfl rfl) _ _ q55 q27 _
                                                                      (@Tropic.spot_intro q6 q33 25 q27 25 rfl rfl) (@Tropic.Op.subRow q6 q27 _)) _ (@Tropic.Lin.radd q6 q33 q26 _ (Tropic.spot_intro q6 q33 9 q26 25 rfl rfl) q25 _
                                                                      (Tropic.spot_intro q6 q33 8 q25 25 rfl rfl) _ _ q139 (@Tropic.Op.subRow q6 _ q25)))
                                                                    have q153 := fun (q151 : ¬Tropic.Good q6 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s)) (Tropic.Op.ltNot q6 q41 (Slot.t s))
                                                                      (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q151)
                                                                    have q156 := fun (q154 : ¬Tropic.Good q6 true false (HB.ell (Slot.I s))) => @Iff.mp (0 < HB.ell (Slot.I s)) (¬Tropic.Good q6 true true (HB.ell (Slot.I s)))
                                                                      (Tropic.Op.ltNot q6 q41 (HB.ell (Slot.I s))) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q154)
                                                                    have q157 := Tropic.Step.prod_sign q6 (Slot.t s) (HB.ell (Slot.I s)) (Slot.t s * Slot.ell s) rfl false false (Classical.byContradiction q153)
                                                                      (Classical.byContradiction q156)
                                                                    let q158 := Tropic.Op.inv q6 q29
                                                                    have q160 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q33 _ (@Tropic.Lin.radd q6 q33 _ _ (@Tropic.spot_intro q6 q33 26 _ 25 rfl rfl) _ _
                                                                      (@Tropic.spot_intro q6 q33 27 _ 25 rfl rfl) q29 _ (Tropic.spot_intro q6 q33 28 q29 25 rfl rfl) (@Tropic.Op.subRow q6 q29 _))) 2
                                                                    have q161 := Tropic.spot_intro q6 q33 27 (HB.a (Slot.I s)) 25 rfl rfl
                                                                    have q162 := Tropic.Op.scaleMul q6 2 (HB.a (Slot.I s)) q31 1 2 rfl (Tropic.Op.castRow q6 2)
                                                                    have q163 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q33 29 q31 25 rfl rfl) _ _ q161 _ _ q162
                                                                    have q164 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q33 30 q32 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 29 q31 25 rfl rfl) _ _
                                                                      (Tropic.spot_intro q6 q33 28 q29 25 rfl rfl) (Tropic.Op.subRow q6 q29 q31)
                                                                    have q165 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q163) _ q164
                                                                    have q166 := Tropic.Lin.ofZero _ _ true q29 _ (Tropic.Lin.rzPlus _ _ _ q160 _ q165)
                                                                    have q169 := fun (q167 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q29 (HB.a (Slot.I s)))) => Iff.mp (Tropic.Op.ltNot q6 (HB.a (Slot.I s)) q29) (HB.lt (Slot.I s))
                                                                      (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q29 _) (@Tropic.Step.sign_cover q6 _ q167))
                                                                    have q170 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (@Tropic.spot_intro q6 q33 26 _ 25 rfl rfl) (Classical.byContradiction q169)
                                                                    have q171 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 26)) q170 2
                                                                    have q172 := @Iff.mp _ (Tropic.Good q6 true true q32) (Tropic.Op.leSub q6 q29 q31) (b_le s)
                                                                    have q173 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q6 q33 30 q32 25 rfl rfl) q172
                                                                    have q174 := Tropic.Lin.plus q6 q33 true q29 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 26)) 2) q171 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 30))) q173
                                                                    have q176 := fun (q159 : ¬Tropic.Good q6 true false q29) => Tropic.Lin.finish q6 q33 true q29 false (Tropic.Pack.spot (Nat.pow 25 28))
                                                                      (Tropic.spot_intro q6 q33 28 q29 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 25 26)) (Tropic.Pack.spot (Nat.pow 25 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 28))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 29)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 27)) 2)))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 30)) (Tropic.Pack.spot (Nat.pow 25 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 28)))))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 26)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 30))))) (Tropic.Lin.plus _ _ _ _ _ q166 _ q174) 0
                                                                      (@Tropic.checked q6 q33 _ 25 rfl rfl) q159
                                                                    have q177 := Iff.mpr (Tropic.Step.inv_good q6 q29 q158 rfl true false) (Classical.byContradiction q176)
                                                                    have q178 := Tropic.Step.prod_sign q6 (Slot.t s * Slot.ell s) q158 q27 (Tropic.Op.divRow q6 (Slot.t s * Slot.ell s) q29) false false q157 q177
                                                                    have q179 := fun (q150 : Tropic.Promo q6 false q26 q27) => Tropic.Step.promo_sign _ _ _ _ q150 q178
                                                                    have q180 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q33 25 q27 25 rfl rfl) q179
                                                                    have q181 := @Iff.mp _ (Tropic.Good q6 true true q28) (Tropic.Op.leSub q6 q27 (Slot.nu s)) (And.left (Slot.nu_bounds s))
                                                                    have q182 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q6 q33 24 q28 25 rfl rfl) q181
                                                                    have q196 := Tropic.checked q6 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))) 2) (Tropic.Pack.times (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))))) 25 rfl rfl
                                                                    have q201 := fun (q1 : ¬Scale.Mod q4 (Slot.nu s)) => have q64 := (fun (q59 : Tropic.Cmp q6 q37 (Slot.nu s) (Slot.nu s - Slot.nu t)) =>
                                                                      have q60 := (Tropic.Step.cmp_link _ _ _ _ q59 (Tropic.Step.cmp_z q6 q13 (Slot.nu s) q9 q1) :); have q61 := (Tropic.Mag.strong _ _ q13 _ _ _ q58 _ _
                                                                      (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) nu) q60 :); have q62 := (Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ q58 q59 (Tropic.Step.cmp_z q6 q13
                                                                      (Slot.nu s) q9 q1) (Tropic.Mag.twoMark q6 q13) :); have q63 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) _ _ q55 q1 q12 _
                                                                      (Tropic.Mag.plus _ _ _ _ q61 _ q62) (@Tropic.checked q6 q33 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q63 :) :); have q65 := (Tropic.Lin.plus q6 q33 false (Slot.nu s)
                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.spot (Nat.pow 25 20))) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 8)))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20)))))) (Tropic.Lin.ofZero _ _ false (Slot.nu s) _ q57) (Tropic.Pack.spot (Nat.pow 25 19))
                                                                      (Tropic.Lin.ofSmall _ _ false _ false _ _ q58 q64) :); have q131 := (fun (q66 : Tropic.Cmp q6 q37 (Slot.nu s) q25) => have q67 := (Tropic.Mag.weak _ _ _ _ _ _ q55 _ _
                                                                      (Tropic.spot_intro q6 q33 8 q25 25 rfl rfl) q66 (Tropic.Step.cmp_z q6 q13 (Slot.nu s) q9 q1) (Tropic.Mag.twoMark q6 q18) :); have q103 := (Tropic.Mag.plus _ _ _ _
                                                                      (Tropic.Mag.plus _ _ _ _ q67 _ q81) _ (Tropic.Mag.plus _ _ _ _ q91 _ q102) :); have q104 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q54) _ q103 :);
                                                                      have q105 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) _ _ q55 q1 q12 _ q104 (@Tropic.checked q6 q33 _ 25 rfl rfl) :);
                                                                      have q116 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q105 q109) q115 :); have q123 := (Tropic.Mag.joinOut _ _ _ _
                                                                      (Tropic.Mag.joinOut _ _ _ _ q116 q118) q122 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q123 q129) :) :);
                                                                      have q132 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q33 8 q25 25 rfl rfl) q131 :); have q136 := (fun (q56 : ¬Tropic.Cmp q6 q37
                                                                      (Slot.nu s) q26) => have q133 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q33 9 q26 25 rfl rfl) q56 :); have q134 := (Tropic.Lin.plus _ _ _ _
                                                                      (Tropic.Pack.spot (Nat.pow 25 8)) q132 (Tropic.Pack.spot (Nat.pow 25 9)) q133 :); (Tropic.Lin.finish q6 q33 false (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 25 1)) q55
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.spot
                                                                      (Nat.pow 25 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9))
                                                                      (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20)))))) (Tropic.Pack.spot (Nat.pow 25 19))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Lin.plus _ _ _ _ _ q65 _ q134) 0 (@Tropic.checked q6 q33 _ 25 rfl rfl) (Tropic.Step.cmp_z q6 q13
                                                                      (Slot.nu s) q9 q1) :) :); have q137 := (Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ (Tropic.spot_intro q6 q33 9 q26 25 rfl rfl) (Classical.byContradiction q136)
                                                                      (Tropic.Step.cmp_z q6 q13 (Slot.nu s) q9 q1) (Tropic.Mag.twoMark q6 q18) :); have q143 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q136)
                                                                      (Tropic.Step.cmp_z q6 q13 (Slot.nu s) q9 q1) :); have q148 := (fun (q142 : Tropic.Promo q6 true q26 (Slot.nu s - Slot.nu t)) =>
                                                                      have q144 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q142) q143 :); have q145 := (Tropic.Mag.strong _ _ q13 _ _ _ q58 _ _
                                                                      (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) nu) q144 :); have q146 := (Tropic.Mag.plus _ _ _ _ q145 _ (@Tropic.Mag.plus q6 q33 q13 _
                                                                      (@Tropic.Mag.weak q6 q33 q13 q37 _ _ q55 q26 _ (Tropic.spot_intro q6 q33 9 q26 25 rfl rfl) (Classical.byContradiction q136) (Tropic.Step.cmp_z q6 q13 (Slot.nu s) q9 q1)
                                                                      (Tropic.Mag.twoMark q6 q13)) _ (@Tropic.Mag.weak q6 q33 q13 q37 q26 _ (Tropic.spot_intro q6 q33 9 q26 25 rfl rfl) _ _ q58 (Tropic.Step.promo_cmp _ _ _ _ q142) q143
                                                                      (Tropic.Mag.twoMark q6 q13))) :); have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) _ _ q55 q1 q12 _ q146
                                                                      (@Tropic.checked q6 q33 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q147 :) :); have q149 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q141)
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q58 q148) :); have q189 := (fun (q186 : Tropic.Good q6 true false q26) =>
                                                                      have q187 := (Tropic.Step.sign_zero _ _ q186 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q25) (@And.right _ _ (@Slot.nu_bounds t))) :); (Tropic.Step.cmp_link _ _ _ _
                                                                      (Classical.byContradiction q136) (Tropic.Step.cmp_z q6 q13 (Slot.nu s) q9 q1) q187 :) :); have q191 := (fun (q138 : ¬Tropic.Cmp q6 q37 q26 q25) =>
                                                                      have q183 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q33 8 q25 25 rfl rfl) q138 :); have q184 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 25 24))) q182 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q183 :); have q185 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                      (Nat.pow 25 25)) q180 _ q184 :); (Tropic.Lin.finish q6 q33 true q26 false (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.spot_intro q6 q33 9 q26 25 rfl rfl) (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.spot (Nat.pow 25 20))) (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 24)) (Tropic.Pack.spot (Nat.pow 25 1)))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 8)))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 19)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 25))
                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))) (Tropic.Lin.plus _ _ _ _ _ q149 _ q185) 0
                                                                      (@Tropic.checked q6 q33 _ 25 rfl rfl) q189 :) :); have q192 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q33 9 q26 25 rfl rfl) _ _
                                                                      (Tropic.spot_intro q6 q33 8 q25 25 rfl rfl) (Classical.byContradiction q191) q143 (Tropic.Mag.twoMark q6 q18) :); have q193 := (Tropic.Mag.plus _ _ _ _ q91 _
                                                                      (Tropic.Mag.plus _ _ _ _ q102 _ q192) :); have q194 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q137 _ q81) _ q193 :); have q195 := (Tropic.Mag.plus _ _ _ _
                                                                      (Tropic.Mag.plus _ _ _ _ q39 _ q54) _ q194 :); have q197 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) _ _ q55 q1 q12 _ q195 q196 :);
                                                                      have q198 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q197 q109) q115 :); have q199 := (Tropic.Mag.joinOut _ _ _ _
                                                                      (Tropic.Mag.joinOut _ _ _ _ q198 q118) q122 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q199 q129) :)
                                                                    exact Classical.byContradiction q201)),Scale.res_mul (by 
                                                          (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 := z.toParams
                                                           let q3 := q2.toSettings
                                                           let q4 := q3.G
                                                           have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                           let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                           let q7 := q3.bar
                                                           let q8 := Tropic.Step.one q6
                                                           have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.u) q7 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                           let q10 := Scale.v q3.r
                                                           have q11 := Tropic.Step.cmp_link q6 q10 q7 q8 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q9)
                                                           let q12 := Scale.v q3.h
                                                           let q13 := Scale.v q4
                                                           let q14 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Scale.v (Params.d q2)) q10) q12) q13
                                                           have q15 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q14)
                                                           have q16 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q15)
                                                           let q17 : (Tropic.Basis q6) := { base := 7, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q7) fun h => q12)) (Tropic.fork q6 4
                                                             (Tropic.fork q6 3 (fun h => Tropic.Step.cost q6 q12) fun h => q13) (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q13) fun h => x)) }
                                                           have q18 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 1 q7 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl) (And.right (Settings.on_r q3))
                                                             (Tropic.Step.cmp_z _ _ _ _ q9) q16
                                                           have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 7 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                             (@gaps_d q2))) q11 _ q18 (@Tropic.checked q6 q17 _ 7 rfl rfl)
                                                           have q20 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                           have q21 := @Iff.mp _ (¬Tropic.Cmp q6 q10 q12 q8) (@Iff.refl _) (And.left (And.right q20))
                                                           have q22 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl)
                                                           have q23 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q22) _ (@Tropic.Mag.plus q6 q17 q14 _ (@Tropic.Mag.marked q6 q17 q14 q12 _ (@Tropic.spot_intro q6 q17 3 _ 7 rfl rfl)
                                                             (@Tropic.Mag.rightMark q6 q14 _ q12 q15)) _ (@Tropic.Mag.weak q6 q17 q14 _ q12 _ (Tropic.spot_intro q6 q17 2 q12 7 rfl rfl) _ _ (@Tropic.spot_intro q6 q17 3 _ 7 rfl rfl)
                                                             (@Tropic.Step.cost_lb q6 q12) (@Tropic.Step.cmp_z q6 q10 q12 q8 q21) (@Tropic.Mag.twoMark q6 q14)))
                                                           have q24 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 2 q12 7 rfl rfl) q21 q11 _ q23
                                                             (@Tropic.checked q6 q17 _ 7 rfl rfl)
                                                           have q25 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q17 5 _ 7 rfl rfl) (@Tropic.Mag.rightMark q6 q14 _ q13 (Tropic.Mag.rootMark q6 q14))
                                                           have q26 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q13 q8) (@Iff.refl _) (@And.right _ _ (And.right q20))
                                                           have q27 := Tropic.spot_intro q6 q17 5 (Tropic.Step.cost q6 q13) 7 rfl rfl
                                                           have q28 := Tropic.Mag.weak _ _ _ (Tropic.Step.two q6) _ _ (Tropic.spot_intro q6 q17 4 q13 7 rfl rfl) _ _ q27 (Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q26)
                                                             (Tropic.Mag.twoMark q6 q14)
                                                           have q29 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q14 _ q22) _ (Tropic.Mag.plus _ _ _ _ q25 _ q28)
                                                           have q30 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 4 q13 7 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                             (And.right q20))) q11 _ q29 (@Tropic.checked q6 q17 _ 7 rfl rfl)
                                                           have q31 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q19 q24) q30
                                                           have q32 := And.right (@And.left _ _ (@Tropic.Op.impApp _ _ (@Ticket.wide z t x _) b))
                                                           have q36 := fun (q1 : ¬Scale.Mod q4 x) => have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q17 6 x 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl) q32
                                                             (Tropic.Step.cmp_z q6 q13 x q8 q1) (@Tropic.Mag.leftMark q6 q14 _ q10 (Tropic.Mag.leftMark _ _ _ _ q15)) :); have q34 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                             (Tropic.spot_intro q6 q17 0 q8 7 rfl rfl) _ _ (Tropic.spot_intro q6 q17 6 x 7 rfl rfl) q1 q11 _ q33 (@Tropic.checked q6 q17 _ 7 rfl rfl) :);
                                                             (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q31 q34) :)
                                                           exact Classical.byContradiction q36)) (by (set_option backward.isDefEq.respectTransparency false in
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
                                                                                                      let q13 := Scale.v q4
                                                                                                      let q14 := slotCap q2
                                                                                                      let q15 := floorWide q2
                                                                                                      let q16 := Scale.v (Params.d q2)
                                                                                                      let q17 := Scale.v q3.h
                                                                                                      let q18 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q13 q14) q15) q16) q11) q17
                                                                                                      have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q18)
                                                                                                      have q20 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q19)
                                                                                                      have q21 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
                                                                                                      let q22 := HB.ell (Slot.I s)
                                                                                                      let q23 := Slot.t s * Slot.ell s
                                                                                                      let q24 := (Slot.a s)⁻¹
                                                                                                      let q25 := Slot.mu s / Slot.a s
                                                                                                      let q26 := Tropic.Op.sub q6 (Slot.nu s) q25
                                                                                                      let q27 := Slot.mu t / Slot.b t
                                                                                                      let q28 := Tropic.Op.sub q6 q27 (Slot.nu t)
                                                                                                      let q29 := HB.b (Slot.I t)
                                                                                                      have q30 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                      let q31 := 2 * Slot.a t
                                                                                                      let q32 := Tropic.Op.sub q6 q29 q31
                                                                                                      let q33 : (Tropic.Basis q6) := { base := 25, env := Tropic.fork q6 14 (Tropic.fork q6 6 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q9)
                                                                                                                                         (Tropic.fork q6 1 (fun h => Slot.nu t) fun h => Tropic.Step.cost q6 q14)) (Tropic.fork q6 4
                                                                                                                                         (Tropic.fork q6 3 (fun h => q14) fun h => Slot.t s) (Tropic.fork q6 5 (fun h => q22) fun h => q23)))
                                                                                                                                         (Tropic.fork q6 10 (Tropic.fork q6 8 (Tropic.fork q6 7 (fun h => q24) fun h => q25) (Tropic.fork q6 9
                                                                                                                                         (fun h => q26) fun h => q15)) (Tropic.fork q6 12 (Tropic.fork q6 11 (fun h => Tropic.Step.cost q6 q15)
                                                                                                                                         fun h => q16) (Tropic.fork q6 13 (fun h => Tropic.Step.cost q6 q16) fun h => q8)))) (Tropic.fork q6 22
                                                                                                        (Tropic.fork q6 18 (Tropic.fork q6 16 (Tropic.fork q6 15 (fun h => q17) fun h => Tropic.Step.cost q6 q17) (Tropic.fork q6 17 (fun h =>
                                                                                                        q13) fun h => Tropic.Step.cost q6 q13)) (Tropic.fork q6 20 (Tropic.fork q6 19 (fun h => Slot.nu s - Slot.nu t) fun h => Slot.nu s)
                                                                                                        (Tropic.fork q6 21 (fun h => Tropic.Op.sub q6 q24 q14) fun h => Tropic.Op.sub q6 (Slot.t s) q14))) (Tropic.fork q6 26 (Tropic.fork q6 24
                                                                                                        (Tropic.fork q6 23 (fun h => Tropic.Op.sub q6 q9 q22) fun h => q28) (Tropic.fork q6 25 (fun h => q27) fun h => Tropic.Op.sub q6 q29
                                                                                                        (HB.a (Slot.I t)))) (Tropic.fork q6 28 (Tropic.fork q6 27 (fun h => HB.a (Slot.I t)) fun h => q29) (Tropic.fork q6 29 (fun h => q31)
                                                                                                        fun h => q32)))) }
                                                                                                      have q34 := Tropic.spot_intro q6 q33 2 (Tropic.Step.cost q6 q14) 25 rfl rfl
                                                                                                      have q35 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q34 q21) 2
                                                                                                      have q36 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q14 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                                                                      let q37 := Tropic.Step.two q6
                                                                                                      have q38 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q33 3 q14 25 rfl rfl) _ _ q34 (Tropic.Step.cost_lb q6 q14)
                                                                                                        (Tropic.Step.cmp_z _ _ _ _ q36) (Tropic.Mag.twoMark q6 q18)
                                                                                                      have q39 := Tropic.Mag.plus _ _ _ _ q35 _ (Tropic.Mag.times _ _ _ _ q38 2)
                                                                                                      let q41 := Tropic.Step.zero q6
                                                                                                      have q43 := fun (q40 : Tropic.Good q6 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q6 true true (Slot.t s))
                                                                                                        (Tropic.Op.ltNot q6 q41 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q6 (Slot.t s) true q40)
                                                                                                      have q46 := fun (q44 : Tropic.Good q6 false false q22) => @Iff.mp (0 < q22) (¬Tropic.Good q6 true true q22) (Tropic.Op.ltNot q6 q41 q22)
                                                                                                        (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q6 q22 true q44)
                                                                                                      have q47 := Tropic.Step.prod_nz q6 (Slot.t s) q22 q23 rfl q43 q46
                                                                                                      have q48 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q33 4 (Slot.t s) 25 rfl rfl) _ _
                                                                                                        (Tropic.spot_intro q6 q33 5 q22 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 6 q23 25 rfl rfl) rfl q47
                                                                                                      have q51 := fun (q49 : Tropic.Good q6 false false q24) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q6 true true (HB.a (Slot.I s)))
                                                                                                        (Tropic.Op.ltNot q6 q41 (HB.a (Slot.I s))) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ q24 rfl _ _)
                                                                                                        (@Tropic.Step.of_zero q6 q24 _ q49))
                                                                                                      have q52 := Tropic.Step.prod_nz q6 q23 q24 q25 (Tropic.Op.divRow q6 q23 (HB.a (Slot.I s))) q47 q51
                                                                                                      have q53 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q6 q33 6 q23 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 7 q24 25 rfl rfl) _ _
                                                                                                        (Tropic.spot_intro q6 q33 8 q25 25 rfl rfl) (Tropic.Op.divRow q6 q23 (HB.a (Slot.I s))) q52
                                                                                                      have q54 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q48) _ (Tropic.Mag.ofUnit _ _ q18 _ q53)
                                                                                                      have q55 := Tropic.spot_intro q6 q33 1 (Slot.nu t) 25 rfl rfl
                                                                                                      have q57 := Tropic.spot_intro q6 q33 19 (Slot.nu s - Slot.nu t) 25 rfl rfl
                                                                                                      have q58 := Tropic.spot_intro q6 q33 20 (Slot.nu s) 25 rfl rfl
                                                                                                      have q59 := Tropic.Lin.radd _ _ _ _ q57 _ _ q55 _ _ q58 (Tropic.Op.subRow q6 (Slot.nu s) (Slot.nu t))
                                                                                                      have q60 := Tropic.Lin.rzPlus _ _ _ q59 _ (@Tropic.Lin.rzNeg q6 q33 _ (@Tropic.Lin.radd q6 q33 q26 _
                                                                                                        (Tropic.spot_intro q6 q33 9 q26 25 rfl rfl) q25 _ (Tropic.spot_intro q6 q33 8 q25 25 rfl rfl) _ _ q58 (@Tropic.Op.subRow q6 _ q25)))
                                                                                                      have q72 := And.left (@And.right _ _ (@Tropic.Op.impApp _ _ (@Ticket.live z s x _) a))
                                                                                                      have q73 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 q24 q14)) (Tropic.Op.leSub q6 q24 q14) q72
                                                                                                      have q74 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (@Tropic.spot_intro q6 q33 21 _ 25 rfl rfl) q73
                                                                                                      have q79 := fun (q77 : Tropic.Good q6 true true q24) => @Iff.mp (0 < HB.a (Slot.I s)) (¬Tropic.Good q6 true true (HB.a (Slot.I s)))
                                                                                                        (Tropic.Op.ltNot q6 q41 (HB.a (Slot.I s))) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q6 _ q24 rfl _ _) q77)
                                                                                                      have q81 := fun (q70 : ¬Tropic.Promo q6 true q24 q14) => have q71 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                        (Tropic.spot_intro q6 q33 3 q14 25 rfl rfl) q70 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                        (Nat.pow 25 3))) q71 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 21))) q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                        (@Tropic.Lin.ofZero q6 q33 _ q24 _ (@Tropic.Lin.radd q6 q33 _ _ (@Tropic.spot_intro q6 q33 21 _ 25 rfl rfl) q14 _
                                                                                                        (Tropic.spot_intro q6 q33 3 q14 25 rfl rfl) q24 _ (Tropic.spot_intro q6 q33 7 q24 25 rfl rfl) (@Tropic.Op.subRow q6 q24 q14))) _ q75 :);
                                                                                                        (Tropic.Lin.finish q6 q33 true q24 true (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.spot_intro q6 q33 7 q24 25 rfl rfl) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 21)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap
                                                                                                           (Tropic.Pack.spot (Nat.pow 25 21))))) q76 0 (@Tropic.checked q6 q33 _ 25 rfl rfl) q79 :)
                                                                                                      have q82 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q81)
                                                                                                      have q83 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q33 7 q24 25 rfl rfl) _ _
                                                                                                        (Tropic.spot_intro q6 q33 3 q14 25 rfl rfl) q82 q51 (Tropic.Mag.twoMark q6 q18)
                                                                                                      have q86 := And.right (@And.right _ _ (@Tropic.Op.impApp _ _ (@Ticket.live z s x _) a))
                                                                                                      have q87 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 (Slot.t s) q14)) (Tropic.Op.leSub q6 (Slot.t s) q14) q86
                                                                                                      have q88 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (@Tropic.spot_intro q6 q33 22 _ 25 rfl rfl) q87
                                                                                                      have q92 := fun (q84 : ¬Tropic.Cmp q6 q37 (Slot.t s) q14) => have q85 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                        (Tropic.spot_intro q6 q33 3 q14 25 rfl rfl) q84 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                        (Nat.pow 25 3))) q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 22))) q88 :); have q90 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                        (@Tropic.Lin.ofZero q6 q33 _ _ _ (@Tropic.Lin.radd q6 q33 _ _ (@Tropic.spot_intro q6 q33 22 _ 25 rfl rfl) q14 _
                                                                                                        (Tropic.spot_intro q6 q33 3 q14 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 4 (Slot.t s) 25 rfl rfl)
                                                                                                        (@Tropic.Op.subRow q6 _ q14))) _ q89 :); (Tropic.Lin.finish q6 q33 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 25 4))
                                                                                                                                                    (Tropic.spot_intro q6 q33 4 (Slot.t s) 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 22)) (Tropic.Pack.spot (Nat.pow 25 3)))
                                                                                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                                                    (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                                    (Nat.pow 25 22))))) q90 0 (@Tropic.checked q6 q33 _ 25 rfl rfl) (@Iff.mp _ _
                                                                                                        (Tropic.Op.ltNot q6 q41 (Slot.t s)) (Slot.t_pos s)) :)
                                                                                                      have q93 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q33 4 (Slot.t s) 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 3 q14 25 rfl rfl)
                                                                                                        (Classical.byContradiction q92) q43 (Tropic.Mag.twoMark q6 q18)
                                                                                                      have q95 := Tropic.Lin.ofZero _ _ true q22 _ (@Tropic.Lin.rzNeg q6 q33 _ (@Tropic.Lin.radd q6 q33 _ _
                                                                                                        (@Tropic.spot_intro q6 q33 23 _ 25 rfl rfl) q22 _ (Tropic.spot_intro q6 q33 5 q22 25 rfl rfl) q9 _
                                                                                                        (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) (@Tropic.Op.subRow q6 q9 q22)))
                                                                                                      have q99 := fun (q97 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q9 q22)) => @Iff.mp (q22 < 1) _ (Tropic.Op.ltNot q6 q22 q9)
                                                                                                        (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q9 q22) (@Tropic.Step.sign_cover q6 _ q97))
                                                                                                      have q100 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (@Tropic.spot_intro q6 q33 23 _ 25 rfl rfl) (Classical.byContradiction q99)
                                                                                                      have q103 := fun (q94 : ¬Tropic.Cmp q6 q37 q22 q9) => have q96 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                        (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) q94 :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                        (Nat.pow 25 0))) q96 (Tropic.Pack.spot (Nat.pow 25 23)) q100 :);
                                                                                                        (Tropic.Lin.finish q6 q33 true q22 true (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.spot_intro q6 q33 5 q22 25 rfl rfl) (Tropic.Pack.plus
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 23)) (Tropic.Pack.spot (Nat.pow 25 5)))
                                                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))
                                                                                                           (Tropic.Pack.spot (Nat.pow 25 23)))) (Tropic.Lin.plus _ _ _ _ _ q95 _ q101) 0 (@Tropic.checked q6 q33 _ 25 rfl rfl) (@Iff.mp _ _
                                                                                                        (Tropic.Op.ltNot q6 q41 q22) (HB.ell_pos (Slot.I s))) :)
                                                                                                      have q104 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q33 5 q22 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl)
                                                                                                        (Classical.byContradiction q103) q46 (Tropic.Mag.twoMark q6 q18)
                                                                                                      have q108 := @Iff.mp _ (¬Tropic.Cmp q6 q14 q15 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                                                                      have q109 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl)
                                                                                                      have q110 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q109) _ (@Tropic.Mag.plus q6 q33 q18 _
                                                                                                        (@Tropic.Mag.marked q6 q33 q18 q15 _ (@Tropic.spot_intro q6 q33 11 _ 25 rfl rfl) (@Tropic.Mag.rightMark q6 q18 _ q15 q20)) _
                                                                                                        (@Tropic.Mag.weak q6 q33 q18 q37 q15 _ (Tropic.spot_intro q6 q33 10 q15 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q33 11 _ 25 rfl rfl)
                                                                                                        (@Tropic.Step.cost_lb q6 q15) (@Tropic.Step.cmp_z q6 q14 q15 q9 q108) (Tropic.Mag.twoMark q6 q18)))
                                                                                                      have q111 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) _ _
                                                                                                        (Tropic.spot_intro q6 q33 10 q15 25 rfl rfl) q108 q12 _ q110 (@Tropic.checked q6 q33 _ 25 rfl rfl)
                                                                                                      have q112 := @Iff.mp _ (¬Tropic.Cmp q6 q15 q16 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                                                                      have q113 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q33 13 _ 25 rfl rfl) (@Tropic.Mag.rightMark q6 q18 _ q16
                                                                                                        (Tropic.Mag.leftMark _ _ _ _ q19))
                                                                                                      have q114 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q16 q9) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                                                                                      have q115 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q33 12 q16 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q33 13 _ 25 rfl rfl)
                                                                                                        (Tropic.Step.cost_lb q6 q16) (Tropic.Step.cmp_z _ _ _ _ q114) (Tropic.Mag.twoMark q6 q18)
                                                                                                      have q116 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q109) _ (Tropic.Mag.plus _ _ _ _ q113 _ q115)
                                                                                                      have q117 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) _ _
                                                                                                        (Tropic.spot_intro q6 q33 12 q16 25 rfl rfl) q112 q12 _ q116 (@Tropic.checked q6 q33 _ 25 rfl rfl)
                                                                                                      have q119 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q33 14 q8 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl)
                                                                                                        (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q6 q18 _ q11 q19)
                                                                                                      have q120 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 14 q8 25 rfl rfl)
                                                                                                        (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q12 _ q119 (@Tropic.checked q6 q33 _ 25 rfl rfl)
                                                                                                      have q121 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                                      have q122 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q17 q9) (@Iff.refl _) (And.left (And.right q121))
                                                                                                      have q123 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q109) _ (@Tropic.Mag.plus q6 q33 q18 _
                                                                                                        (@Tropic.Mag.marked q6 q33 q18 q17 _ (@Tropic.spot_intro q6 q33 16 _ 25 rfl rfl) (@Tropic.Mag.rightMark q6 q18 _ q17
                                                                                                        (Tropic.Mag.rootMark q6 q18))) _ (@Tropic.Mag.weak q6 q33 q18 q37 q17 _ (Tropic.spot_intro q6 q33 15 q17 25 rfl rfl) _ _
                                                                                                        (@Tropic.spot_intro q6 q33 16 _ 25 rfl rfl) (@Tropic.Step.cost_lb q6 q17) (@Tropic.Step.cmp_z q6 q11 q17 q9 q122)
                                                                                                        (Tropic.Mag.twoMark q6 q18)))
                                                                                                      have q124 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) _ _
                                                                                                        (Tropic.spot_intro q6 q33 15 q17 25 rfl rfl) q122 q12 _ q123 (@Tropic.checked q6 q33 _ 25 rfl rfl)
                                                                                                      have q126 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q20)
                                                                                                      have q127 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q33 18 _ 25 rfl rfl) q126
                                                                                                      have q128 := @Iff.mp _ (¬Tropic.Cmp q6 q17 q13 q9) (@Iff.refl _) (@And.right _ _ (And.right q121))
                                                                                                      have q129 := Tropic.Mag.weak _ _ _ q37 _ _ (Tropic.spot_intro q6 q33 17 q13 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q33 18 _ 25 rfl rfl)
                                                                                                        (Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q128) (Tropic.Mag.twoMark q6 q18)
                                                                                                      have q130 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q109) _ (Tropic.Mag.plus _ _ _ _ q127 _ q129)
                                                                                                      have q131 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 17 q13 25 rfl rfl)
                                                                                                        (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q121))) q12 _ q130 (@Tropic.checked q6 q33 _ 25 rfl rfl)
                                                                                                      have q141 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q33 _ q59) _ (@Tropic.Lin.rzPlus q6 q33 _ (@Tropic.Lin.radd q6 q33 q28 _
                                                                                                        (@Tropic.spot_intro q6 q33 24 q28 25 rfl rfl) _ _ q55 q27 _ (@Tropic.spot_intro q6 q33 25 q27 25 rfl rfl)
                                                                                                        (@Tropic.Op.subRow q6 q27 _)) _ (@Tropic.Lin.radd q6 q33 q26 _ (Tropic.spot_intro q6 q33 9 q26 25 rfl rfl) q25 _
                                                                                                        (Tropic.spot_intro q6 q33 8 q25 25 rfl rfl) _ _ q58 (@Tropic.Op.subRow q6 _ q25)))
                                                                                                      have q153 := fun (q151 : ¬Tropic.Good q6 true false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q6 true true (Slot.t t))
                                                                                                        (Tropic.Op.ltNot q6 q41 (Slot.t t)) (Slot.t_pos t) (Tropic.Step.sign_cover _ _ q151)
                                                                                                      have q156 := fun (q154 : ¬Tropic.Good q6 true false (HB.ell (Slot.I t))) => @Iff.mp (0 < HB.ell (Slot.I t)) (¬Tropic.Good q6 true true
                                                                                                        (HB.ell (Slot.I t))) (Tropic.Op.ltNot q6 q41 (HB.ell (Slot.I t))) (HB.ell_pos (Slot.I t)) (Tropic.Step.sign_cover _ _ q154)
                                                                                                      have q157 := Tropic.Step.prod_sign q6 (Slot.t t) (HB.ell (Slot.I t)) (Slot.t t * Slot.ell t) rfl false false
                                                                                                        (Classical.byContradiction q153) (Classical.byContradiction q156)
                                                                                                      let q158 := Tropic.Op.inv q6 q29
                                                                                                      have q160 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q6 q33 _ (@Tropic.Lin.radd q6 q33 _ _
                                                                                                        (@Tropic.spot_intro q6 q33 26 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q6 q33 27 _ 25 rfl rfl) q29 _
                                                                                                        (Tropic.spot_intro q6 q33 28 q29 25 rfl rfl) (@Tropic.Op.subRow q6 q29 _))) 2
                                                                                                      have q161 := Tropic.spot_intro q6 q33 27 (HB.a (Slot.I t)) 25 rfl rfl
                                                                                                      have q162 := Tropic.Op.scaleMul q6 2 (HB.a (Slot.I t)) q31 1 2 rfl (Tropic.Op.castRow q6 2)
                                                                                                      have q163 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q6 q33 29 q31 25 rfl rfl) _ _ q161 _ _ q162
                                                                                                      have q164 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q33 30 q32 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 29 q31 25 rfl rfl) _ _
                                                                                                        (Tropic.spot_intro q6 q33 28 q29 25 rfl rfl) (Tropic.Op.subRow q6 q29 q31)
                                                                                                      have q165 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q163) _ q164
                                                                                                      have q166 := Tropic.Lin.ofZero _ _ true q29 _ (Tropic.Lin.rzPlus _ _ _ q160 _ q165)
                                                                                                      have q169 := fun (q167 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q29 (HB.a (Slot.I t)))) => Iff.mp (Tropic.Op.ltNot q6 (HB.a
                                                                                                        (Slot.I t)) q29) (HB.lt (Slot.I t)) (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q29 _) (@Tropic.Step.sign_cover q6 _ q167))
                                                                                                      have q170 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (@Tropic.spot_intro q6 q33 26 _ 25 rfl rfl) (Classical.byContradiction q169)
                                                                                                      have q171 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 26)) q170 2
                                                                                                      have q172 := @Iff.mp _ (Tropic.Good q6 true true q32) (Tropic.Op.leSub q6 q29 q31) (b_le t)
                                                                                                      have q173 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q6 q33 30 q32 25 rfl rfl) q172
                                                                                                      have q174 := Tropic.Lin.plus q6 q33 true q29 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 26)) 2) q171 (Tropic.Pack.swap
                                                                                                        (Tropic.Pack.spot (Nat.pow 25 30))) q173
                                                                                                      have q176 := fun (q159 : ¬Tropic.Good q6 true false q29) => Tropic.Lin.finish q6 q33 true q29 false (Tropic.Pack.spot (Nat.pow 25 28))
                                                                                                        (Tropic.spot_intro q6 q33 28 q29 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 26)) (Tropic.Pack.spot (Nat.pow 25 27))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                        (Nat.pow 25 28))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 29)) 1)
                                                                                                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 27)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                        (Nat.pow 25 30)) (Tropic.Pack.spot (Nat.pow 25 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 28)))))) (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 26)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 30)))))
                                                                                                        (Tropic.Lin.plus _ _ _ _ _ q166 _ q174) 0 (@Tropic.checked q6 q33 _ 25 rfl rfl) q159
                                                                                                      have q177 := Iff.mpr (Tropic.Step.inv_good q6 q29 q158 rfl true false) (Classical.byContradiction q176)
                                                                                                      have q178 := Tropic.Step.prod_sign q6 (Slot.t t * Slot.ell t) q158 q27 (Tropic.Op.divRow q6
                                                                                                        (Slot.t t * Slot.ell t) q29) false false q157 q177
                                                                                                      have q179 := fun (q150 : Tropic.Promo q6 false q26 q27) => Tropic.Step.promo_sign _ _ _ _ q150 q178
                                                                                                      have q180 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q33 25 q27 25 rfl rfl) q179
                                                                                                      have q181 := @Iff.mp _ (Tropic.Good q6 true true q28) (Tropic.Op.leSub q6 q27 (Slot.nu t)) (And.left (Slot.nu_bounds t))
                                                                                                      have q182 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q6 q33 24 q28 25 rfl rfl) q181
                                                                                                      have q196 := Tropic.checked q6 q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap
                                                                                                        (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                        (Tropic.Pack.spot (Nat.pow 25 2))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap
                                                                                                        (Tropic.Pack.spot (Nat.pow 25 3)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4))
                                                                                                        (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))))
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                        (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))))))) 25 rfl rfl
                                                                                                      have q201 := fun (q1 : ¬Scale.Mod q4 (Slot.nu t)) => have q66 := (fun (q61 : Tropic.Cmp q6 q37 (Slot.nu t) (Slot.nu s - Slot.nu t)) =>
                                                                                                        have q62 := (Tropic.Step.cmp_link _ _ _ _ q61 (Tropic.Step.cmp_z q6 q13 (Slot.nu t) q9 q1) :);
                                                                                                        have q63 := (Tropic.Mag.strong _ _ q13 _ _ _ q57 _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) nu) q62 :);
                                                                                                        have q64 := (Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ q57 q61 (Tropic.Step.cmp_z q6 q13 (Slot.nu t) q9 q1) (Tropic.Mag.twoMark q6 q13) :);
                                                                                                        have q65 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) _ _ q55 q1 q12 _
                                                                                                        (Tropic.Mag.plus _ _ _ _ q63 _ q64) (@Tropic.checked q6 q33 _ 25 rfl rfl) :); (Tropic.Mag.finish _ _ q65 :) :);
                                                                                                        have q67 := (Tropic.Lin.plus q6 q33 false (Slot.nu t) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                        (Nat.pow 25 19)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20)))) (Tropic.Pack.swap
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap
                                                                                                        (Tropic.Pack.spot (Nat.pow 25 20)))))) (Tropic.Lin.ofZero _ _ false (Slot.nu t) _ q60) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                        (Nat.pow 25 19))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q57 q66) :); have q133 := (fun (q68 : Tropic.Cmp q6 q37 (Slot.nu t) q25) =>
                                                                                                        have q69 := (Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ (Tropic.spot_intro q6 q33 8 q25 25 rfl rfl) q68 (Tropic.Step.cmp_z q6 q13
                                                                                                        (Slot.nu t) q9 q1) (Tropic.Mag.twoMark q6 q18) :); have q105 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q69 _ q83) _
                                                                                                        (Tropic.Mag.plus _ _ _ _ q93 _ q104) :); have q106 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q39 _ q54) _ q105 :);
                                                                                                        have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) _ _ q55 q1 q12 _ q106
                                                                                                        (@Tropic.checked q6 q33 _ 25 rfl rfl) :); have q118 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q107 q111) q117 :);
                                                                                                        have q125 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q118 q120) q124 :); (Tropic.Mag.finish _ _
                                                                                                        (Tropic.Mag.joinOut _ _ _ _ q125 q131) :) :); have q134 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                                        (Tropic.spot_intro q6 q33 8 q25 25 rfl rfl) q133 :); have q138 := (fun (q56 : ¬Tropic.Cmp q6 q37 (Slot.nu t) q26) =>
                                                                                                        have q135 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q33 9 q26 25 rfl rfl) q56 :);
                                                                                                        have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q134 (Tropic.Pack.spot (Nat.pow 25 9)) q135 :);
                                                                                                        (Tropic.Lin.finish q6 q33 false (Slot.nu t) false (Tropic.Pack.spot (Nat.pow 25 1)) q55 (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.spot (Nat.pow 25 1)))
                                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                        (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20)))))) (Tropic.Pack.swap
                                                                                                        (Tropic.Pack.spot (Nat.pow 25 19)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9))))
                                                                                                        (Tropic.Lin.plus _ _ _ _ _ q67 _ q136) 0 (@Tropic.checked q6 q33 _ 25 rfl rfl) (Tropic.Step.cmp_z q6 q13 (Slot.nu t) q9 q1) :) :);
                                                                                                        have q139 := (Tropic.Mag.weak _ _ _ _ _ _ q55 _ _ (Tropic.spot_intro q6 q33 9 q26 25 rfl rfl) (Classical.byContradiction q138)
                                                                                                        (Tropic.Step.cmp_z q6 q13 (Slot.nu t) q9 q1) (Tropic.Mag.twoMark q6 q18) :); have q143 := (Tropic.Step.cmp_link _ _ _ _
                                                                                                        (Classical.byContradiction q138) (Tropic.Step.cmp_z q6 q13 (Slot.nu t) q9 q1) :); have q148 := (fun (q142 : Tropic.Promo q6 false q26
                                                                                                        (Slot.nu s - Slot.nu t)) => have q144 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q142) q143 :);
                                                                                                        have q145 := (Tropic.Mag.strong _ _ q13 _ _ _ q57 _ _ (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) nu) q144 :);
                                                                                                        have q146 := (Tropic.Mag.plus _ _ _ _ q145 _ (@Tropic.Mag.plus q6 q33 q13 _ (@Tropic.Mag.weak q6 q33 q13 q37 _ _ q55 q26 _
                                                                                                        (Tropic.spot_intro q6 q33 9 q26 25 rfl rfl) (Classical.byContradiction q138) (Tropic.Step.cmp_z q6 q13 (Slot.nu t) q9 q1)
                                                                                                        (Tropic.Mag.twoMark q6 q13)) _ (@Tropic.Mag.weak q6 q33 q13 q37 q26 _ (Tropic.spot_intro q6 q33 9 q26 25 rfl rfl) _ _ q57
                                                                                                        (Tropic.Step.promo_cmp _ _ _ _ q142) q143 (Tropic.Mag.twoMark q6 q13))) :); have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                        (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) _ _ q55 q1 q12 _ q146 (@Tropic.checked q6 q33 _ 25 rfl rfl) :);
                                                                                                        (Tropic.Mag.finish _ _ q147 :) :); have q149 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q141) (Tropic.Pack.spot
                                                                                                        (Nat.pow 25 19)) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q57 q148) :); have q189 := (fun (q186 : Tropic.Good q6 true false q26) =>
                                                                                                        have q187 := (Tropic.Step.sign_zero _ _ q186 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q25) (@And.right _ _ (@Slot.nu_bounds s))) :);
                                                                                                        (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q138) (Tropic.Step.cmp_z q6 q13 (Slot.nu t) q9 q1) q187 :) :);
                                                                                                        have q191 := (fun (q140 : ¬Tropic.Cmp q6 q37 q26 q25) => have q183 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                        (Tropic.spot_intro q6 q33 8 q25 25 rfl rfl) q140 :); have q184 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                        (Nat.pow 25 24))) q182 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) q183 :); have q185 := (Tropic.Lin.plus _ _ _ _
                                                                                                        (Tropic.Pack.spot (Nat.pow 25 25)) q180 _ q184 :); (Tropic.Lin.finish q6 q33 true q26 false (Tropic.Pack.spot (Nat.pow 25 9))
                                                                                                        (Tropic.spot_intro q6 q33 9 q26 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 19)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                        (Nat.pow 25 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 24)) (Tropic.Pack.spot
                                                                                                        (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                        (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 20)))))) (Tropic.Pack.spot
                                                                                                        (Nat.pow 25 19))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 25)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                        (Nat.pow 25 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))) (Tropic.Lin.plus _ _ _ _ _ q149 _ q185) 0
                                                                                                        (@Tropic.checked q6 q33 _ 25 rfl rfl) q189 :) :); have q192 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                        (Tropic.spot_intro q6 q33 9 q26 25 rfl rfl) _ _ (Tropic.spot_intro q6 q33 8 q25 25 rfl rfl) (Classical.byContradiction q191) q143
                                                                                                        (Tropic.Mag.twoMark q6 q18) :); have q193 := (Tropic.Mag.plus _ _ _ _ q93 _ (Tropic.Mag.plus _ _ _ _ q104 _ q192) :);
                                                                                                        have q194 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q139 _ q83) _ q193 :); have q195 := (Tropic.Mag.plus _ _ _ _
                                                                                                        (Tropic.Mag.plus _ _ _ _ q39 _ q54) _ q194 :); have q197 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                        (Tropic.spot_intro q6 q33 0 q9 25 rfl rfl) _ _ q55 q1 q12 _ q195 q196 :); have q198 := (Tropic.Mag.joinOut _ _ _ _
                                                                                                        (Tropic.Mag.joinOut _ _ _ _ q197 q111) q117 :); have q199 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q198 q120) q124 :);
                                                                                                        (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q199 q131) :)
                                                                                                      exact Classical.byContradiction q201)),
      show z.G.res s.nu = z.G.res t.nu by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := z.toParams
                                           let q3 := q2.toSettings
                                           let q4 := q3.G
                                           let q5 := Scale.res q4 (Slot.nu s)
                                           let q6 := Scale.res q4 (Slot.nu t)
                                           have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                           let q9 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                           let q10 := Scale.v q4
                                           let q11 := Tropic.Step.one q9
                                           let q12 := Scale.v q3.u
                                           let q13 := q3.bar
                                           have q14 := @Iff.mp _ (¬Tropic.Cmp q9 q12 q13 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                           let q15 := Scale.v q3.r
                                           have q16 := Tropic.Step.cmp_link q9 q15 q13 q11 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q14)
                                           let q17 := slotCap q2
                                           let q18 := floorWide q2
                                           let q19 := Scale.v (Params.d q2)
                                           let q20 := Scale.v q3.h
                                           let q21 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 (Tropic.Mag.join q9 q10 q17) q18) q19) q15) q20
                                           have q22 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q9 q21)
                                           have q23 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q22)
                                           have q24 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q23)
                                           let q25 := Scale.R.val q5
                                           let q26 := Slot.nu s - q25
                                           let q27 := Slot.nu s - Slot.nu t
                                           let q28 := HB.ell (Slot.I t)
                                           let q29 := Slot.t t * Slot.ell t
                                           let q30 := (Slot.a t)⁻¹
                                           let q31 := Slot.mu t / Slot.a t
                                           let q32 := Scale.v (Scale.of 2 Scale.instBot._proof_1)
                                           have q33 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q34 := HB.ell (Slot.I s)
                                           let q35 := Tropic.Op.sub q9 (Scale.v ⊥) q32
                                           let q36 := Tropic.Op.sub q9 (Slot.nu t) q31
                                           let q37 := Slot.mu s / Slot.b s
                                           let q38 := Tropic.Op.sub q9 q37 (Slot.nu s)
                                           let q39 := HB.b (Slot.I s)
                                           let q40 := HB.a (Slot.I s)
                                           let q41 := Tropic.Op.sub q9 q39 q40
                                           let q42 := Scale.R.val q6
                                           let q43 := Slot.nu t - q42
                                           let q44 := Tropic.Op.sub q9 q25 q42
                                           let q45 : (Tropic.Basis q9) := { base := 27, env := Tropic.fork q9 19 (Tropic.fork q9 9 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q26) fun h => q11) (Tropic.fork q9 2
                                                                              (fun h => Slot.nu t) (Tropic.fork q9 3 (fun h => q27) fun h => Slot.nu s))) (Tropic.fork q9 6 (Tropic.fork q9 5 (fun h => Tropic.Step.cost q9 q17) fun h => q17)
                                                                              (Tropic.fork q9 7 (fun h => Slot.t t) (Tropic.fork q9 8 (fun h => q28) fun h => q29)))) (Tropic.fork q9 14 (Tropic.fork q9 11 (Tropic.fork q9 10 (fun h => q30)
                                                                              fun h => q31) (Tropic.fork q9 12 (fun h => q32) (Tropic.fork q9 13 (fun h => q18) fun h => Tropic.Step.cost q9 q18))) (Tropic.fork q9 16 (Tropic.fork q9 15
                                                                              (fun h => q19) fun h => Tropic.Step.cost q9 q19) (Tropic.fork q9 17 (fun h => q13) (Tropic.fork q9 18 (fun h => q20) fun h => Tropic.Step.cost q9 q20)))))
                                                                              (Tropic.fork q9 29 (Tropic.fork q9 24 (Tropic.fork q9 21 (Tropic.fork q9 20 (fun h => q10) fun h => Tropic.Step.cost q9 q10) (Tropic.fork q9 22 (fun h => 2)
                                             (Tropic.fork q9 23 (fun h => Tropic.Op.sub q9 q11 q34) fun h => q34))) (Tropic.fork q9 26 (Tropic.fork q9 25 (fun h => Tropic.Op.sub q9 (Scale.v ⊥) 2) fun h => Scale.v ⊥) (Tropic.fork q9 27
                                             (fun h => q35) (Tropic.fork q9 28 (fun h => Tropic.Op.sub q9 (Slot.t t) q17) fun h => Tropic.Op.sub q9 q30 q17)))) (Tropic.fork q9 34 (Tropic.fork q9 31 (Tropic.fork q9 30 (fun h =>
                                             Tropic.Op.sub q9 q11 q28) fun h => q36) (Tropic.fork q9 32 (fun h => q38) (Tropic.fork q9 33 (fun h => q37) fun h => q41))) (Tropic.fork q9 37 (Tropic.fork q9 35 (fun h => q40) (Tropic.fork q9 36
                                             (fun h => q39) fun h => q25)) (Tropic.fork q9 38 (fun h => q43) (Tropic.fork q9 39 (fun h => q44) fun h => q42))))) }
                                           have q46 := Tropic.spot_intro q9 q45 5 (Tropic.Step.cost q9 q17) 27 rfl rfl
                                           have q47 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q46 q24) 2
                                           have q48 := @Iff.mp _ (¬Tropic.Cmp q9 q12 q17 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                           let q49 := Tropic.Step.two q9
                                           have q50 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q9 q45 6 q17 27 rfl rfl) _ _ q46 (Tropic.Step.cost_lb q9 q17) (Tropic.Step.cmp_z _ _ _ _ q48) (Tropic.Mag.twoMark q9 q21)
                                           have q51 := Tropic.Mag.plus _ _ _ _ q47 _ (Tropic.Mag.times _ _ _ _ q50 2)
                                           let q53 := Tropic.Step.zero q9
                                           have q55 := fun (q52 : Tropic.Good q9 false false (Slot.t t)) => @Iff.mp (0 < Slot.t t) (¬Tropic.Good q9 true true (Slot.t t)) (Tropic.Op.ltNot q9 q53 (Slot.t t)) (Slot.t_pos t)
                                             (Tropic.Step.of_zero q9 (Slot.t t) true q52)
                                           have q58 := fun (q56 : Tropic.Good q9 false false q28) => @Iff.mp (0 < q28) (¬Tropic.Good q9 true true q28) (Tropic.Op.ltNot q9 q53 q28) (HB.ell_pos (Slot.I t))
                                             (Tropic.Step.of_zero q9 q28 true q56)
                                           have q59 := Tropic.Step.prod_nz q9 (Slot.t t) q28 q29 rfl q55 q58
                                           have q60 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q45 7 (Slot.t t) 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 8 q28 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 9 q29 27 rfl rfl) rfl q59
                                           have q63 := fun (q61 : Tropic.Good q9 false false q30) => @Iff.mp (0 < HB.a (Slot.I t)) (¬Tropic.Good q9 true true (HB.a (Slot.I t))) (Tropic.Op.ltNot q9 q53 (HB.a (Slot.I t))) (HB.a_pos
                                             (Slot.I t)) (@Iff.mp _ _ (@Tropic.Step.inv_good q9 _ q30 rfl _ _) (@Tropic.Step.of_zero q9 q30 _ q61))
                                           have q64 := Tropic.Step.prod_nz q9 q29 q30 q31 (Tropic.Op.divRow q9 q29 (HB.a (Slot.I t))) q59 q63
                                           have q65 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q45 9 q29 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 10 q30 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 11 q31 27 rfl rfl)
                                             (Tropic.Op.divRow q9 q29 (HB.a (Slot.I t))) q64
                                           have q67 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q45 22 2 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) _ _ (Tropic.Op.castRow q9 2)
                                           have q68 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q45 _ (@Tropic.Lin.radd q9 q45 _ _ (@Tropic.spot_intro q9 q45 23 _ 27 rfl rfl) q34 _ (Tropic.spot_intro q9 q45 24 q34 27 rfl rfl) q11 _
                                             (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) (@Tropic.Op.subRow q9 q11 q34))) 2
                                           have q69 := Tropic.spot_intro q9 q45 26 (Scale.v ⊥) 27 rfl rfl
                                           have q70 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q45 27 q35 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 12 q32 27 rfl rfl) _ _ q69 (Tropic.Op.subRow q9 (Scale.v ⊥) q32)
                                           have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q45 _ (@Tropic.Lin.radd q9 q45 _ _ (@Tropic.spot_intro q9 q45 25 _ 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 22 2 27 rfl rfl) _ _
                                             (@Tropic.spot_intro q9 q45 26 _ 27 rfl rfl) (@Tropic.Op.subRow q9 _ _))) _ q70
                                           have q72 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q67 _ q68) _ q71
                                           have q75 := fun (q73 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q11 q34)) => @Iff.mp (q34 < 1) _ (Tropic.Op.ltNot q9 q34 q11) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q11 q34)
                                             (@Tropic.Step.sign_cover q9 _ q73))
                                           have q76 := Tropic.Lin.ofGood _ _ _ q34 _ _ _ (@Tropic.spot_intro q9 q45 23 _ 27 rfl rfl) (Classical.byContradiction q75)
                                           have q77 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 23)) q76 2
                                           have q78 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q34 _ q72) _ q77
                                           have q79 := Tropic.spot_intro q9 q45 25 (Tropic.Op.sub q9 (Scale.v ⊥) 2) 27 rfl rfl
                                           have q80 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 _ _) Scale.v_bot)
                                           have q82 := @Iff.mp _ (Tropic.Good q9 false false q35) (Tropic.Op.eqSub q9 (Scale.v ⊥) q32) rfl
                                           have q83 := Tropic.Lin.ofGood q9 q45 true q34 true q35 (Tropic.Pack.spot (Nat.pow 27 27)) (Tropic.spot_intro q9 q45 27 q35 27 rfl rfl) (Tropic.Step.of_zero _ _ true q82)
                                           have q87 := fun (q66 : ¬Tropic.Promo q9 true q34 q32) => have q81 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q45 12 q32 27 rfl rfl) q66 :); have q84 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q81 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 25))
                                             (Tropic.Lin.ofGood _ _ _ q34 _ _ _ q79 q80) _ q84 :); (Tropic.Lin.finish q9 q45 true q34 true (Tropic.Pack.spot (Nat.pow 27 24)) (Tropic.spot_intro q9 q45 24 q34 27 rfl rfl) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 22)) 1)
                                                                                                      (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 2))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 24))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                      (Nat.pow 27 1))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 25))
                                                                                                      (Tropic.Pack.spot (Nat.pow 27 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.spot (Nat.pow 27 27)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26))))))
                                                                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 23)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 25)) (Tropic.Pack.plus
                                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))))))
                                                                                                      (Tropic.Lin.plus _ _ _ _ _ q78 _ q85) 1 (@Tropic.checked q9 q45 _ 27 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 q53 q34)
                                             (@HB.ell_pos _)) :)
                                           have q88 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q87)
                                           have q91 := fun (q89 : Tropic.Good q9 false false q34) => @Iff.mp (0 < q34) (¬Tropic.Good q9 true true q34) (Tropic.Op.ltNot q9 q53 q34) (HB.ell_pos (Slot.I s))
                                             (Tropic.Step.of_zero q9 q34 true q89)
                                           have q92 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q9 q45 12 q32 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                             (Tropic.Step.cmp_link _ q49 _ _ q88 q91) (Tropic.Mag.twoMark q9 q21)
                                           have q93 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q65) _ q92
                                           have q94 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q60) _ q93
                                           have q97 := And.right (@And.right _ _ (@Tropic.Op.impApp _ _ (@Ticket.live z t x _) b))
                                           have q98 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Slot.t t) q17)) (Tropic.Op.leSub q9 (Slot.t t) q17) q97
                                           have q99 := Tropic.Lin.ofGood _ _ _ (Slot.t t) _ _ _ (@Tropic.spot_intro q9 q45 28 _ 27 rfl rfl) q98
                                           have q103 := fun (q95 : ¬Tropic.Promo q9 true (Slot.t t) q17) => have q96 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q45 6 q17 27 rfl rfl) q95 :);
                                             have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q96 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 28))) q99 :);
                                             have q101 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q45 _ _ _ (@Tropic.Lin.radd q9 q45 _ _ (@Tropic.spot_intro q9 q45 28 _ 27 rfl rfl) q17 _
                                             (Tropic.spot_intro q9 q45 6 q17 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 7 (Slot.t t) 27 rfl rfl) (@Tropic.Op.subRow q9 _ q17))) _ q100 :);
                                             (Tropic.Lin.finish q9 q45 true (Slot.t t) true (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.spot_intro q9 q45 7 (Slot.t t) 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 27 28)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 28))))) q101 0 (@Tropic.checked q9 q45 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q53 (Slot.t t)) (Slot.t_pos t)) :)
                                           have q104 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q103)
                                           have q105 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q9 q45 7 (Slot.t t) 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 6 q17 27 rfl rfl) q104 q55 (Tropic.Mag.twoMark q9 q21)
                                           have q108 := And.left (@And.right _ _ (@Tropic.Op.impApp _ _ (@Ticket.live z t x _) b))
                                           have q109 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 q30 q17)) (Tropic.Op.leSub q9 q30 q17) q108
                                           have q110 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (@Tropic.spot_intro q9 q45 29 _ 27 rfl rfl) q109
                                           have q115 := fun (q113 : Tropic.Good q9 true true q30) => @Iff.mp (0 < HB.a (Slot.I t)) (¬Tropic.Good q9 true true (HB.a (Slot.I t))) (Tropic.Op.ltNot q9 q53 (HB.a (Slot.I t))) (HB.a_pos
                                             (Slot.I t)) (@Iff.mp _ _ (@Tropic.Step.inv_good q9 _ q30 rfl _ _) q113)
                                           have q117 := fun (q106 : ¬Tropic.Cmp q9 q49 q30 q17) => have q107 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q45 6 q17 27 rfl rfl) q106 :);
                                             have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))) q107 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29))) q110 :);
                                             have q112 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q45 _ q30 _ (@Tropic.Lin.radd q9 q45 _ _ (@Tropic.spot_intro q9 q45 29 _ 27 rfl rfl) q17 _
                                             (Tropic.spot_intro q9 q45 6 q17 27 rfl rfl) q30 _ (Tropic.spot_intro q9 q45 10 q30 27 rfl rfl) (@Tropic.Op.subRow q9 q30 q17))) _ q111 :);
                                             (Tropic.Lin.finish q9 q45 true q30 true (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro q9 q45 10 q30 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 27 29)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29))))) q112 0 (@Tropic.checked q9 q45 _ 27 rfl rfl) q115 :)
                                           have q118 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q45 10 q30 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 6 q17 27 rfl rfl) (Classical.byContradiction q117) q63
                                             (Tropic.Mag.twoMark q9 q21)
                                           have q120 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q45 _ (@Tropic.Lin.radd q9 q45 _ _ (@Tropic.spot_intro q9 q45 30 _ 27 rfl rfl) q28 _ (Tropic.spot_intro q9 q45 8 q28 27 rfl rfl) q11 _
                                             (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) (@Tropic.Op.subRow q9 q11 q28))) 2
                                           have q121 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q67 _ q120) _ q71
                                           have q124 := fun (q122 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q11 q28)) => @Iff.mp (q28 < 1) _ (Tropic.Op.ltNot q9 q28 q11) (Slot.ell_lt t) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q11 q28)
                                             (@Tropic.Step.sign_cover q9 _ q122))
                                           have q125 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (@Tropic.spot_intro q9 q45 30 _ 27 rfl rfl) (Classical.byContradiction q124)
                                           have q126 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 30)) q125 2
                                           have q127 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q28 _ q121) _ q126
                                           have q129 := Tropic.Lin.ofGood _ _ _ q28 _ _ _ (Tropic.spot_intro q9 q45 27 q35 27 rfl rfl) (Tropic.Step.of_zero _ _ true q82)
                                           have q133 := fun (q119 : ¬Tropic.Cmp q9 q49 q28 q32) => have q128 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q45 12 q32 27 rfl rfl) q119 :);
                                             have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q128 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))) q129 :);
                                             have q131 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 25)) (Tropic.Lin.ofGood _ _ _ q28 _ _ _ q79 q80) _ q130 :);
                                             (Tropic.Lin.finish q9 q45 true q28 true (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.spot_intro q9 q45 8 q28 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 1)) 2))) (Tropic.Pack.times (Tropic.Pack.swap
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 30)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1))))) 2)) (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 25)) (Tropic.Pack.spot (Nat.pow 27 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26)))))
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 27)) (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26)))))) (Tropic.Pack.times
                                                (Tropic.Pack.spot (Nat.pow 27 30)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 25)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 27 27)))))) (Tropic.Lin.plus _ _ _ _ _ q127 _ q131) 1 (@Tropic.checked q9 q45 _ 27 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q53 q28) (HB.ell_pos (Slot.I t))) :)
                                           have q134 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q45 8 q28 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 12 q32 27 rfl rfl) (Classical.byContradiction q133) q58
                                             (Tropic.Mag.twoMark q9 q21)
                                           have q135 := Tropic.spot_intro q9 q45 4 (Slot.nu s) 27 rfl rfl
                                           have q137 := Tropic.Lin.ofZero _ _ false (Slot.nu s) _ (@Tropic.Lin.rzPlus q9 q45 _ (@Tropic.Lin.radd q9 q45 q27 _ (@Tropic.spot_intro q9 q45 3 q27 27 rfl rfl) _ _
                                             (@Tropic.spot_intro q9 q45 2 _ 27 rfl rfl) _ _ q135 (@Tropic.Op.subRow q9 _ _)) _ (@Tropic.Lin.radd q9 q45 q36 _ (Tropic.spot_intro q9 q45 31 q36 27 rfl rfl) q31 _
                                             (Tropic.spot_intro q9 q45 11 q31 27 rfl rfl) _ _ (@Tropic.spot_intro q9 q45 2 _ 27 rfl rfl) (@Tropic.Op.subRow q9 _ q31)))
                                           have q148 := @Iff.mp _ (¬Tropic.Cmp q9 q17 q18 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                           have q149 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl)
                                           have q150 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q149) _ (@Tropic.Mag.plus q9 q45 q21 _ (@Tropic.Mag.marked q9 q45 q21 q18 _ (@Tropic.spot_intro q9 q45 14 _ 27 rfl rfl)
                                             (@Tropic.Mag.rightMark q9 q21 _ q18 q23)) _ (@Tropic.Mag.weak q9 q45 q21 q49 q18 _ (Tropic.spot_intro q9 q45 13 q18 27 rfl rfl) _ _ (@Tropic.spot_intro q9 q45 14 _ 27 rfl rfl)
                                             (@Tropic.Step.cost_lb q9 q18) (@Tropic.Step.cmp_z q9 q17 q18 q11 q148) (Tropic.Mag.twoMark q9 q21)))
                                           have q151 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 13 q18 27 rfl rfl) q148 q16 _ q150 (@Tropic.checked q9 q45 _ 27 rfl rfl)
                                           have q152 := @Iff.mp _ (¬Tropic.Cmp q9 q18 q19 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                           have q153 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q45 16 _ 27 rfl rfl) (@Tropic.Mag.rightMark q9 q21 _ q19 (Tropic.Mag.leftMark _ _ _ _ q22))
                                           have q154 := @Iff.mp _ (¬Tropic.Cmp q9 q12 q19 q11) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                           have q155 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q9 q45 15 q19 27 rfl rfl) _ _ (@Tropic.spot_intro q9 q45 16 _ 27 rfl rfl) (Tropic.Step.cost_lb q9 q19) (Tropic.Step.cmp_z _ _ _ _ q154)
                                             (Tropic.Mag.twoMark q9 q21)
                                           have q156 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q149) _ (Tropic.Mag.plus _ _ _ _ q153 _ q155)
                                           have q157 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 15 q19 27 rfl rfl) q152 q16 _ q156 (@Tropic.checked q9 q45 _ 27 rfl rfl)
                                           have q159 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q45 17 q13 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                             (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.rightMark q9 q21 _ q15 q22)
                                           have q160 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 17 q13 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                             (@gaps_d q2))) q16 _ q159 (@Tropic.checked q9 q45 _ 27 rfl rfl)
                                           have q161 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                           have q162 := @Iff.mp _ (¬Tropic.Cmp q9 q15 q20 q11) (@Iff.refl _) (And.left (And.right q161))
                                           have q163 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q149) _ (@Tropic.Mag.plus q9 q45 q21 _ (@Tropic.Mag.marked q9 q45 q21 q20 _ (@Tropic.spot_intro q9 q45 19 _ 27 rfl rfl)
                                             (@Tropic.Mag.rightMark q9 q21 _ q20 (Tropic.Mag.rootMark q9 q21))) _ (@Tropic.Mag.weak q9 q45 q21 q49 q20 _ (Tropic.spot_intro q9 q45 18 q20 27 rfl rfl) _ _
                                             (@Tropic.spot_intro q9 q45 19 _ 27 rfl rfl) (@Tropic.Step.cost_lb q9 q20) (@Tropic.Step.cmp_z q9 q15 q20 q11 q162) (Tropic.Mag.twoMark q9 q21)))
                                           have q164 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 18 q20 27 rfl rfl) q162 q16 _ q163 (@Tropic.checked q9 q45 _ 27 rfl rfl)
                                           have q166 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q23)
                                           have q167 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q45 21 _ 27 rfl rfl) q166
                                           have q168 := @Iff.mp _ (¬Tropic.Cmp q9 q20 q10 q11) (@Iff.refl _) (@And.right _ _ (And.right q161))
                                           have q169 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q9 q45 20 q10 27 rfl rfl) _ _ (@Tropic.spot_intro q9 q45 21 _ 27 rfl rfl) (Tropic.Step.cost_lb q9 q10) (Tropic.Step.cmp_z _ _ _ _ q168)
                                             (Tropic.Mag.twoMark q9 q21)
                                           have q170 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q149) _ (Tropic.Mag.plus _ _ _ _ q167 _ q169)
                                           have q171 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 20 q10 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                             (And.right q161))) q16 _ q170 (@Tropic.checked q9 q45 _ 27 rfl rfl)
                                           have q181 := Tropic.spot_intro q9 q45 2 (Slot.nu t) 27 rfl rfl
                                           have q182 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q45 3 q27 27 rfl rfl) _ _ q181 _ _ q135 (Tropic.Op.subRow q9 (Slot.nu s) (Slot.nu t))
                                           have q183 := Tropic.Lin.rzPlus _ _ _ q182 _ (@Tropic.Lin.rzPlus q9 q45 _ (@Tropic.Lin.radd q9 q45 q38 _ (@Tropic.spot_intro q9 q45 32 q38 27 rfl rfl) _ _ q135 q37 _
                                             (@Tropic.spot_intro q9 q45 33 q37 27 rfl rfl) (@Tropic.Op.subRow q9 q37 _)) _ (@Tropic.Lin.radd q9 q45 q36 _ (Tropic.spot_intro q9 q45 31 q36 27 rfl rfl) q31 _
                                             (Tropic.spot_intro q9 q45 11 q31 27 rfl rfl) _ _ q181 (@Tropic.Op.subRow q9 _ q31)))
                                           have q196 := fun (q194 : ¬Tropic.Good q9 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q9 true true (Slot.t s)) (Tropic.Op.ltNot q9 q53 (Slot.t s)) (Slot.t_pos s)
                                             (Tropic.Step.sign_cover _ _ q194)
                                           have q199 := fun (q197 : ¬Tropic.Good q9 true false q34) => @Iff.mp (0 < q34) (¬Tropic.Good q9 true true q34) (Tropic.Op.ltNot q9 q53 q34) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q197)
                                           have q200 := Tropic.Step.prod_sign q9 (Slot.t s) q34 (Slot.t s * Slot.ell s) rfl false false (Classical.byContradiction q196) (Classical.byContradiction q199)
                                           let q201 := Tropic.Op.inv q9 q39
                                           have q203 := Tropic.Lin.ofZero _ _ true q39 _ (@Tropic.Lin.rzNeg q9 q45 _ (@Tropic.Lin.radd q9 q45 q41 _ (@Tropic.spot_intro q9 q45 34 q41 27 rfl rfl) q40 _
                                             (@Tropic.spot_intro q9 q45 35 q40 27 rfl rfl) q39 _ (Tropic.spot_intro q9 q45 36 q39 27 rfl rfl) (@Tropic.Op.subRow q9 q39 q40)))
                                           have q204 := Tropic.Step.inv_good q9 q40 ((Slot.a s)⁻¹) rfl true false
                                           have q207 := fun (q205 : ¬Tropic.Good q9 true false (Slot.a s)⁻¹) => @Iff.mp (0 < q40) (¬Tropic.Good q9 true true q40) (Tropic.Op.ltNot q9 q53 q40) (HB.a_pos (Slot.I s)) (@Iff.mp _ _
                                             (@Tropic.Step.inv_good q9 q40 _ rfl _ _) (@Tropic.Step.sign_cover q9 _ q205))
                                           have q208 := Tropic.Lin.ofGood _ _ _ q39 _ _ _ (Tropic.spot_intro q9 q45 35 q40 27 rfl rfl) (Iff.mp q204 (Classical.byContradiction q207))
                                           have q211 := fun (q209 : ¬Tropic.Good q9 true false q41) => Iff.mp (Tropic.Op.ltNot q9 q40 q39) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q39 q40) (@Tropic.Step.sign_cover q9 q41 q209))
                                           have q212 := Tropic.Lin.ofGood _ _ _ q39 _ _ _ (Tropic.spot_intro q9 q45 34 q41 27 rfl rfl) (Classical.byContradiction q211)
                                           have q213 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 35)) q208 (Tropic.Pack.spot (Nat.pow 27 34)) q212
                                           have q215 := fun (q202 : ¬Tropic.Good q9 true false q39) => Tropic.Lin.finish q9 q45 true q39 false (Tropic.Pack.spot (Nat.pow 27 36)) (Tropic.spot_intro q9 q45 36 q39 27 rfl rfl) (Tropic.Pack.plus
                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 34)) (Tropic.Pack.spot (Nat.pow 27 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 36)))))
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 35)) (Tropic.Pack.spot (Nat.pow 27 34)))) (Tropic.Lin.plus _ _ _ _ _ q203 _ q213) 0 (@Tropic.checked q9 q45 _ 27 rfl rfl) q202
                                           have q216 := Iff.mpr (Tropic.Step.inv_good q9 q39 q201 rfl true false) (Classical.byContradiction q215)
                                           have q217 := Tropic.Step.prod_sign q9 (Slot.t s * Slot.ell s) q201 q37 (Tropic.Op.divRow q9 (Slot.t s * Slot.ell s) q39) false false q200 q216
                                           have q218 := fun (q193 : Tropic.Promo q9 false q36 q37) => Tropic.Step.promo_sign _ _ _ _ q193 q217
                                           have q219 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q45 33 q37 27 rfl rfl) q218
                                           have q220 := @Iff.mp _ (Tropic.Good q9 true true q38) (Tropic.Op.leSub q9 q37 (Slot.nu s)) (And.left (Slot.nu_bounds s))
                                           have q221 := Tropic.Lin.ofGood _ _ _ q36 _ _ _ (Tropic.spot_intro q9 q45 32 q38 27 rfl rfl) q220
                                           have q239 := fun (q7 : ¬Tropic.Cmp q9 q10 (Slot.nu s) q11) => have q141 := (fun (q138 : Tropic.Cmp q9 q49 (Slot.nu s) q27) => have q139 := (Tropic.Step.cmp_link _ _ _ _ q138
                                             (Tropic.Step.cmp_z _ _ _ _ q7) :); have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q45 3 q27 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) (@Iff.mp _ _
                                             (@Iff.refl _) nu) q139 _ (@Tropic.Mag.plus q9 q45 q10 _ (@Tropic.Mag.strong q9 q45 q10 q10 q11 _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) _ _ q135 q7 q16) _
                                             (@Tropic.Mag.weak q9 q45 q10 q49 _ _ q135 q27 _ (Tropic.spot_intro q9 q45 3 q27 27 rfl rfl) q138 (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.twoMark q9 q10)))
                                             (@Tropic.checked q9 q45 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q140 :) :); have q142 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q45 3 q27 27 rfl rfl) q141 :);
                                             have q143 := (Tropic.Lin.plus _ _ _ _ _ q137 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q142 :); have q173 := (fun (q144 : Tropic.Cmp q9 q49 (Slot.nu s) q31) =>
                                             have q145 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q45 q21 _ q92 _ q105) _ (@Tropic.Mag.plus q9 q45 q21 _ q118 _ (@Tropic.Mag.plus q9 q45 q21 _ q134 _
                                             (@Tropic.Mag.weak q9 q45 q21 q49 _ _ q135 q31 _ (Tropic.spot_intro q9 q45 11 q31 27 rfl rfl) q144 (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q9 q21)))) :);
                                             have q146 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q45 q21 _ q51 _ (@Tropic.Mag.plus q9 q45 q21 _ (Tropic.Mag.ofUnit _ _ q21 _ q60) _ (Tropic.Mag.ofUnit _ _ q21 _ q65))) _ q145 :);
                                             have q147 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) _ _ q135 q7 q16 _ q146 (@Tropic.checked q9 q45 _ 27 rfl rfl) :); have q158 := (Tropic.Mag.joinOut _ _ _ _
                                             (Tropic.Mag.joinOut _ _ _ _ q147 q151) q157 :); have q165 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q158 q160) q164 :); (Tropic.Mag.finish _ _
                                             (Tropic.Mag.joinOut _ _ _ _ q165 q171) :) :); have q174 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q45 11 q31 27 rfl rfl) q173 :); have q178 := (fun
                                             (q136 : ¬Tropic.Cmp q9 q49 (Slot.nu s) q36) => have q175 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q45 31 q36 27 rfl rfl) q136 :); have q176 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q174 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 31))) q175 :); (Tropic.Lin.finish q9 q45 false (Slot.nu s) true (Tropic.Pack.spot
                                             (Nat.pow 27 4)) q135 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 2)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 31)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 27 31))))) (Tropic.Lin.plus _ _ _ _ _ q143 _ q176) 0 (@Tropic.checked q9 q45 _ 27 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q7) :) :);
                                             have q179 := (Tropic.Mag.weak _ _ _ _ _ _ q135 _ _ (Tropic.spot_intro q9 q45 31 q36 27 rfl rfl) (Classical.byContradiction q178) (Tropic.Step.cmp_z _ _ _ _ q7) (Tropic.Mag.twoMark q9 q21) :);
                                             have q185 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q178) (Tropic.Step.cmp_z _ _ _ _ q7) :); have q187 := (Tropic.Mag.strong _ _ q10 _ _ _
                                             (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) _ _ q135 q7 q16 :); have q190 := (fun (q184 : Tropic.Promo q9 true q36 q27) => have q186 := (Tropic.Step.cmp_link _ q49 _ _
                                             (Tropic.Step.promo_cmp _ _ _ _ q184) q185 :); have q188 := (Tropic.Mag.plus _ _ _ _ q187 _ (@Tropic.Mag.plus q9 q45 q10 _ (@Tropic.Mag.weak q9 q45 q10 q49 _ _ q135 q36 _
                                             (Tropic.spot_intro q9 q45 31 q36 27 rfl rfl) (Classical.byContradiction q178) (Tropic.Step.cmp_z _ _ _ _ q7) (@Tropic.Mag.twoMark q9 q10)) _ (@Tropic.Mag.weak q9 q45 q10 q49 q36 _
                                             (Tropic.spot_intro q9 q45 31 q36 27 rfl rfl) q27 _ (Tropic.spot_intro q9 q45 3 q27 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q184) q185 (@Tropic.Mag.twoMark q9 q10))) :);
                                             have q189 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q45 3 q27 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) nu) q186 _ q188
                                             (@Tropic.checked q9 q45 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q189 :) :); have q191 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q45 3 q27 27 rfl rfl) q190 :);
                                             have q192 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q36 _ q183) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q191 :); have q228 := (fun
                                             (q225 : Tropic.Good q9 true false q36) => have q226 := (Tropic.Step.sign_zero _ _ q225 (@Iff.mp _ _ (@Tropic.Op.leSub q9 _ q31) (@And.right _ _ (@Slot.nu_bounds t))) :);
                                             (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q178) (Tropic.Step.cmp_z _ _ _ _ q7) q226 :) :); have q230 := (fun (q180 : ¬Tropic.Cmp q9 q49 q36 q31) =>
                                             have q222 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q45 11 q31 27 rfl rfl) q180 :); have q223 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 27 32))) q221 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q222 :); have q224 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 33)) q219 _ q223 :);
                                             (Tropic.Lin.finish q9 q45 true q36 false (Tropic.Pack.spot (Nat.pow 27 31)) (Tropic.spot_intro q9 q45 31 q36 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.spot (Nat.pow 27 32)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 33)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 31))
                                             (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                             (Nat.pow 27 33)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 32))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) (Tropic.Lin.plus _ _ _ _ _ q192 _ q224) 0
                                             (@Tropic.checked q9 q45 _ 27 rfl rfl) q228 :) :); have q231 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q45 31 q36 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 11 q31 27 rfl rfl)
                                             (Classical.byContradiction q230) q185 (Tropic.Mag.twoMark q9 q21) :); have q232 := (Tropic.Mag.plus _ _ _ _ q134 _ (Tropic.Mag.plus _ _ _ _ q179 _ q231) :); have q233 := (Tropic.Mag.plus _ _ _ _
                                             (Tropic.Mag.plus _ _ _ _ q105 _ q118) _ q232 :); have q234 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q51 _ q94) _ q233 :); have q235 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                             (@Tropic.spot_intro q9 _ 1 q11 27 rfl rfl) _ _ (@Tropic.spot_intro q9 _ 4 _ 27 rfl rfl) q7 q16 _ q234 (@Tropic.checked q9 q45 _ 27 rfl rfl) :); have q236 := (Tropic.Mag.joinOut _ _ _ _
                                             (Tropic.Mag.joinOut _ _ _ _ q235 q151) q157 :); have q237 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q236 q160) q164 :);
                                             (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q237 q171) :)
                                           have q240 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 (Slot.nu s)) (Classical.byContradiction q239)
                                           have q241 := @Iff.mp _ (¬Tropic.Cmp q9 q10 q11 q26) (@Iff.refl _) q240
                                           have q243 := Tropic.Lin.ofZero _ _ false (Slot.nu t) _ (@Tropic.Lin.rzPlus q9 q45 _ (@Tropic.Lin.rzNeg q9 q45 _ q182) _ (@Tropic.Lin.radd q9 q45 q26 _
                                             (@Tropic.spot_intro q9 q45 0 q26 27 rfl rfl) q25 _ (@Tropic.spot_intro q9 q45 37 q25 27 rfl rfl) _ _ q135 (@Tropic.Op.subRow q9 _ q25)))
                                           have q248 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q45 0 q26 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 37 q25 27 rfl rfl) _ _ q135 (Tropic.Op.subRow q9 (Slot.nu s) q25)
                                           have q249 := Tropic.Lin.rzPlus _ _ _ q248 _ (@Tropic.Lin.rzNeg q9 q45 _ (@Tropic.Lin.radd q9 q45 q43 _ (Tropic.spot_intro q9 q45 38 q43 27 rfl rfl) q42 _
                                             (@Tropic.spot_intro q9 q45 40 q42 27 rfl rfl) _ _ q181 (@Tropic.Op.subRow q9 _ q42)))
                                           have q250 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q45 _ (@Tropic.Lin.radd q9 q45 q44 _ (Tropic.spot_intro q9 q45 39 q44 27 rfl rfl) q42 _
                                             (@Tropic.spot_intro q9 q45 40 q42 27 rfl rfl) q25 _ (Tropic.spot_intro q9 q45 37 q25 27 rfl rfl) (@Tropic.Op.subRow q9 q25 q42)) _ (@Tropic.Lin.rzNeg q9 q45 _ q182)) _ q249
                                           have q297 := fun (q1 : ¬q5 = q6) => have q254 := (fun (q252 : Tropic.Good q9 false false q44) => q1 (@Iff.mpr _ _ (@RTrop.eq q4 q5 q6) (@Iff.mpr _ _ (@Tropic.Op.eqSub q9 q25 q42) q252)) :);
                                             have q257 := (fun (q256 : q25 = q42) => q1 (@Iff.mpr _ _ (@RTrop.eq q4 q5 q6) q256) :); have q258 := (Tropic.Op.impApp _ _ (@Scale.R.gap q4 q5 q6) (Iff.mpr (@Iff.refl _) q257) :);
                                             have q260 := (fun (q255 : ¬Tropic.Cmp q9 q10 q11 q44) => @Iff.mp _ (¬¬Grow q10 1 (q25 - q42)) (@Iff.refl _) q258 (@Iff.mpr _ _ (@Iff.refl _) q255) :); have q261 := (Tropic.Mag.weak _ _ _ _ _ _
                                             (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 39 q44 27 rfl rfl) (Classical.byContradiction q260) q16 (Tropic.Mag.rootMark q9 q10) :); have q264 := (fun
                                             (q251 : Tropic.Cmp q9 q49 q44 q27) => have q262 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q45 39 q44 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 3 q27 27 rfl rfl) q251 q254
                                             (Tropic.Mag.twoMark q9 q10) :); have q263 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q45 3 q27 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) (@Iff.mp _ _
                                             (@Iff.refl _) nu) (Tropic.Step.cmp_link _ _ _ _ q251 q254) _ (Tropic.Mag.plus _ _ _ _ q261 _ q262) (@Tropic.checked q9 q45 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q263 :) :);
                                             have q265 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q45 3 q27 27 rfl rfl) q264 :); have q266 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q44 _ q250)
                                             (Tropic.Pack.spot (Nat.pow 27 3)) q265 :); have q269 := (fun (q267 : Tropic.Cmp q9 q49 q44 q26) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q9 q45 q10 q10 q26 _
                                             (Tropic.spot_intro q9 q45 0 q26 27 rfl rfl) q11 _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) q241 (@Tropic.Step.cmp_link q9 q49 q44 q26 q267 q254) _ (@Tropic.Mag.plus q9 q45 q10 _ q261 _
                                             (@Tropic.Mag.weak q9 q45 q10 q49 q44 _ (Tropic.spot_intro q9 q45 39 q44 27 rfl rfl) q26 _ (Tropic.spot_intro q9 q45 0 q26 27 rfl rfl) q267 q254 (Tropic.Mag.twoMark q9 q10)))
                                             (@Tropic.checked q9 q45 _ 27 rfl rfl)) :); have q270 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q45 0 q26 27 rfl rfl) q269 :); have q274 := (fun
                                             (q247 : ¬Tropic.Cmp q9 q49 q44 q43) => have q271 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q45 38 q43 27 rfl rfl) q247 :); have q272 := (Tropic.Lin.plus _ _ _ _
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q270 (Tropic.Pack.spot (Nat.pow 27 38)) q271 :); (Tropic.Lin.finish q9 q45 false q44 false (Tropic.Pack.spot (Nat.pow 27 39))
                                             (Tropic.spot_intro q9 q45 39 q44 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 39))
                                             (Tropic.Pack.spot (Nat.pow 27 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 37)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3))
                                             (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
                                             (Tropic.Pack.spot (Nat.pow 27 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 38))
                                             (Tropic.Pack.spot (Nat.pow 27 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))))) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 27 0))) (Tropic.Pack.spot (Nat.pow 27 38)))) (Tropic.Lin.plus _ _ _ _ _ q266 _ q272) 0 (@Tropic.checked q9 q45 _ 27 rfl rfl) q254 :) :); have q275 := (Tropic.Step.cmp_link _ _ _ _
                                             (Classical.byContradiction q274) q254 :); have q277 := (fun (q246 : ¬Tropic.Cmp q9 q10 q11 q43) => have q276 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q45 38 q43 27 rfl rfl) _ _
                                             (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) q246 q275 _ (@Tropic.Mag.plus q9 q45 q10 _ q261 _ (@Tropic.Mag.weak q9 q45 q10 q49 q44 _ (Tropic.spot_intro q9 q45 39 q44 27 rfl rfl) q43 _
                                             (Tropic.spot_intro q9 q45 38 q43 27 rfl rfl) (Classical.byContradiction q274) q254 (Tropic.Mag.twoMark q9 q10))) (@Tropic.checked q9 q45 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q276 :) :);
                                             have q279 := (fun (q245 : Tropic.Cmp q9 q10 (Slot.nu t) q11) => @Iff.mp _ (¬Tropic.Cmp q9 q10 q11 q43) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q4 _) q245)
                                             (Classical.byContradiction q277) :); have q284 := (fun (q244 : Tropic.Cmp q9 q49 (Slot.nu t) q25) => have q280 := (Tropic.Step.cmp_link _ _ _ _ q244 (Tropic.Step.cmp_z _ _ _ _ q279) :);
                                             have q281 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q45 37 q25 27 rfl rfl) _ _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) (@Scale.R.mod q4 q5) q280 (Tropic.Mag.rootMark q9 q10) :);
                                             have q282 := (Tropic.Mag.weak _ _ _ _ _ _ q181 _ _ (Tropic.spot_intro q9 q45 37 q25 27 rfl rfl) q244 (Tropic.Step.cmp_z _ _ _ _ q279) (Tropic.Mag.twoMark q9 q10) :);
                                             have q283 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) _ _ q181 q279 q16 _ (Tropic.Mag.plus _ _ _ _ q281 _ q282) (@Tropic.checked q9 q45 _ 27 rfl rfl) :);
                                             (Tropic.Mag.finish _ _ q283 :) :); have q285 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q45 37 q25 27 rfl rfl) q284 :); have q286 := (Tropic.Lin.plus _ _ _ _ _ q243
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 37))) q285 :); have q289 := (fun (q287 : Tropic.Cmp q9 q49 (Slot.nu t) q27) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q9 q45 q10 q10 q27 _
                                             (Tropic.spot_intro q9 q45 3 q27 27 rfl rfl) q11 _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) nu) (@Tropic.Step.cmp_link q9 q49 _ q27 q287
                                             (Tropic.Step.cmp_z _ _ _ _ q279)) _ (@Tropic.Mag.plus q9 q45 q10 _ (@Tropic.Mag.strong q9 q45 q10 q10 q11 _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) _ _ q181 q279 q16) _
                                             (@Tropic.Mag.weak q9 q45 q10 q49 _ _ q181 q27 _ (Tropic.spot_intro q9 q45 3 q27 27 rfl rfl) q287 (Tropic.Step.cmp_z _ _ _ _ q279) (Tropic.Mag.twoMark q9 q10)))
                                             (@Tropic.checked q9 q45 _ 27 rfl rfl)) :); have q290 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q9 q45 3 q27 27 rfl rfl) q289 :); have q294 := (fun (q242 : ¬Tropic.Cmp q9 q49
                                             (Slot.nu t) q26) => have q291 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q9 q45 0 q26 27 rfl rfl) q242 :); have q292 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                             (Nat.pow 27 3)) q290 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))) q291 :); (Tropic.Lin.finish q9 q45 false (Slot.nu t) true (Tropic.Pack.spot (Nat.pow 27 2)) q181 (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                             (Nat.pow 27 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 37)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))))
                                             (Tropic.Lin.plus _ _ _ _ _ q286 _ q292) 0 (@Tropic.checked q9 q45 _ 27 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q279) :) :); have q295 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q294)
                                             (Tropic.Step.cmp_z _ _ _ _ q279) :); have q296 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) q241 q295 _
                                             (@Tropic.Mag.plus q9 q45 q10 _ (@Tropic.Mag.strong q9 q45 q10 q10 q11 _ (Tropic.spot_intro q9 q45 1 q11 27 rfl rfl) _ _ q181 q279 q16) _ (@Tropic.Mag.weak q9 q45 q10 q49 _ _ q181 q26 _
                                             (Tropic.spot_intro q9 q45 0 q26 27 rfl rfl) (Classical.byContradiction q294) (Tropic.Step.cmp_z _ _ _ _ q279) (Tropic.Mag.twoMark q9 q10))) (@Tropic.checked q9 q45 _ 27 rfl rfl) :);
                                             (Tropic.Mag.finish _ _ q296 :)
                                           exact Classical.byContradiction q297)]

set_option maxHeartbeats 4000000 in
theorem Here.below_rounded {x s} (h : Here z x) (hs : z.Live s) :
    h.rate hs ≤ₐ[z.r.v] (here_clamp z (z.G.upper (z.G.roundCap x))).rate hs := by
  let m := z.G.upper (z.G.roundCap x)
  have a : x ≤ m ∧ x =ₐ[z.G.v] m := z.G.upper_approx (by (set_option backward.isDefEq.respectTransparency false in
                                                          have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                          let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                                                          let q4 := floorWide z.toParams
                                                          let q5 := Tropic.Step.one q3
                                                          have q6 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 x) fun h => x) (Tropic.fork q3 2 (fun h => q4)
                                                            (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5)) }) 0 (Tropic.Op.sub q3 q4 x) 11 rfl rfl
                                                          have q7 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 x) fun h => x) (Tropic.fork q3 2 (fun h => q4)
                                                            (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5)) }) 1 x 11 rfl rfl
                                                          have q8 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 x) fun h => x) (Tropic.fork q3 2 (fun h => q4)
                                                            (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5)) }) 2 q4 11 rfl rfl
                                                          have q9 := Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 (Tropic.Op.subRow q3 q4 x)
                                                          have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q3 _ _ _ (@Tropic.spot_intro q3 _ 3 _ 11 rfl rfl) q5 _ (@Tropic.spot_intro q3 _ 4 q5 11 rfl rfl) q4 _ q8
                                                            (@Tropic.Op.subRow q3 q4 q5))
                                                          have q11 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10)
                                                          have q16 := fun (q14 : ¬Tropic.Good q3 true false (Tropic.Op.sub q3 q4 q5)) => @Iff.mp (1 < q4) _ (Tropic.Op.ltNot q3 q5 q4) (@And.left _ _ (@gaps_floorWide _)) (@Iff.mpr _ _
                                                            (@Tropic.Op.leSub q3 q4 q5) (@Tropic.Step.sign_cover q3 _ q14))
                                                          have q17 := Tropic.spot_intro q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 x) fun h => x) (Tropic.fork q3 2 (fun h => q4)
                                                            (Tropic.fork q3 3 (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5)) }) 3 (Tropic.Op.sub q3 q4 q5) 11 rfl rfl
                                                          have q18 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ q17 (Classical.byContradiction q16)
                                                          have q19 := @Iff.mp _ (Tropic.Good q3 true true (Tropic.Op.sub q3 q4 x)) (Tropic.Op.leSub q3 q4 x) (@And.left _ _ h)
                                                          have q20 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q6 q19) (Tropic.Pack.spot (Nat.pow 11 3)) q18
                                                          have q22 := fun (q1 : ¬0 ≤ x) => have q12 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q7 (Tropic.Step.sign_cover q3 x q1) :); have q13 := (Tropic.Lin.plus _ _ _ _ _ q11
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))) q12 :);
                                                            (Tropic.Lin.finish q3 ({ base := 11, env := Tropic.fork q3 1 (Tropic.fork q3 0 (fun h => Tropic.Op.sub q3 q4 x) fun h => x) (Tropic.fork q3 2 (fun h => q4) (Tropic.fork q3 3
                                                               (fun h => Tropic.Op.sub q3 q4 q5) fun h => q5)) }) true q5 true (Tropic.Pack.spot (Nat.pow 11 4)) (@Tropic.spot_intro _ _ 4 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))
                                                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 11 2)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.spot
                                                               (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q13 _ q20) 0 (@Tropic.checked q3 _ _ 11 rfl rfl) (Tropic.Step.pos_one q3) :)
                                                          exact Classical.byContradiction q22)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                     let q2 := z.toParams
                                                                                                     let q3 := q2.toSettings
                                                                                                     let q4 := Scale.v q3.G
                                                                                                     have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                     let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                                     let q7 := Scale.v (Params.d q2)
                                                                                                     have q8 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                     let q9 := Tropic.Step.one q6
                                                                                                     let q10 := Tropic.Op.sub q6 2 q4
                                                                                                     let q11 := q3.bar
                                                                                                     let q12 := Scale.v q3.h
                                                                                                     let q13 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 5 (Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => Tropic.Op.sub q6 x q4)
                                                                                                                                        (Tropic.fork q6 1 (fun h => q4) fun h => x)) (Tropic.fork q6 3 (fun h => Tropic.Op.sub q6 x (q7 ^ 2))
                                                                                                                                        (Tropic.fork q6 4 (fun h => q7 ^ 2) fun h => 2))) (Tropic.fork q6 8 (Tropic.fork q6 6 (fun h => q9)
                                                                                                       (Tropic.fork q6 7 (fun h => q10) fun h => q7)) (Tropic.fork q6 10 (Tropic.fork q6 9 (fun h => Tropic.Step.cost q6 q7) fun h => q11)
                                                                                                       (Tropic.fork q6 11 (fun h => q12) fun h => Tropic.Step.cost q6 q12))) }
                                                                                                     have q14 := Tropic.spot_intro q6 q13 0 (Tropic.Op.sub q6 x q4) 19 rfl rfl
                                                                                                     have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ (Tropic.spot_intro q6 q13 1 q4 19 rfl rfl) _ _ (Tropic.spot_intro q6 q13 2 x 19 rfl rfl)
                                                                                                       (Tropic.Op.subRow q6 x q4)
                                                                                                     have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q6 q13 3 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 4 _ 19 rfl rfl) _ _
                                                                                                       (Tropic.spot_intro q6 q13 2 x 19 rfl rfl) (@Tropic.Op.subRow q6 x _)
                                                                                                     have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                                                                                                     have q18 := Tropic.Lin.rzPlus _ _ _ q17 _ (@Tropic.Lin.rzPlus q6 q13 _ (@Tropic.Lin.rscale q6 q13 _ _
                                                                                                       (@Tropic.spot_intro q6 q13 5 _ 19 rfl rfl) q9 _ (@Tropic.spot_intro q6 q13 6 q9 19 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2)) _
                                                                                                       (@Tropic.Lin.radd q6 q13 q10 _ (@Tropic.spot_intro q6 q13 7 q10 19 rfl rfl) q4 _ (Tropic.spot_intro q6 q13 1 q4 19 rfl rfl) _ _
                                                                                                       (@Tropic.spot_intro q6 q13 5 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ q4)))
                                                                                                     have q21 := fun (q19 : ¬Tropic.Good q6 true false q9) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q19)
                                                                                                     have q22 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro q6 q13 6 q9 19 rfl rfl) (Classical.byContradiction q21)
                                                                                                     have q23 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) q22 2
                                                                                                     have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q18) _ q23
                                                                                                     let q30 := Tropic.Step.two q6
                                                                                                     have q31 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                                     have q32 := @Iff.mp _ (¬Tropic.Cmp q6 q12 q4 q9) (@Iff.refl _) (And.right (And.right q31))
                                                                                                     have q33 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.u) q11 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                                     let q34 := Scale.v q3.r
                                                                                                     have q35 := Tropic.Step.cmp_link q6 q34 q11 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q33)
                                                                                                     have q36 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q3.u) q7 q9) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                                                                                     have q37 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q13 8 q7 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 4 _ 19 rfl rfl) _ rfl
                                                                                                       (Tropic.Step.cmp_z _ _ _ _ q36)
                                                                                                     have q38 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q6 (Tropic.Mag.join q6 q12 q7) q34) _ q37
                                                                                                     have q39 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q13 9 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 _ q12 q7
                                                                                                       (@Tropic.Mag.leftMark q6 _ _ q34 (@Tropic.Mag.rootMark q6 _)))
                                                                                                     have q40 := Tropic.Mag.plus _ _ _ _ q38 _ (Tropic.Mag.times _ _ _ _ q39 2)
                                                                                                     have q41 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q13 _ _ (@Tropic.Mag.ofOne q6 q13 _
                                                                                                       (Tropic.spot_intro q6 q13 6 q9 19 rfl rfl))) _ q40
                                                                                                     have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.rscale q6 q13 _ _
                                                                                                       (@Tropic.spot_intro q6 q13 5 _ 19 rfl rfl) q9 _ (Tropic.spot_intro q6 q13 6 q9 19 rfl rfl) 1 2 (@Tropic.Op.castRow q6 2))) _
                                                                                                       (@Tropic.Lin.rzNeg q6 q13 _ (@Tropic.Lin.radd q6 q13 q10 _ (Tropic.spot_intro q6 q13 7 q10 19 rfl rfl) q4 _
                                                                                                       (Tropic.spot_intro q6 q13 1 q4 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 5 _ 19 rfl rfl) (@Tropic.Op.subRow q6 _ q4)))
                                                                                                     have q44 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q13 6 q9 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _
                                                                                                       (@Settings.on_G q3)))
                                                                                                     have q45 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) q44 2
                                                                                                     have q50 := fun (q42 : ¬Tropic.Cmp q6 q30 q4 q10) => have q46 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                                                                       (Tropic.spot_intro q6 q13 7 q10 19 rfl rfl) q42 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ q45 (Tropic.Pack.spot (Nat.pow 19 7)) q46 :);
                                                                                                       have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q4 _ q43) _ q47 :);
                                                                                                       (Tropic.Lin.finish q6 q13 false q4 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q6 q13 1 q4 19 rfl rfl) (Tropic.Pack.plus
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 5)) 1) (Tropic.Pack.swap
                                                                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                          (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))) (Tropic.Pack.plus
                                                                                                          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))) 2) (Tropic.Pack.spot (Nat.pow 19 7)))) q48 0
                                                                                                          (@Tropic.checked q6 q13 _ 19 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q32) :)
                                                                                                     have q51 := Tropic.Mag.twoMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q12 q7) q34)
                                                                                                     have q52 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 1 q4 19 rfl rfl) _ _ (Tropic.spot_intro q6 q13 7 q10 19 rfl rfl)
                                                                                                       (Classical.byContradiction q50) (Tropic.Step.cmp_z _ _ _ _ q32) q51
                                                                                                     have q56 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q11 q9) (@Iff.refl _) (@And.right _ _ (@gaps_d q2))
                                                                                                     have q57 := Tropic.Mag.rootMark q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q12 q7) q34)
                                                                                                     have q58 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q13 10 q11 19 rfl rfl) _ _ (Tropic.spot_intro q6 q13 6 q9 19 rfl rfl)
                                                                                                       (And.right (Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q33) (Tropic.Mag.rightMark _ _ _ _ q57)
                                                                                                     have q59 := Tropic.checked q6 q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.swap
                                                                                                       (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                       (Nat.pow 19 10))))) 19 rfl rfl
                                                                                                     have q60 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 6 q9 19 rfl rfl) _ _
                                                                                                       (Tropic.spot_intro q6 q13 10 q11 19 rfl rfl) q56 q35 _ q58 q59
                                                                                                     have q61 := @Iff.mp _ (¬Tropic.Cmp q6 q34 q12 q9) (@Iff.refl _) (@And.left _ _ (And.right q31))
                                                                                                     have q62 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q6 q13 11 q12 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 12 _ 19 rfl rfl)
                                                                                                       (Tropic.Step.cost_lb q6 q12) (Tropic.Step.cmp_z _ _ _ _ q61) q51
                                                                                                     have q63 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q6 q13 _ q12 _ (@Tropic.spot_intro q6 q13 12 _ 19 rfl rfl)
                                                                                                       (@Tropic.Mag.leftMark q6 _ q12 q7 (@Tropic.Mag.leftMark q6 _ _ q34 q57))) _ q62
                                                                                                     have q64 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q13 _ _ (@Tropic.Mag.ofOne q6 q13 _
                                                                                                       (Tropic.spot_intro q6 q13 6 q9 19 rfl rfl))) _ q63
                                                                                                     have q65 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 6 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q13 11 q12 19 rfl rfl)
                                                                                                       (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (And.right q31))) q35 _ q64 (@Tropic.checked q6 q13 _ 19 rfl rfl)
                                                                                                     have q67 := fun (q29 : Tropic.Cmp q6 q30 q10 (q7 ^ 2)) => have q53 := (Tropic.Mag.plus _ _ _ _ q52 _ (@Tropic.Mag.weak q6 q13 _ q30 q10 _
                                                                                                       (Tropic.spot_intro q6 q13 7 q10 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q13 4 _ 19 rfl rfl) q29 (@Tropic.Step.cmp_link q6 q30 q4 q10
                                                                                                       (Classical.byContradiction q50) (Tropic.Step.cmp_z _ _ _ _ q32)) q51) :); have q54 := (Tropic.Mag.plus _ _ _ _
                                                                                                       (@Tropic.Mag.times q6 q13 _ _ (@Tropic.Mag.weak q6 q13 _ q30 q7 _ (Tropic.spot_intro q6 q13 8 q7 19 rfl rfl) _ _
                                                                                                       (@Tropic.spot_intro q6 q13 9 _ 19 rfl rfl) (@Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                                                                       (@Tropic.Mag.twoMark q6 _)) 2) _ q53 :); have q55 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q13 6 q9 19 rfl rfl) _ _
                                                                                                       (Tropic.spot_intro q6 q13 1 q4 19 rfl rfl) q32 q35 _ (Tropic.Mag.plus _ _ _ _ q41 _ q54) (@Tropic.checked q6 q13 _ 19 rfl rfl) :);
                                                                                                       have q66 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q55 q60) q65 :); (Tropic.Mag.finish _ _ q66 :)
                                                                                                     have q68 := Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q6 q13 4 _ 19 rfl rfl) q67
                                                                                                     have q69 := Tropic.spot_intro q6 q13 3 (Tropic.Op.sub q6 x (q7 ^ 2)) 19 rfl rfl
                                                                                                     have q70 := @Iff.mp _ (Tropic.Good q6 true true (Tropic.Op.sub q6 x (q7 ^ 2))) (@Tropic.Op.leSub q6 x _) (@And.right _ _ h)
                                                                                                     have q71 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) q68 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                       (Nat.pow 19 3))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q69 q70)
                                                                                                     have q76 := fun (q73 : Tropic.Good q6 true false q10) => have q74 := (Tropic.Step.sign_zero _ _ q73 (@Iff.mp _ _ (@Tropic.Op.leSub q6 _ q4)
                                                                                                       (@Scale.two_le _)) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q50) (Tropic.Step.cmp_z _ _ _ _ q32) q74 :)
                                                                                                     have q78 := fun (q1 : ¬x ≤ q4) => have q27 := (fun (q25 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 x q4)) => q1 (@Iff.mpr _ _
                                                                                                       (@Tropic.Op.leSub q6 x q4) (@Tropic.Step.sign_cover q6 _ q25)) :); have q28 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q14
                                                                                                       (Classical.byContradiction q27) :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q28 _ q71 :);
                                                                                                       (Tropic.Lin.finish q6 q13 true q10 false (Tropic.Pack.spot (Nat.pow 19 7)) (@Tropic.spot_intro _ _ 7 _ 19 rfl rfl) (Tropic.Pack.plus
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                          (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus
                                                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                          (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 5)) 1) (Tropic.Pack.swap
                                                                                                          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 6)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7))
                                                                                                          (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))))) (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                          (Nat.pow 19 6)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                          (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q72) 0
                                                                                                          (@Tropic.checked q6 q13 _ 19 rfl rfl) q76 :)
                                                                                                     exact Classical.byContradiction q78))
  have l : x ≤ clamp z m := by unfold clamp; (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := z.toParams
                                              let q3 := Scale.v (Params.d q2) ^ 2
                                              let q4 := min m q3
                                              let q5 := max (floorWide q2) q4
                                              have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                              let q8 := Tropic.Op.sub q7 m q4
                                              let q9 := Tropic.Op.sub q7 x q5
                                              let q10 := Tropic.Op.sub q7 x m
                                              let q11 := Tropic.Op.sub q7 x q3
                                              let q12 : (Tropic.Basis q7) := { base := 17, env := Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q8) fun h => q4) (Tropic.fork q7 2 (fun h => m) (Tropic.fork q7 3 (fun h =>
                                                                                 Tropic.Op.sub q7 q5 q4) fun h => q5))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h => q9) (Tropic.fork q7 6 (fun h => x) fun h => q10)) (Tropic.fork q7 8
                                                (fun h => Tropic.Op.sub q7 q3 q4) (Tropic.fork q7 9 (fun h => q3) fun h => q11))) }
                                              have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 0 q8 17 rfl rfl) _ _ (Tropic.spot_intro q7 q12 1 q4 17 rfl rfl) _ _ (Tropic.spot_intro q7 q12 2 m 17 rfl rfl)
                                                (Tropic.Op.subRow q7 m q4)
                                              have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 3 _ 17 rfl rfl) q4 _ (Tropic.spot_intro q7 q12 1 q4 17 rfl rfl) q5 _
                                                (@Tropic.spot_intro q7 q12 4 q5 17 rfl rfl) (@Tropic.Op.subRow q7 q5 q4))
                                              have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 7 q10 17 rfl rfl) _ _ (Tropic.spot_intro q7 q12 2 m 17 rfl rfl) _ _ (Tropic.spot_intro q7 q12 6 x 17 rfl rfl)
                                                (Tropic.Op.subRow q7 x m)
                                              have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q9 _ (@Tropic.spot_intro q7 q12 5 q9 17 rfl rfl) q5 _ (@Tropic.spot_intro q7 q12 4 q5 17 rfl rfl) x _
                                                (@Tropic.spot_intro q7 q12 6 x 17 rfl rfl) (@Tropic.Op.subRow q7 x q5))) _ q15
                                              have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14) _ q16
                                              have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q12 10 q11 17 rfl rfl) _ _ (Tropic.spot_intro q7 q12 9 q3 17 rfl rfl) _ _ (Tropic.spot_intro q7 q12 6 x 17 rfl rfl)
                                                (Tropic.Op.subRow q7 x q3)
                                              have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q12 _ (@Tropic.Lin.radd q7 q12 q9 _ (Tropic.spot_intro q7 q12 5 q9 17 rfl rfl) q5 _ (@Tropic.spot_intro q7 q12 4 q5 17 rfl rfl) x _
                                                (Tropic.spot_intro q7 q12 6 x 17 rfl rfl) (@Tropic.Op.subRow q7 x q5))) _ q23
                                              have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q12 _ (@Tropic.Lin.radd q7 q12 _ _ (@Tropic.spot_intro q7 q12 8 _ 17 rfl rfl) q4 _ (Tropic.spot_intro q7 q12 1 q4 17 rfl rfl) q3 _
                                                (@Tropic.spot_intro q7 q12 9 q3 17 rfl rfl) (@Tropic.Op.subRow q7 q3 q4)) _ q14) _ q24
                                              have q26 := Tropic.spot_intro q7 q12 8 (Tropic.Op.sub q7 q3 q4) 17 rfl rfl
                                              have q29 := @Iff.mp _ (Tropic.Good q7 true true q11) (Tropic.Op.leSub q7 x q3) (@And.right _ _ h)
                                              have q30 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q12 10 q11 17 rfl rfl) q29
                                              have q31 := Tropic.Lin.ofGood _ _ true q9 false _ _ (@Tropic.spot_intro q7 q12 3 _ 17 rfl rfl) (@Tropic.Op.maxY q7 _ q4)
                                              have q32 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 3)) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))) q30
                                              have q41 := @Iff.mp _ (Tropic.Good q7 true true q10) (Tropic.Op.leSub q7 x m) (@And.left _ _ a)
                                              have q42 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q7 q12 7 q10 17 rfl rfl) q41
                                              have q43 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 3)) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))) q42
                                              have q45 := fun (q1 : ¬x ≤ q5) => have q21 := (fun (q19 : Tropic.Good q7 false false q9) => have q20 := (@Iff.mpr _ (Tropic.Good q7 true true q9) (Tropic.Op.leSub q7 x q5)
                                                (Tropic.Step.of_zero _ _ true q19) :); (q1 q20 :) :); have q34 := (fun (q33 : Tropic.Good q7 true true q9) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub q7 x q5) q33) :); have q36 := (fun
                                                (q22 : ¬Tropic.Good q7 false false q8) => have q27 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q7 m q3 q22) :); have q28 := (Tropic.Lin.plus _ _ _ _ _
                                                (Tropic.Lin.ofZero _ _ true q9 _ q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q26 q27) :); (Tropic.Lin.finish q7 q12 true q9 true
                                                (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q7 q12 5 q9 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))))
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q32) 0
                                                (@Tropic.checked q7 q12 _ 17 rfl rfl) q34 :) :); have q38 := (fun (q18 : Tropic.Cmp q7 (Tropic.Step.two q7) q9 q8) => Tropic.Step.cmp_link _ _ _ _ q18 q21 (Classical.byContradiction q36) :);
                                                have q39 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q12 0 q8 17 rfl rfl) q38 :); have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q17)
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q39 :); (Tropic.Lin.finish q7 q12 true q9 true (Tropic.Pack.spot (Nat.pow 17 5)) (@Tropic.spot_intro _ _ 5 _ 17 rfl rfl) (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
                                                                                                                (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                (Nat.pow 17 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5))
                                                                                                                (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))))
                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap
                                                                                                                (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q43) 0 (@Tropic.checked q7 q12 _ 17 rfl rfl) q34 :)
                                              exact Classical.byContradiction q45)
  have e : x =ₐ[z.G.v] clamp z m := by unfold clamp; (set_option backward.isDefEq.respectTransparency false in
                                                      let q2 := z.toParams
                                                      let q3 := q2.toSettings
                                                      let q4 := Scale.v q3.G
                                                      let q5 := floorWide q2
                                                      let q6 := Scale.v (Params.d q2) ^ 2
                                                      let q7 := min m q6
                                                      let q8 := max q5 q7
                                                      have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                      let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                      let q11 := Tropic.Op.sub q10 q8 q5
                                                      let q12 := x - q8
                                                      let q13 := Tropic.Op.sub q10 q8 q7
                                                      let q14 := Tropic.Step.one q10
                                                      let q15 : (Tropic.Basis q10) := { base := 21, env := Tropic.fork q10 6 (Tropic.fork q10 2 (Tropic.fork q10 0 (fun h => q11) (Tropic.fork q10 1 (fun h => q5) fun h => q8))
                                                                                          (Tropic.fork q10 4 (Tropic.fork q10 3 (fun h => q12) fun h => x) (Tropic.fork q10 5 (fun h => Tropic.Op.sub q10 q5 x) fun h =>
                                                                                          Tropic.Op.sub q10 m q7))) (Tropic.fork q10 10 (Tropic.fork q10 8 (Tropic.fork q10 7 (fun h => q7) fun h => m) (Tropic.fork q10 9 (fun h => q13)
                                                        fun h => Tropic.Op.sub q10 x m)) (Tropic.fork q10 12 (Tropic.fork q10 11 (fun h => q14) fun h => Tropic.Op.sub q10 q6 q7) (Tropic.fork q10 13 (fun h => q6) fun h =>
                                                        Tropic.Op.sub q10 x q6))) }
                                                      have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q15 0 q11 21 rfl rfl) _ _ (Tropic.spot_intro q10 q15 1 q5 21 rfl rfl) _ _ (Tropic.spot_intro q10 q15 2 q8 21 rfl rfl)
                                                        (Tropic.Op.subRow q10 q8 q5)
                                                      have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q15 3 q12 21 rfl rfl) _ _ (Tropic.spot_intro q10 q15 2 q8 21 rfl rfl) _ _ (Tropic.spot_intro q10 q15 4 x 21 rfl rfl)
                                                        (Tropic.Op.subRow q10 x q8)
                                                      have q18 := Tropic.Lin.rzPlus _ _ _ q17 _ (@Tropic.Lin.radd q10 q15 _ _ (@Tropic.spot_intro q10 q15 5 _ 21 rfl rfl) x _ (Tropic.spot_intro q10 q15 4 x 21 rfl rfl) q5 _
                                                        (Tropic.spot_intro q10 q15 1 q5 21 rfl rfl) (@Tropic.Op.subRow q10 q5 x))
                                                      have q19 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q18)
                                                      have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q15 9 q13 21 rfl rfl) _ _ (Tropic.spot_intro q10 q15 7 q7 21 rfl rfl) _ _ (Tropic.spot_intro q10 q15 2 q8 21 rfl rfl)
                                                        (Tropic.Op.subRow q10 q8 q7)
                                                      have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q15 _ (@Tropic.Lin.radd q10 q15 _ _ (@Tropic.spot_intro q10 q15 6 _ 21 rfl rfl) q7 _
                                                        (@Tropic.spot_intro q10 q15 7 q7 21 rfl rfl) m _ (@Tropic.spot_intro q10 q15 8 m 21 rfl rfl) (@Tropic.Op.subRow q10 m q7))) _ q21
                                                      have q23 := Tropic.Lin.rzPlus _ _ _ q17 _ (@Tropic.Lin.rzNeg q10 q15 _ (@Tropic.Lin.radd q10 q15 _ _ (@Tropic.spot_intro q10 q15 10 _ 21 rfl rfl) m _
                                                        (@Tropic.spot_intro q10 q15 8 m 21 rfl rfl) x _ (Tropic.spot_intro q10 q15 4 x 21 rfl rfl) (@Tropic.Op.subRow q10 x m)))
                                                      have q24 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
                                                      have q25 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q10 q15 6 _ 21 rfl rfl) (Tropic.Op.minX q10 m q6)
                                                      have q26 := Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.spot (Nat.pow 21 6)) q25
                                                      have q29 := Tropic.spot_intro q10 q15 10 (Tropic.Op.sub q10 x m) 21 rfl rfl
                                                      let q33 := q3.bar
                                                      have q34 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q3.u) q33 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                      have q35 := Tropic.Step.cmp_link q10 (Scale.v q3.r) q33 q14 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q34)
                                                      have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q15 _ (@Tropic.Lin.radd q10 q15 _ _ (@Tropic.spot_intro q10 q15 12 _ 21 rfl rfl) q7 _
                                                        (Tropic.spot_intro q10 q15 7 q7 21 rfl rfl) q6 _ (@Tropic.spot_intro q10 q15 13 q6 21 rfl rfl) (@Tropic.Op.subRow q10 q6 q7)) _ (@Tropic.Lin.rzNeg q10 q15 _ q21)) _
                                                        (@Tropic.Lin.rzPlus q10 q15 _ (@Tropic.Lin.rzNeg q10 q15 _ q17) _ (@Tropic.Lin.radd q10 q15 _ _ (@Tropic.spot_intro q10 q15 14 _ 21 rfl rfl) q6 _
                                                        (@Tropic.spot_intro q10 q15 13 q6 21 rfl rfl) x _ (Tropic.spot_intro q10 q15 4 x 21 rfl rfl) (@Tropic.Op.subRow q10 x q6)))
                                                      have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q15 _ q21) _ (@Tropic.Lin.rzPlus q10 q15 _ (@Tropic.Lin.radd q10 q15 _ _ (@Tropic.spot_intro q10 q15 5 _ 21 rfl rfl) x _
                                                        (Tropic.spot_intro q10 q15 4 x 21 rfl rfl) q5 _ (Tropic.spot_intro q10 q15 1 q5 21 rfl rfl) (@Tropic.Op.subRow q10 q5 x)) _ (@Tropic.Lin.radd q10 q15 _ _ q29 m _
                                                        (@Tropic.spot_intro q10 q15 8 m 21 rfl rfl) x _ (Tropic.spot_intro q10 q15 4 x 21 rfl rfl) (@Tropic.Op.subRow q10 x m)))
                                                      have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q15 _ (@Tropic.Lin.radd q10 q15 _ _ (@Tropic.spot_intro q10 q15 6 _ 21 rfl rfl) q7 _
                                                        (Tropic.spot_intro q10 q15 7 q7 21 rfl rfl) m _ (@Tropic.spot_intro q10 q15 8 m 21 rfl rfl) (@Tropic.Op.subRow q10 m q7)) _ q16) _ q44
                                                      have q46 := Tropic.spot_intro q10 q15 6 (Tropic.Op.sub q10 m q7) 21 rfl rfl
                                                      have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q15 _ (@Tropic.Lin.radd q10 q15 _ _ q46 q7 _ (Tropic.spot_intro q10 q15 7 q7 21 rfl rfl) m _
                                                        (@Tropic.spot_intro q10 q15 8 m 21 rfl rfl) (@Tropic.Op.subRow q10 m q7)) _ (@Tropic.Lin.rzNeg q10 q15 _ q21)) _ (@Tropic.Lin.rzPlus q10 q15 _ (@Tropic.Lin.rzNeg q10 q15 _ q17) _
                                                        (@Tropic.Lin.radd q10 q15 _ _ q29 m _ (@Tropic.spot_intro q10 q15 8 m 21 rfl rfl) x _ (Tropic.spot_intro q10 q15 4 x 21 rfl rfl) (@Tropic.Op.subRow q10 x m)))
                                                      have q58 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 x m)) (Tropic.Op.leSub q10 x m) (@And.left _ _ a)
                                                      have q59 := Tropic.spot_intro q10 q15 5 (Tropic.Op.sub q10 q5 x) 21 rfl rfl
                                                      have q60 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q5 x)) (Tropic.Op.leSub q10 q5 x) (@And.left _ _ h)
                                                      have q61 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q59 q60) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))
                                                        (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q29 q58)
                                                      have q74 := Tropic.Lin.ofGood _ _ true q12 false _ _ (Tropic.spot_intro q10 q15 9 q13 21 rfl rfl) (Tropic.Op.maxY q10 q5 q7)
                                                      have q75 := Tropic.spot_intro q10 q15 14 (Tropic.Op.sub q10 x q6) 21 rfl rfl
                                                      have q76 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 x q6)) (Tropic.Op.leSub q10 x q6) (@And.right _ _ h)
                                                      have q77 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) q74 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q75 q76)
                                                      have q89 := fun (q1 : ¬AlmostEq q4 x q8) => have q32 := (fun (q31 : ¬Tropic.Cmp q10 q4 q14 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q31) :); have q36 := (Tropic.Step.cmp_link _ _ _ _
                                                        (Classical.byContradiction q32) q35 :); have q38 := (fun (q30 : Tropic.Cmp q10 (Tropic.Step.two q10) q12 (Tropic.Op.sub q10 x m)) =>
                                                        have q37 := (Tropic.Mag.forceOut _ _ _ _ _ _ q29 _ _ (Tropic.spot_intro q10 q15 11 q14 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ a))
                                                        (Tropic.Step.cmp_link _ _ _ _ q30 q36) _ (@Tropic.Mag.plus q10 q15 q4 _ (@Tropic.Mag.weak q10 q15 q4 q4 q14 _ (Tropic.spot_intro q10 q15 11 q14 21 rfl rfl) q12 _
                                                        (Tropic.spot_intro q10 q15 3 q12 21 rfl rfl) (Classical.byContradiction q32) q35 (@Tropic.Mag.rootMark q10 q4)) _ (@Tropic.Mag.weak q10 q15 q4 _ q12 _
                                                        (Tropic.spot_intro q10 q15 3 q12 21 rfl rfl) _ _ q29 q30 q36 (@Tropic.Mag.twoMark q10 q4))) (@Tropic.checked q10 q15 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _ q37 :) :);
                                                        have q70 := (fun (q43 : Tropic.Good q10 false false (Tropic.Op.sub q10 m q7)) => have q47 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q46 (Tropic.Step.of_zero _ _ true q43) :);
                                                        have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) q47 :); have q51 := (Tropic.Lin.plus _ _ _ _ _
                                                        (Tropic.Lin.ofZero _ _ false q12 _ q50) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Lin.ofGood _ _ false q12 true _ _ q46 q43) :); have q55 := (fun
                                                        (q49 : ¬Tropic.Good q10 false false q11) => have q52 := (Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q10 q15 9 q13 21 rfl rfl) (Tropic.Op.maxComp q10 q5 q7 q49) :);
                                                        have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q29 q38) :);
                                                        (Tropic.Lin.finish q10 q15 false q12 true (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q10 q15 3 q12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))
                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))))
                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))))
                                                        (Tropic.Lin.plus _ _ _ _ _ q51 _ q53) 0 (@Tropic.checked q10 q15 _ 21 rfl rfl) q36 :) :); have q56 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q55) :);
                                                        have q57 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q10 q15 0 q11 21 rfl rfl) q56 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 21 0))) q57 _ q61 :); have q68 := (fun (q63 : Tropic.Good q10 true true q13) => have q64 := (Tropic.Step.sign_zero _ _ (Tropic.Op.maxY q10 q5 q7) q63 :);
                                                        have q65 := (Tropic.Lin.ofGood _ _ false q12 false _ _ (Tropic.spot_intro q10 q15 9 q13 21 rfl rfl) q64 :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) q65
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q29 q38) :); (Tropic.Lin.finish q10 q15 false q12 true (Tropic.Pack.spot (Nat.pow 21 3))
                                                        (Tropic.spot_intro q10 q15 3 q12 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                        (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q66) 0 (@Tropic.checked q10 q15 _ 21 rfl rfl) q36 :) :);
                                                        (Tropic.Lin.finish q10 q15 true q13 true (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.spot_intro q10 q15 9 q13 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus
                                                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))))) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10)))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q62) 0 (@Tropic.checked q10 q15 _ 21 rfl rfl) q68 :) :);
                                                        have q71 := (Tropic.Step.of_zero _ _ true (Tropic.Op.minComp q10 m q6 q70) :); have q72 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (@Tropic.spot_intro q10 q15 12 _ 21 rfl rfl) q71 :);
                                                        have q73 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q42) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) q72 :); have q79 := (fun
                                                        (q41 : ¬Tropic.Good q10 true true q12) => Tropic.Lin.finish q10 q15 true q12 true (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q10 q15 3 q12 21 rfl rfl) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 21 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 21 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 21 14))))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q77) 0 (@Tropic.checked q10 q15 _ 21 rfl rfl) q41 :); have q82 := (fun (q40 : Tropic.Good q10 true false q12) =>
                                                        have q80 := (Tropic.Step.sign_zero _ _ q40 (Classical.byContradiction q79) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q32) q35 q80 :) :); have q84 := (fun
                                                        (q20 : ¬Tropic.Good q10 false false q11) => have q27 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp q10 q5 q7 q20) :); have q28 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
                                                        (Tropic.spot_intro q10 q15 9 q13 21 rfl rfl) q27 :); have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) q28 (Tropic.Pack.spot (Nat.pow 21 10))
                                                        (Tropic.Lin.ofSmall _ _ true _ false _ _ q29 q38) :); (Tropic.Lin.finish q10 q15 true q12 false (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro q10 q15 3 q12 21 rfl rfl)
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot
                                                        (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 7)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 8)))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))))) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.spot
                                                        (Nat.pow 21 10)))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q39) 0 (@Tropic.checked q10 q15 _ 21 rfl rfl) q82 :) :); have q85 := (Tropic.Step.of_zero _ _ true
                                                        (Classical.byContradiction q84) :); have q86 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q10 q15 0 q11 21 rfl rfl) q85 :); have q87 := (Tropic.Lin.plus _ _ _ _
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))) q86 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (@Tropic.Lin.ofGood q10 q15 _ q12 _ _ _ q59 q60) :);
                                                        (Tropic.Lin.finish q10 q15 true q12 false (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro _ _ 3 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Lin.plus _ _ _ _ _ q19 _ q87) 0 (@Tropic.checked q10 q15 _ 21 rfl rfl) q82 :)
                                                      exact Classical.byContradiction q89)
  have k := here_clamp z m
  unfold Here.rate Scale.res'
  rw [show z.G.res (x/z.d.v) = z.G.res (clamp z m / z.d.v) by
    rw [div_eq_mul_inv,div_eq_mul_inv, Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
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
                                                          let q13 := Scale.v q4
                                                          let q14 := floorWide q2
                                                          let q15 := Scale.v (Params.d q2)
                                                          let q16 := Scale.v q3.h
                                                          let q17 := Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 (Tropic.Mag.join q6 q13 q14) q15) q11) q16
                                                          have q18 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q6 q17)
                                                          have q19 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q18)
                                                          let q20 := Tropic.Step.cost q6 q14
                                                          let q21 := Tropic.Op.sub q6 q14 q9
                                                          let q22 := Tropic.Op.sub q6 q14 x
                                                          let q23 := clamp z m
                                                          let q24 := Tropic.Op.sub q6 x q23
                                                          let q25 := q15 ^ 2
                                                          let q26 := Tropic.Op.sub q6 q23 q25
                                                          let q27 : (Tropic.Basis q6) := { base := 19, env := Tropic.fork q6 7 (Tropic.fork q6 3 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q9) fun h => x) (Tropic.fork q6 2 (fun h => q20)
                                                                                             fun h => q14)) (Tropic.fork q6 5 (Tropic.fork q6 4 (fun h => q21) fun h => q15) (Tropic.fork q6 6 (fun h => Tropic.Step.cost q6 q15) fun h => q8)))
                                                                                             (Tropic.fork q6 11 (Tropic.fork q6 9 (Tropic.fork q6 8 (fun h => q16) fun h => Tropic.Step.cost q6 q16) (Tropic.fork q6 10 (fun h => q13) fun h =>
                                                            Tropic.Step.cost q6 q13)) (Tropic.fork q6 13 (Tropic.fork q6 12 (fun h => q22) fun h => q24) (Tropic.fork q6 14 (fun h => q23) (Tropic.fork q6 15 (fun h => q26) fun h => q25)))) }
                                                          have q28 := Tropic.Mag.marked _ _ _ _ _ (Tropic.spot_intro q6 q27 2 q20 19 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q19)
                                                          have q29 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 _ _ _ (@Tropic.Mag.ofOne q6 _ _ (@Tropic.spot_intro q6 _ 0 q9 19 rfl rfl))) _ q28
                                                          have q30 := @Iff.mp _ (¬Tropic.Cmp q6 (slotCap q2) q14 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                          let q31 := Tropic.Step.two q6
                                                          have q32 := Tropic.Mag.weak q6 q27 q17 q31 q14 (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q6 q27 3 q14 19 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 19 2))
                                                            (Tropic.spot_intro q6 q27 2 q20 19 rfl rfl) (Tropic.Step.cost_lb q6 q14) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q6 q17)
                                                          have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q27 12 q22 19 rfl rfl) _ _ (Tropic.spot_intro q6 q27 1 x 19 rfl rfl) _ _ (Tropic.spot_intro q6 q27 3 q14 19 rfl rfl)
                                                            (Tropic.Op.subRow q6 q14 x)
                                                          have q35 := Tropic.Lin.rzPlus _ _ _ q34 _ (@Tropic.Lin.rzNeg q6 q27 _ (@Tropic.Lin.radd q6 q27 q21 _ (Tropic.spot_intro q6 q27 4 q21 19 rfl rfl) q9 _
                                                            (@Tropic.spot_intro q6 q27 0 q9 19 rfl rfl) q14 _ (Tropic.spot_intro q6 q27 3 q14 19 rfl rfl) (@Tropic.Op.subRow q6 q14 q9)))
                                                          have q42 := @Iff.mp _ (¬Tropic.Cmp q6 q7 q15 q9) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                                          have q43 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q6 q27 5 q15 19 rfl rfl) _ _ (Tropic.spot_intro q6 q27 16 q25 19 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q42)
                                                          let q44 := Tropic.Mag.join q6 (Tropic.Mag.join q6 q13 q15) q11
                                                          let q45 := Tropic.Mag.join q6 q44 q16
                                                          have q46 := Tropic.Mag.leftMark q6 q45 q44 q16 (Tropic.Mag.rootMark q6 q45)
                                                          have q47 := Tropic.Mag.leftMark q6 q45 (Tropic.Mag.join q6 q13 q15) q11 q46
                                                          have q48 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q27 6 _ 19 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q47)
                                                          have q49 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q43) _ (Tropic.Mag.times _ _ _ _ q48 2)
                                                          have q50 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q27 _ _ (@Tropic.Mag.ofOne q6 q27 _ (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl))) _ q49
                                                          have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q27 15 q26 19 rfl rfl) _ _ (Tropic.spot_intro q6 q27 16 q25 19 rfl rfl) _ _ (Tropic.spot_intro q6 q27 14 q23 19 rfl rfl)
                                                            (Tropic.Op.subRow q6 q23 q25)
                                                          have q54 := Tropic.Lin.rzPlus _ _ _ q53 _ (@Tropic.Lin.rzNeg q6 q27 _ (@Tropic.Lin.radd q6 q27 q21 _ (Tropic.spot_intro q6 q27 4 q21 19 rfl rfl) q9 _
                                                            (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl) q14 _ (Tropic.spot_intro q6 q27 3 q14 19 rfl rfl) (@Tropic.Op.subRow q6 q14 q9)))
                                                          have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q6 q27 _ q34 _ (@Tropic.Lin.radd q6 q27 q24 _ (@Tropic.spot_intro q6 q27 13 q24 19 rfl rfl) q23 _
                                                            (@Tropic.spot_intro q6 q27 14 q23 19 rfl rfl) x _ (Tropic.spot_intro q6 q27 1 x 19 rfl rfl) (@Tropic.Op.subRow q6 x q23))) _ q54
                                                          have q58 := fun (q56 : ¬Tropic.Good q6 true false q9) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q56)
                                                          have q59 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl) (Classical.byContradiction q58)
                                                          have q63 := @Iff.mp _ (Tropic.Good q6 true true q24) (Tropic.Op.leSub q6 x q23) l
                                                          have q64 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q6 q27 13 q24 19 rfl rfl) q63
                                                          have q65 := @Iff.mp _ (Tropic.Good q6 true true q26) (Tropic.Op.leSub q6 q23 q25) (@And.right _ _ k)
                                                          have q66 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q6 q27 15 q26 19 rfl rfl) q65
                                                          have q69 := fun (q67 : ¬Tropic.Good q6 true false q21) => @Iff.mp (1 < q14) _ (Tropic.Op.ltNot q6 q9 q14) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _
                                                            (@Tropic.Op.leSub q6 q14 q9) (@Tropic.Step.sign_cover q6 q21 q67))
                                                          have q70 := Tropic.Lin.ofGood _ _ _ q22 _ _ _ (Tropic.spot_intro q6 q27 4 q21 19 rfl rfl) (Classical.byContradiction q69)
                                                          have q71 := Tropic.Lin.plus q6 q27 true q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) q66 (Tropic.Pack.spot (Nat.pow 19 4)) q70
                                                          have q72 := Tropic.Lin.plus q6 q27 true q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) q64 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15)))
                                                            (Tropic.Pack.spot (Nat.pow 19 4))) q71
                                                          have q83 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 7 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                            (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q6 q45 _ q11 q46)
                                                          have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q27 7 q8 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                            (@gaps_d q2))) q12 _ q83 (@Tropic.checked q6 q27 _ 19 rfl rfl)
                                                          have q85 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                          have q86 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q16 q9) (@Iff.refl _) (And.left (And.right q85))
                                                          have q87 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl)
                                                          have q88 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q87) _ (@Tropic.Mag.plus q6 q27 q45 _ (@Tropic.Mag.marked q6 q27 q45 q16 _ (@Tropic.spot_intro q6 q27 9 _ 19 rfl rfl)
                                                            (@Tropic.Mag.rightMark q6 q45 q44 q16 (Tropic.Mag.rootMark q6 q45))) _ (@Tropic.Mag.weak q6 q27 q45 q31 q16 _ (Tropic.spot_intro q6 q27 8 q16 19 rfl rfl) _ _
                                                            (@Tropic.spot_intro q6 q27 9 _ 19 rfl rfl) (@Tropic.Step.cost_lb q6 q16) (@Tropic.Step.cmp_z q6 q11 q16 q9 q86) (Tropic.Mag.twoMark q6 q45)))
                                                          have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q27 8 q16 19 rfl rfl) q86 q12 _ q88
                                                            (@Tropic.checked q6 q27 _ 19 rfl rfl)
                                                          have q91 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q27 11 _ 19 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q47)
                                                          have q92 := @Iff.mp _ (¬Tropic.Cmp q6 q16 q13 q9) (@Iff.refl _) (@And.right _ _ (And.right q85))
                                                          have q93 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q6 q27 10 q13 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 11 _ 19 rfl rfl) (Tropic.Step.cost_lb q6 q13)
                                                            (Tropic.Step.cmp_z _ _ _ _ q92) (Tropic.Mag.twoMark q6 q45)
                                                          have q94 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q45 _ q87) _ (Tropic.Mag.plus _ _ _ _ q91 _ q93)
                                                          have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q27 10 q13 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                            (And.right q85))) q12 _ q94 (@Tropic.checked q6 q27 _ 19 rfl rfl)
                                                          have q105 := Tropic.Lin.ofZero _ _ true q21 _ (@Tropic.Lin.rzNeg q6 q27 _ (@Tropic.Lin.radd q6 q27 q21 _ (Tropic.spot_intro q6 q27 4 q21 19 rfl rfl) q9 _
                                                            (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl) q14 _ (Tropic.spot_intro q6 q27 3 q14 19 rfl rfl) (@Tropic.Op.subRow q6 q14 q9)))
                                                          have q106 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl) (Classical.byContradiction q58)
                                                          have q111 := fun (q109 : Tropic.Good q6 true true q21) => @Iff.mp (1 < q14) _ (Tropic.Op.ltNot q6 q9 q14) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _
                                                            (@Tropic.Op.leSub q6 q14 q9) q109)
                                                          have q113 := fun (q104 : ¬Tropic.Promo q6 true q21 q14) => have q107 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q27 3 q14 19 rfl rfl) q104 :);
                                                            have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 0)) q106 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q107 :);
                                                            (Tropic.Lin.finish q6 q27 true q21 true (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q6 q27 4 q21 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                               (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Lin.plus _ _ _ _ _ q105 _ q108) 0 (@Tropic.checked q6 q27 _ 19 rfl rfl) q111 :)
                                                          have q114 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q113)
                                                          have q118 := fun (q115 : Tropic.Good q6 false false q21) => have q116 := (@Iff.mpr _ (Tropic.Good q6 true true q21) (Tropic.Op.leSub q6 q14 q9)
                                                            (Tropic.Step.of_zero _ _ true q115) :); (@Iff.mp (1 < q14) _ (Tropic.Op.ltNot q6 q9 q14) (And.left (gaps_floorWide q2)) q116 :)
                                                          have q119 := Tropic.Mag.weak _ _ _ q31 _ _ (Tropic.spot_intro q6 q27 4 q21 19 rfl rfl) _ _ (Tropic.spot_intro q6 q27 3 q14 19 rfl rfl) q114 q118 (Tropic.Mag.twoMark q6 q17)
                                                          have q121 := Tropic.checked q6 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2))
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))
                                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) 19 rfl rfl
                                                          have q123 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q87) _ (@Tropic.Mag.plus q6 q27 q17 _ (@Tropic.Mag.marked q6 q27 q17 q15 _
                                                            (@Tropic.spot_intro q6 q27 6 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 q17 _ q15 (Tropic.Mag.leftMark _ _ _ _ q18))) _ (@Tropic.Mag.weak q6 q27 q17 q31 q15 _
                                                            (Tropic.spot_intro q6 q27 5 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 6 _ 19 rfl rfl) (@Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q42)
                                                            (Tropic.Mag.twoMark q6 q17)))
                                                          have q124 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q27 5 q15 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                            (@And.right _ _ (gaps_floorWide q2)))) q12 _ q123 (@Tropic.checked q6 q27 _ 19 rfl rfl)
                                                          have q125 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 7 q8 19 rfl rfl) _ _ (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl) (@And.right _ _ (@Settings.on_r q3))
                                                            (Tropic.Step.cmp_z _ _ _ _ q10) (@Tropic.Mag.rightMark q6 q17 _ q11 q18)
                                                          have q126 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q27 7 q8 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _
                                                            (@gaps_d q2))) q12 _ q125 (@Tropic.checked q6 q27 _ 19 rfl rfl)
                                                          have q128 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q87) _ (@Tropic.Mag.plus q6 q27 q17 _ (@Tropic.Mag.marked q6 q27 q17 q16 _
                                                            (@Tropic.spot_intro q6 q27 9 _ 19 rfl rfl) (@Tropic.Mag.rightMark q6 q17 _ q16 (Tropic.Mag.rootMark q6 q17))) _ (@Tropic.Mag.weak q6 q27 q17 q31 q16 _
                                                            (Tropic.spot_intro q6 q27 8 q16 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 9 _ 19 rfl rfl) (@Tropic.Step.cost_lb q6 q16) (@Tropic.Step.cmp_z q6 q11 q16 q9 q86)
                                                            (Tropic.Mag.twoMark q6 q17)))
                                                          have q129 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q27 8 q16 19 rfl rfl) q86 q12 _ q128
                                                            (@Tropic.checked q6 q27 _ 19 rfl rfl)
                                                          have q130 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q17 _ q87) _ (@Tropic.Mag.plus q6 q27 q17 _ (@Tropic.Mag.marked q6 q27 q17 q13 _
                                                            (@Tropic.spot_intro q6 q27 11 _ 19 rfl rfl) (@Tropic.Mag.leftMark q6 q17 q13 q14 q19)) _ (@Tropic.Mag.weak q6 q27 q17 q31 q13 _ (Tropic.spot_intro q6 q27 10 q13 19 rfl rfl) _ _
                                                            (@Tropic.spot_intro q6 q27 11 _ 19 rfl rfl) (Tropic.Step.cost_lb q6 q13) (Tropic.Step.cmp_z _ _ _ _ q92) (Tropic.Mag.twoMark q6 q17)))
                                                          have q131 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q27 10 q13 19 rfl rfl) q92 q12 _ q130
                                                            (@Tropic.checked q6 q27 _ 19 rfl rfl)
                                                          have q133 := fun (q1 : ¬Scale.Mod q4 x) => have q38 := (fun (q36 : Tropic.Cmp q6 q31 x q9) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q6 q27 q13 q13 q9 _
                                                            (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl) x _ (Tropic.spot_intro q6 q27 1 x 19 rfl rfl) q1 q12 _ (@Tropic.Mag.weak q6 q27 q13 q31 x _
                                                            (Tropic.spot_intro q6 q27 1 x 19 rfl rfl) q9 _ (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl) q36 (@Tropic.Step.cmp_z q6 q13 x q9 q1) (@Tropic.Mag.twoMark q6 q13))
                                                            (@Tropic.checked q6 q27 _ 19 rfl rfl)) :); have q39 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl) q38 :);
                                                            have q40 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false x _ q35) (Tropic.Pack.spot (Nat.pow 19 0)) q39 :); have q97 := (fun (q41 : Tropic.Cmp q6 q31 x q22) =>
                                                            have q51 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q27 1 x 19 rfl rfl) _ _ (Tropic.spot_intro q6 q27 12 q22 19 rfl rfl) q41 (Tropic.Step.cmp_z q6 q13 x q9 q1)
                                                            (Tropic.Mag.twoMark q6 q45) :); have q76 := (fun (q73 : Tropic.Good q6 true false q22) => have q74 := (Tropic.Step.sign_zero _ _ q73 (@Iff.mp _ _ (@Tropic.Op.leSub q6 q14 x)
                                                            (@And.left _ _ h)) :); (Tropic.Step.cmp_link _ _ _ _ q41 (Tropic.Step.cmp_z q6 q13 x q9 q1) q74 :) :); have q78 := (fun (q52 : ¬Tropic.Cmp q6 q31 q22 q25) =>
                                                            have q60 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q6 q27 16 q25 19 rfl rfl) q52 :); have q61 := (Tropic.Lin.plus q6 q27 true q22 (Tropic.Pack.spot
                                                            (Nat.pow 19 0)) q59 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q22 _ q55) _ q61 :);
                                                            (Tropic.Lin.finish q6 q27 true q22 false (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.spot_intro q6 q27 12 q22 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))) (Tropic.Pack.swap
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))))) (Tropic.Pack.plus
                                                            (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.plus
                                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q72) 0 (@Tropic.checked q6 q27 _ 19 rfl rfl) q76 :) :);
                                                            have q79 := (Tropic.Step.cmp_link _ _ _ _ q41 (Tropic.Step.cmp_z q6 q13 x q9 q1) :); have q80 := (Tropic.Mag.weak q6 q27 q45 q31 q22 (Tropic.Pack.spot (Nat.pow 19 12))
                                                            (Tropic.spot_intro q6 q27 12 q22 19 rfl rfl) q25 (Tropic.Pack.spot (Nat.pow 19 16)) (Tropic.spot_intro q6 q27 16 q25 19 rfl rfl) (Classical.byContradiction q78) q79
                                                            (Tropic.Mag.twoMark q6 q45) :); have q81 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q6 q27 q45 _ (@Tropic.Mag.weak q6 q27 q45 q31 q15 _
                                                            (Tropic.spot_intro q6 q27 5 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q6 q27 6 _ 19 rfl rfl) (@Tropic.Step.cost_lb q6 q15) (Tropic.Step.cmp_z _ _ _ _ q42)
                                                            (@Tropic.Mag.twoMark q6 q45)) 2) _ (Tropic.Mag.plus _ _ _ _ q51 _ q80) :); have q82 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl) _ _
                                                            (Tropic.spot_intro q6 q27 1 x 19 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q50 _ q81) (@Tropic.checked q6 q27 _ 19 rfl rfl) :); have q90 := (Tropic.Mag.joinOut _ _ _ _
                                                            (Tropic.Mag.joinOut _ _ _ _ q82 q84) q89 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q90 q95) :) :); have q98 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                            (Tropic.spot_intro q6 q27 12 q22 19 rfl rfl) q97 :); have q102 := (fun (q33 : ¬Tropic.Cmp q6 q31 x q21) => have q99 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                                                            (Tropic.spot_intro q6 q27 4 q21 19 rfl rfl) q33 :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) q98 (Tropic.Pack.spot
                                                            (Nat.pow 19 4)) q99 :); (Tropic.Lin.finish q6 q27 false x false (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q6 q27 1 x 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))
                                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))))
                                                            (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.spot (Nat.pow 19 4))))
                                                            (Tropic.Lin.plus _ _ _ _ _ q40 _ q100) 0 (@Tropic.checked q6 q27 _ 19 rfl rfl) (Tropic.Step.cmp_z q6 q13 x q9 q1) :) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _
                                                            (Tropic.spot_intro q6 q27 1 x 19 rfl rfl) _ _ (Tropic.spot_intro q6 q27 4 q21 19 rfl rfl) (Classical.byContradiction q102) (Tropic.Step.cmp_z q6 q13 x q9 q1)
                                                            (Tropic.Mag.twoMark q6 q17) :); have q120 := (Tropic.Mag.plus _ _ _ _ q32 _ (Tropic.Mag.plus _ _ _ _ q103 _ q119) :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                            (Tropic.spot_intro q6 q27 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q6 q27 1 x 19 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q29 _ q120) q121 :);
                                                            have q127 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q122 q124) q126 :); have q132 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q127 q129) q131 :);
                                                            (Tropic.Mag.finish _ _ q132 :)
                                                          exact Classical.byContradiction q133)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                      let q2 := z.toParams
                                                                                                      let q3 := q2.toSettings
                                                                                                      let q4 := q3.G
                                                                                                      let q5 := Scale.v (Params.d q2)
                                                                                                      have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                      let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                                      let q8 := q3.bar
                                                                                                      let q9 := Tropic.Step.one q7
                                                                                                      have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.u) q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                                      have q11 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q8 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                                                      let q12 := Scale.v q4
                                                                                                      have q13 := Tropic.spot_intro q7 ({ base := 9, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q5⁻¹) fun h =>
                                                                                                        q5) }) 0 q9 9 rfl rfl
                                                                                                      have q14 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.ofOne _ _ _ q13)
                                                                                                      have q15 := @Iff.mp _ (¬Tropic.Cmp q7 (floorWide q2) q5 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                                                                      have q16 := Tropic.spot_intro q7 ({ base := 9, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q5⁻¹) fun h =>
                                                                                                        q5) }) 2 q5 9 rfl rfl
                                                                                                      have q17 := Tropic.spot_intro q7 ({ base := 9, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q5⁻¹) fun h => q5) }) 1
                                                                                                        (q5⁻¹) 9 rfl rfl
                                                                                                      have q18 := Tropic.Mag.ofInv _ _ _ _ q16 _ _ q17 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q5⁻¹)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                                                                      have q19 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q18)
                                                                                                      have q20 := Tropic.Mag.strong _ _ q12 _ _ _ q13 _ _ q16 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_d q2))) q11
                                                                                                      have q21 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q14 2) _ (Tropic.Mag.plus _ _ _ _ q19 _ q20)
                                                                                                      have q22 := Tropic.checked q7 ({ base := 9, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q5⁻¹) fun h => q5) })
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))
                                                                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                        (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap
                                                                                                        (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
                                                                                                      have q24 := fun (q1 : ¬Scale.Mod q4 q5⁻¹) => have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q17 q1 q11 _ q21 q22 :);
                                                                                                        (Tropic.Mag.finish _ _ q23 :)
                                                                                                      exact Classical.byContradiction q24)),
      Scale.res_mul (by (set_option backward.isDefEq.respectTransparency false in
                         let q2 := z.toParams
                         let q3 := q2.toSettings
                         let q4 := q3.G
                         let q5 := clamp z m
                         have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                         let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                         let q8 := q3.bar
                         let q9 := Tropic.Step.one q7
                         have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.u) q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                         let q11 := Scale.v q3.r
                         have q12 := Tropic.Step.cmp_link q7 q11 q8 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                         let q13 := floorWide q2
                         let q14 := Scale.v (Params.d q2)
                         let q15 := Scale.v q3.h
                         have q16 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q13) q14) q11) q15)
                         have q17 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q16)
                         have q18 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q17)
                         let q19 := Tropic.Op.sub q7 q13 q9
                         let q20 := Tropic.Op.sub q7 q13 x
                         let q21 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 7 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q5) (Tropic.fork q7 2 (fun h => Tropic.Step.cost q7 q13) fun h =>
                                                            q13)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q19) fun h => q14) (Tropic.fork q7 6 (fun h => Tropic.Step.cost q7 q14) fun h => q8))) (Tropic.fork q7 11 (Tropic.fork q7 9
                           (Tropic.fork q7 8 (fun h => q15) fun h => Tropic.Step.cost q7 q15) (Tropic.fork q7 10 (fun h => Scale.v q4) fun h => Tropic.Step.cost q7 (Scale.v q4))) (Tropic.fork q7 13 (Tropic.fork q7 12 (fun h => q20) fun h =>
                           x) (Tropic.fork q7 14 (fun h => Tropic.Op.sub q7 x q5) (Tropic.fork q7 15 (fun h => Tropic.Op.sub q7 q5 (q14 ^ 2)) fun h => q14 ^ 2)))) }
                         have q22 := Tropic.spot_intro q7 q21 2 (Tropic.Step.cost q7 q13) 19 rfl rfl
                         have q23 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ (@Tropic.spot_intro q7 _ 0 q9 19 rfl rfl))) _ (Tropic.Mag.marked _ _ _ _ _ q22 q18)
                         have q24 := @Iff.mp _ (¬Tropic.Cmp q7 (slotCap q2) q13 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                         let q25 := Tropic.Step.two q7
                         have q26 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q13) q14) q11) q15)
                         have q27 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q7 q21 3 q13 19 rfl rfl) _ _ q22 (Tropic.Step.cost_lb q7 q13) (Tropic.Step.cmp_z _ _ _ _ q24) q26
                         have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q21 12 q20 19 rfl rfl) _ _ (Tropic.spot_intro q7 q21 13 x 19 rfl rfl) _ _ (Tropic.spot_intro q7 q21 3 q13 19 rfl rfl) (Tropic.Op.subRow q7 q13 x)
                         have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 14 _ 19 rfl rfl) q5 _ (Tropic.spot_intro q7 q21 1 q5 19 rfl rfl) x _ (Tropic.spot_intro q7 q21 13 x 19 rfl rfl)
                           (@Tropic.Op.subRow q7 x q5)) _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q19 _ (Tropic.spot_intro q7 q21 4 q19 19 rfl rfl) q9 _ (@Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) q13 _
                           (Tropic.spot_intro q7 q21 3 q13 19 rfl rfl) (@Tropic.Op.subRow q7 q13 q9)))
                         have q31 := Tropic.Lin.ofZero _ _ false q5 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q30)
                         have q38 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.u) q14 q9) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                         have q39 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q7 q21 5 q14 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 16 _ 19 rfl rfl) _ rfl (Tropic.Step.cmp_z _ _ _ _ q38)
                         have q40 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q14) q11) q15) _ q39
                         have q41 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q14) q11) q15)
                         have q42 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q41)
                         have q43 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q21 6 _ 19 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q42)
                         have q44 := Tropic.Mag.plus _ _ _ _ q40 _ (Tropic.Mag.times _ _ _ _ q43 2)
                         have q45 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ (@Tropic.Mag.ofOne q7 q21 _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl))) _ q44
                         have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 15 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 16 _ 19 rfl rfl) q5 _ (Tropic.spot_intro q7 q21 1 q5 19 rfl rfl)
                           (@Tropic.Op.subRow q7 q5 _)) _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q19 _ (Tropic.spot_intro q7 q21 4 q19 19 rfl rfl) q9 _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) q13 _
                           (Tropic.spot_intro q7 q21 3 q13 19 rfl rfl) (@Tropic.Op.subRow q7 q13 q9)))
                         have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q7 q21 _ q29 _ (@Tropic.Lin.radd q7 q21 _ _ (@Tropic.spot_intro q7 q21 14 _ 19 rfl rfl) q5 _ (Tropic.spot_intro q7 q21 1 q5 19 rfl rfl) x _
                           (Tropic.spot_intro q7 q21 13 x 19 rfl rfl) (@Tropic.Op.subRow q7 x q5))) _ q47
                         have q51 := fun (q49 : ¬Tropic.Good q7 true false q9) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q49)
                         have q52 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) (Classical.byContradiction q51)
                         have q58 := fun (q56 : ¬Tropic.Good q7 true false q19) => @Iff.mp (1 < q13) _ (Tropic.Op.ltNot q7 q9 q13) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q13 q9)
                           (@Tropic.Step.sign_cover q7 q19 q56))
                         have q59 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q7 q21 4 q19 19 rfl rfl) (Classical.byContradiction q58)
                         have q60 := Tropic.spot_intro q7 q21 15 (Tropic.Op.sub q7 q5 (q14 ^ 2)) 19 rfl rfl
                         have q61 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q5 (q14 ^ 2))) (@Tropic.Op.leSub q7 q5 _) (@And.right _ _ k)
                         have q62 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q60 q61) (Tropic.Pack.spot (Nat.pow 19 4)) q59
                         have q63 := Tropic.spot_intro q7 q21 14 (Tropic.Op.sub q7 x q5) 19 rfl rfl
                         have q64 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 x q5)) (Tropic.Op.leSub q7 x q5) l
                         have q65 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q63 q64) _ q62
                         have q73 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Tropic.Mag.join q7 (Scale.v q4) q14) q11) q15)
                         have q78 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q21 7 q8 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q12 _
                           (@Tropic.Mag.weak q7 q21 _ q11 q8 _ (Tropic.spot_intro q7 q21 7 q8 19 rfl rfl) q9 _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                           (@Tropic.Mag.rightMark q7 _ _ q11 (Tropic.Mag.leftMark _ _ _ _ q41))) (@Tropic.checked q7 q21 _ 19 rfl rfl)
                         have q79 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                         have q80 := @Iff.mp _ (¬Tropic.Cmp q7 q11 q15 q9) (@Iff.refl _) (And.left (And.right q79))
                         have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ (@Tropic.Mag.ofOne q7 q21 _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl))) _ (@Tropic.Mag.plus q7 q21 _ _ (@Tropic.Mag.marked q7 q21 _ q15 _
                           (@Tropic.spot_intro q7 q21 9 _ 19 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q15 q41)) _ (@Tropic.Mag.weak q7 q21 _ q25 q15 _ (Tropic.spot_intro q7 q21 8 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 9 _ 19 rfl rfl)
                           (@Tropic.Step.cost_lb q7 q15) (@Tropic.Step.cmp_z q7 q11 q15 q9 q80) q73))
                         have q82 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q21 8 q15 19 rfl rfl) q80 q12 _ q81 (@Tropic.checked q7 q21 _ 19 rfl rfl)
                         have q84 := Tropic.Mag.weak _ _ _ q25 _ _ (@Tropic.spot_intro q7 q21 10 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 11 _ 19 rfl rfl) (@Tropic.Step.cost_lb q7 _) (@Tropic.Step.cmp_z q7 q15 _ q9 (@Iff.mp _ _
                           (@Iff.refl _) (@And.right _ _ (And.right q79)))) q73
                         have q85 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q21 _ _ _ (@Tropic.spot_intro q7 q21 11 _ 19 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ q14 q42)) _ q84
                         have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ (@Tropic.Mag.ofOne q7 q21 _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl))) _ q85
                         have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 10 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q79))) q12 _ q86
                           (@Tropic.checked q7 q21 _ 19 rfl rfl)
                         have q103 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q7 q21 _ (@Tropic.Lin.radd q7 q21 q19 _ (Tropic.spot_intro q7 q21 4 q19 19 rfl rfl) q9 _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) q13 _
                           (Tropic.spot_intro q7 q21 3 q13 19 rfl rfl) (@Tropic.Op.subRow q7 q13 q9)))
                         have q104 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) (Classical.byContradiction q51)
                         have q109 := fun (q107 : Tropic.Good q7 true true q19) => @Iff.mp (1 < q13) _ (Tropic.Op.ltNot q7 q9 q13) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q13 q9) q107)
                         have q111 := fun (q102 : ¬Tropic.Promo q7 true q19 q13) => have q105 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q21 3 q13 19 rfl rfl) q102 :); have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                           (Nat.pow 19 0)) q104 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q105 :);
                           (Tropic.Lin.finish q7 q21 true q19 true (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.spot_intro q7 q21 4 q19 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                              (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                              (Nat.pow 19 3))))) (Tropic.Lin.plus _ _ _ _ _ q103 _ q106) 0 (@Tropic.checked q7 q21 _ 19 rfl rfl) q109 :)
                         have q112 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q111)
                         have q116 := fun (q113 : Tropic.Good q7 false false q19) => have q114 := (@Iff.mpr _ (Tropic.Good q7 true true q19) (Tropic.Op.leSub q7 q13 q9) (Tropic.Step.of_zero _ _ true q113) :);
                           (@Iff.mp (1 < q13) _ (Tropic.Op.ltNot q7 q9 q13) (And.left (gaps_floorWide q2)) q114 :)
                         have q117 := Tropic.Mag.weak _ _ _ q25 _ _ (Tropic.spot_intro q7 q21 4 q19 19 rfl rfl) _ _ (Tropic.spot_intro q7 q21 3 q13 19 rfl rfl) q112 q116 q26
                         have q119 := Tropic.checked q7 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 19 4)))))))) 19 rfl rfl
                         have q121 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ (@Tropic.Mag.ofOne q7 q21 _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl))) _ (@Tropic.Mag.plus q7 q21 _ _ (@Tropic.Mag.marked q7 q21 _ q14 _
                           (@Tropic.spot_intro q7 q21 6 _ 19 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q14 q17)) _ (@Tropic.Mag.weak q7 q21 _ q25 q14 _ (Tropic.spot_intro q7 q21 5 q14 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 6 _ 19 rfl rfl)
                           (@Tropic.Step.cost_lb q7 q14) (Tropic.Step.cmp_z _ _ _ _ q38) q26))
                         have q122 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q21 5 q14 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _
                           (gaps_floorWide q2)))) q12 _ q121 (@Tropic.checked q7 q21 _ 19 rfl rfl)
                         have q123 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q21 7 q8 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q12 _
                           (@Tropic.Mag.weak q7 q21 _ q11 q8 _ (Tropic.spot_intro q7 q21 7 q8 19 rfl rfl) q9 _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                           (@Tropic.Mag.rightMark q7 _ _ q11 (Tropic.Mag.leftMark _ _ _ _ q16))) (@Tropic.checked q7 q21 _ 19 rfl rfl)
                         have q125 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ (@Tropic.Mag.ofOne q7 q21 _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl))) _ (@Tropic.Mag.plus q7 q21 _ _ (@Tropic.Mag.marked q7 q21 _ q15 _
                           (@Tropic.spot_intro q7 q21 9 _ 19 rfl rfl) (@Tropic.Mag.rightMark q7 _ _ q15 q16)) _ (@Tropic.Mag.weak q7 q21 _ q25 q15 _ (Tropic.spot_intro q7 q21 8 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 9 _ 19 rfl rfl)
                           (@Tropic.Step.cost_lb q7 q15) (@Tropic.Step.cmp_z q7 q11 q15 q9 q80) q26))
                         have q126 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q21 8 q15 19 rfl rfl) q80 q12 _ q125 (@Tropic.checked q7 q21 _ 19 rfl rfl)
                         have q127 := Tropic.Mag.weak _ _ _ q25 _ _ (@Tropic.spot_intro q7 q21 10 _ 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 11 _ 19 rfl rfl) (@Tropic.Step.cost_lb q7 _) (@Tropic.Step.cmp_z q7 q15 _ q9 (@Iff.mp _ _
                           (@Iff.refl _) (@And.right _ _ (And.right q79)))) q26
                         have q128 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 q21 _ _ _ (@Tropic.spot_intro q7 q21 11 _ 19 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ q13 (Tropic.Mag.leftMark _ _ _ _ q17))) _ q127
                         have q129 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q21 _ _ (@Tropic.Mag.ofOne q7 q21 _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl))) _ q128
                         have q130 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 10 _ 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (And.right q79))) q12 _ q129
                           (@Tropic.checked q7 q21 _ 19 rfl rfl)
                         have q132 := fun (q1 : ¬Scale.Mod q4 q5) => have q34 := (fun (q32 : Tropic.Cmp q7 q25 q5 q9) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q7 q21 _ _ q9 _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) q5 _
                           (Tropic.spot_intro q7 q21 1 q5 19 rfl rfl) q1 q12 _ (@Tropic.Mag.weak q7 q21 _ q25 q5 _ (Tropic.spot_intro q7 q21 1 q5 19 rfl rfl) q9 _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) q32
                           (@Tropic.Step.cmp_z q7 _ q5 q9 q1) (@Tropic.Mag.twoMark q7 _)) (@Tropic.checked q7 q21 _ 19 rfl rfl)) :); have q35 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) q34 :);
                           have q36 := (Tropic.Lin.plus _ _ _ _ _ q31 (Tropic.Pack.spot (Nat.pow 19 0)) q35 :); have q89 := (fun (q37 : Tropic.Cmp q7 q25 q5 q20) => have q69 := (fun (q66 : Tropic.Good q7 true false q20) =>
                           have q67 := (Tropic.Step.sign_zero _ _ q66 (@Iff.mp _ _ (@Tropic.Op.leSub q7 q13 x) (@And.left _ _ h)) :); (Tropic.Step.cmp_link _ _ _ _ q37 (@Tropic.Step.cmp_z q7 _ q5 q9 q1) q67 :) :); have q71 := (fun
                           (q46 : ¬Tropic.Cmp q7 q25 q20 (q14 ^ 2)) => have q53 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q7 q21 16 _ 19 rfl rfl) q46 :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                           (Nat.pow 19 0)) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))) q53 :); have q55 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q48) _ q54 :); (Tropic.Lin.finish q7 q21 true q20 false
                           (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.spot_intro q7 q21 12 q20 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 1)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 15)) (Tropic.Pack.spot (Nat.pow 19 16))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 19 3))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14)))
                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Lin.plus _ _ _ _ _ q55 _ q65) 0 (@Tropic.checked q7 q21 _ 19 rfl rfl) q69 :) :);
                           have q72 := (Tropic.Step.cmp_link _ _ _ _ q37 (@Tropic.Step.cmp_z q7 _ q5 q9 q1) :); have q74 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 12 q20 19 rfl rfl) _ _ (Tropic.spot_intro q7 q21 16
                           (q14 ^ 2) 19 rfl rfl) (Classical.byContradiction q71) q72 q73 :); have q75 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q7 q21 _ q25 q5 _ (Tropic.spot_intro q7 q21 1 q5 19 rfl rfl) q20 _
                           (Tropic.spot_intro q7 q21 12 q20 19 rfl rfl) q37 (@Tropic.Step.cmp_z q7 _ q5 q9 q1) (@Tropic.Mag.twoMark q7 _)) _ q74 :); have q76 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q7 q21 _ _
                           (@Tropic.Mag.weak q7 q21 _ q25 q14 _ (Tropic.spot_intro q7 q21 5 q14 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q21 6 _ 19 rfl rfl) (@Tropic.Step.cost_lb q7 q14) (Tropic.Step.cmp_z _ _ _ _ q38)
                           (@Tropic.Mag.twoMark q7 _)) 2) _ q75 :); have q77 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q5 19 rfl rfl) q1 q12 _
                           (Tropic.Mag.plus _ _ _ _ q45 _ q76) (@Tropic.checked q7 q21 _ 19 rfl rfl) :); have q83 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q77 q78) q82 :); (Tropic.Mag.finish _ _
                           (Tropic.Mag.joinOut _ _ _ _ q83 q87) :) :); have q90 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q7 q21 12 q20 19 rfl rfl) q89 :); have q95 := (fun (q91 : Tropic.Cmp q7 q25 q5
                           (Tropic.Op.sub q7 x q5)) => have q92 := (Tropic.Mag.strong _ _ (Scale.v q4) _ _ _ q63 _ _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) (@Tropic.Step.cmp_link q7 q25 q5 _ q91
                           (@Tropic.Step.cmp_z q7 _ q5 q9 q1)) :); have q93 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q21 1 q5 19 rfl rfl) _ _ q63 q91 (Tropic.Step.cmp_z q7 (Scale.v q4) q5 q9 q1) (Tropic.Mag.twoMark q7
                           (Scale.v q4)) :); have q94 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q21 1 q5 19 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q92 _ q93)
                           (@Tropic.checked q7 q21 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q94 :) :); have q100 := (fun (q28 : ¬Tropic.Cmp q7 q25 q5 q19) => have q96 := (Tropic.Lin.ofSmall _ _ false _ false _ _
                           (Tropic.spot_intro q7 q21 4 q19 19 rfl rfl) q28 :); have q97 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q63 q95) (Tropic.Pack.spot
                           (Nat.pow 19 4)) q96 :); have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) q90 _ q97 :); (Tropic.Lin.finish q7 q21 false q5 false (Tropic.Pack.spot (Nat.pow 19 1))
                           (Tropic.spot_intro q7 q21 1 q5 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 13)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 19 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))))))
                           (Tropic.Pack.spot (Nat.pow 19 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) (Tropic.Pack.spot
                           (Nat.pow 19 4))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q98) 0 (@Tropic.checked q7 q21 _ 19 rfl rfl) (Tropic.Step.cmp_z q7 (Scale.v q4) q5 q9 q1) :) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _
                           (Tropic.spot_intro q7 q21 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro q7 q21 4 q19 19 rfl rfl) (Classical.byContradiction q100) (Tropic.Step.cmp_z q7 (Scale.v q4) q5 q9 q1) q26 :);
                           have q118 := (Tropic.Mag.plus _ _ _ _ q27 _ (Tropic.Mag.plus _ _ _ _ q101 _ q117) :); have q120 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q21 0 q9 19 rfl rfl) _ _
                           (Tropic.spot_intro q7 q21 1 q5 19 rfl rfl) q1 q12 _ (Tropic.Mag.plus _ _ _ _ q23 _ q118) q119 :); have q124 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q120 q122) q123 :);
                           have q131 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q124 q126) q130 :); (Tropic.Mag.finish _ _ q131 :)
                         exact Classical.byContradiction q132)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := z.toParams
                                                                     let q3 := q2.toSettings
                                                                     let q4 := q3.G
                                                                     let q5 := Scale.v (Params.d q2)
                                                                     have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                     let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                     let q8 := q3.bar
                                                                     let q9 := Tropic.Step.one q7
                                                                     have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.u) q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                     have q11 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q8 q9 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                     let q12 := Scale.v q4
                                                                     have q13 := Tropic.spot_intro q7 ({ base := 9, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q5⁻¹) fun h => q5) }) 0 q9 9 rfl rfl
                                                                     have q14 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.ofOne _ _ _ q13)
                                                                     have q15 := @Iff.mp _ (¬Tropic.Cmp q7 (floorWide q2) q5 q9) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                                     have q16 := Tropic.spot_intro q7 ({ base := 9, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q5⁻¹) fun h => q5) }) 2 q5 9 rfl rfl
                                                                     have q17 := Tropic.spot_intro q7 ({ base := 9, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q5⁻¹) fun h => q5) }) 1 (q5⁻¹) 9 rfl rfl
                                                                     have q18 := Tropic.Mag.ofInv _ _ _ _ q16 _ _ q17 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q5⁻¹)) (Tropic.Step.cmp_z _ _ _ _ q15)
                                                                     have q19 := Tropic.Mag.ofUnit _ _ q12 _ (Tropic.Mag.negUnit _ _ _ q18)
                                                                     have q20 := Tropic.Mag.strong _ _ q12 _ _ _ q13 _ _ q16 (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_d q2))) q11
                                                                     have q21 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q14 2) _ (Tropic.Mag.plus _ _ _ _ q19 _ q20)
                                                                     have q22 := Tropic.checked q7 ({ base := 9, env := Tropic.fork q7 0 (fun h => q9) (Tropic.fork q7 1 (fun h => q5⁻¹) fun h => q5) }) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2)
                                                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
                                                                     have q24 := fun (q1 : ¬Scale.Mod q4 q5⁻¹) => have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q17 q1 q11 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                                                                     exact Classical.byContradiction q24)),show z.G.res x = z.G.res (clamp z m) by 
                                                                                (set_option backward.isDefEq.respectTransparency false in
                                                                                 let q2 := z.toParams
                                                                                 let q3 := q2.toSettings
                                                                                 let q4 := q3.G
                                                                                 let q5 := Scale.res q4 x
                                                                                 let q6 := clamp z m
                                                                                 let q7 := Scale.res q4 q6
                                                                                 have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                 let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                                                                                 let q11 := Tropic.Step.two q10
                                                                                 let q12 := Scale.R.val q5
                                                                                 let q13 := Tropic.Op.sub q10 x q6
                                                                                 let q14 := x - q12
                                                                                 let q15 := floorWide q2
                                                                                 let q16 := Tropic.Op.sub q10 q15 x
                                                                                 let q17 := Tropic.Step.one q10
                                                                                 let q18 := Tropic.Op.sub q10 q15 q17
                                                                                 let q19 := Scale.R.val q7
                                                                                 let q20 := q6 - q19
                                                                                 let q21 := Tropic.Op.sub q10 q12 q19
                                                                                 let q22 := Scale.v (Params.d q2)
                                                                                 let q23 := q3.bar
                                                                                 let q24 := Scale.v q3.h
                                                                                 let q25 := Scale.v q4
                                                                                 let q26 := q22 ^ 2
                                                                                 let q27 := Tropic.Op.sub q10 x q26
                                                                                 let q28 : (Tropic.Basis q10) := { base := 17, env := Tropic.fork q10 10 (Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q13) fun h => q6)
                                                                                                                     (Tropic.fork q10 2 (fun h => x) (Tropic.fork q10 3 (fun h => q14) fun h => q12))) (Tropic.fork q10 7 (Tropic.fork q10 5
                                                                                                                     (fun h => q16) (Tropic.fork q10 6 (fun h => q15) fun h => q18)) (Tropic.fork q10 8 (fun h => q17) (Tropic.fork q10 9
                                                                                                                     (fun h => q20) fun h => q21)))) (Tropic.fork q10 15 (Tropic.fork q10 12 (Tropic.fork q10 11 (fun h => q19) fun h =>
                                                                                   Tropic.Step.cost q10 q15) (Tropic.fork q10 13 (fun h => q22) (Tropic.fork q10 14 (fun h => Tropic.Step.cost q10 q22) fun h => q23))) (Tropic.fork q10 18
                                                                                   (Tropic.fork q10 16 (fun h => q24) (Tropic.fork q10 17 (fun h => Tropic.Step.cost q10 q24) fun h => q25)) (Tropic.fork q10 19 (fun h =>
                                                                                   Tropic.Step.cost q10 q25) (Tropic.fork q10 20 (fun h => q26) fun h => q27)))) }
                                                                                 have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q28 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 1 q6 17 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q10 q28 2 x 17 rfl rfl) (Tropic.Op.subRow q10 x q6)
                                                                                 have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q28 3 q14 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 4 q12 17 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q10 q28 2 x 17 rfl rfl) (Tropic.Op.subRow q10 x q12)
                                                                                 have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q29) _ q30
                                                                                 have q37 := @Iff.mp _ (Tropic.Good q10 true true q13) (Tropic.Op.leSub q10 x q6) l
                                                                                 have q38 := Tropic.Lin.ofGood _ _ _ x _ _ _ (Tropic.spot_intro q10 q28 0 q13 17 rfl rfl) q37
                                                                                 have q43 := @Iff.mp _ (Tropic.Good q10 true true q16) (Tropic.Op.leSub q10 q15 x) (@And.left _ _ h)
                                                                                 have q44 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q10 q28 5 q16 17 rfl rfl) q43
                                                                                 have q48 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q10 q28 _ (@Tropic.Lin.radd q10 q28 q18 _ (Tropic.spot_intro q10 q28 7 q18 17 rfl rfl) q17 _
                                                                                   (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) q15 _ (Tropic.spot_intro q10 q28 6 q15 17 rfl rfl) (@Tropic.Op.subRow q10 q15 q17)))
                                                                                 have q51 := fun (q49 : ¬Tropic.Good q10 true false q17) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q49)
                                                                                 have q52 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) (Classical.byContradiction q51)
                                                                                 have q57 := fun (q55 : Tropic.Good q10 true true q18) => @Iff.mp (1 < q15) _ (Tropic.Op.ltNot q10 q17 q15) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _
                                                                                   (@Tropic.Op.leSub q10 q15 q17) q55)
                                                                                 have q59 := fun (q47 : ¬Tropic.Promo q10 true q18 q15) => have q53 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q28 6 q15 17 rfl rfl) q47 :);
                                                                                   have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 8)) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q53 :);
                                                                                   (Tropic.Lin.finish q10 q28 true q18 true (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.spot_intro q10 q28 7 q18 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                      (Nat.pow 17 6))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))
                                                                                      (Tropic.Lin.plus _ _ _ _ _ q48 _ q54) 0 (@Tropic.checked q10 q28 _ 17 rfl rfl) q57 :)
                                                                                 have q60 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q59)
                                                                                 have q62 := fun (q41 : ¬Tropic.Promo q10 true q15 x) => have q42 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q28 2 x 17 rfl rfl) q41 :);
                                                                                   have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) q42 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q44 :);
                                                                                   have q46 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q28 _ q15 _ (@Tropic.Lin.radd q10 q28 q16 _ (@Tropic.spot_intro q10 q28 5 q16 17 rfl rfl) x _
                                                                                   (Tropic.spot_intro q10 q28 2 x 17 rfl rfl) q15 _ (Tropic.spot_intro q10 q28 6 q15 17 rfl rfl) (@Tropic.Op.subRow q10 q15 x))) _ q45 :);
                                                                                   (Tropic.Lin.finish q10 q28 true q15 true (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro q10 q28 6 q15 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))
                                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) q46 0
                                                                                      (@Tropic.checked q10 q28 _ 17 rfl rfl) q60 :)
                                                                                 have q63 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q62)
                                                                                 have q65 := fun (q35 : ¬Tropic.Promo q10 true x q6) => have q36 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q28 1 q6 17 rfl rfl) q35 :);
                                                                                   have q39 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) q36 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q38 :);
                                                                                   have q40 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q28 _ x _ q29) _ q39 :);
                                                                                   (Tropic.Lin.finish q10 q28 true x true (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q10 q28 2 x 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))
                                                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) q40 0
                                                                                      (@Tropic.checked q10 q28 _ 17 rfl rfl) q63 :)
                                                                                 have q66 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q65)
                                                                                 have q67 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q62)
                                                                                 have q68 := @Iff.mp _ (¬Tropic.Cmp q10 (slotCap q2) q15 q17) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                                                 have q69 := Tropic.Step.cmp_link _ q11 _ _ q67 (Tropic.Step.cmp_z _ _ _ _ q68)
                                                                                 have q74 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.rzNeg q10 q28 _ (@Tropic.Lin.radd q10 q28 q20 _ (Tropic.spot_intro q10 q28 9 q20 17 rfl rfl) q19 _
                                                                                   (@Tropic.spot_intro q10 q28 11 q19 17 rfl rfl) q6 _ (Tropic.spot_intro q10 q28 1 q6 17 rfl rfl) (@Tropic.Op.subRow q10 q6 q19)))
                                                                                 have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q28 _ (@Tropic.Lin.radd q10 q28 q21 _ (Tropic.spot_intro q10 q28 10 q21 17 rfl rfl) q19 _
                                                                                   (@Tropic.spot_intro q10 q28 11 q19 17 rfl rfl) q12 _ (Tropic.spot_intro q10 q28 4 q12 17 rfl rfl) (@Tropic.Op.subRow q10 q12 q19)) _
                                                                                   (Tropic.Lin.rzNeg _ _ _ q29)) _ q74
                                                                                 let q86 := Scale.v q3.u
                                                                                 have q87 := @Iff.mp _ (¬Tropic.Cmp q10 q86 q23 q17) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                 let q88 := Scale.v q3.r
                                                                                 have q89 := Tropic.Step.cmp_link q10 q88 q23 q17 (@And.right _ _ (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q87)
                                                                                 have q98 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzPlus q10 q28 _ (@Tropic.Lin.radd q10 q28 q16 _ (Tropic.spot_intro q10 q28 5 q16 17 rfl rfl) x _
                                                                                   (Tropic.spot_intro q10 q28 2 x 17 rfl rfl) q15 _ (Tropic.spot_intro q10 q28 6 q15 17 rfl rfl) (@Tropic.Op.subRow q10 q15 x)) _
                                                                                   (@Tropic.Lin.radd q10 q28 q27 _ (@Tropic.spot_intro q10 q28 21 q27 17 rfl rfl) q26 _ (@Tropic.spot_intro q10 q28 20 q26 17 rfl rfl) x _
                                                                                   (Tropic.spot_intro q10 q28 2 x 17 rfl rfl) (@Tropic.Op.subRow q10 x q26)))
                                                                                 have q101 := fun (q99 : ¬Tropic.Good q10 true false q15) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q59) (Tropic.Step.sign_cover _ _ q99)
                                                                                 have q102 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q10 q28 6 q15 17 rfl rfl) (Classical.byContradiction q101)
                                                                                 have q103 := Tropic.Lin.plus _ _ _ _ _ q98 (Tropic.Pack.spot (Nat.pow 17 6)) q102
                                                                                 have q105 := @Iff.mp _ (¬Tropic.Cmp q10 q86 q22 q17) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                                                                 have q106 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q10 q28 13 q22 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 20 q26 17 rfl rfl) _ rfl
                                                                                   (Tropic.Step.cmp_z _ _ _ _ q105)
                                                                                 let q107 := Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q25 q22) q88) q24
                                                                                 have q108 := Tropic.Mag.leftMark q10 q107 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q25 q22) q88) q24 (Tropic.Mag.rootMark q10 q107)
                                                                                 have q109 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q108)
                                                                                 have q110 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q28 14 _ 17 rfl rfl) q109
                                                                                 have q111 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q107 _ q106) _ (Tropic.Mag.times _ _ _ _ q110 2)
                                                                                 have q112 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q28 _ _ (@Tropic.Mag.ofOne q10 q28 _ (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl))) _ q111
                                                                                 have q114 := Tropic.Lin.ofZero _ _ false x _ (@Tropic.Lin.rzNeg q10 q28 _ (@Tropic.Lin.radd q10 q28 q16 _ (Tropic.spot_intro q10 q28 5 q16 17 rfl rfl) x _
                                                                                   (Tropic.spot_intro q10 q28 2 x 17 rfl rfl) q15 _ (Tropic.spot_intro q10 q28 6 q15 17 rfl rfl) (@Tropic.Op.subRow q10 q15 x)))
                                                                                 let q116 := Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q25 q15) q22) q88) q24
                                                                                 have q117 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q10 q116)
                                                                                 have q118 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q117)
                                                                                 have q119 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q28 12 _ 17 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q118)
                                                                                 have q120 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q28 _ _ (@Tropic.Mag.ofOne q10 q28 _ (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl))) _ q119
                                                                                 have q123 := @Iff.mp _ (¬Tropic.Cmp q10 q15 q22 q17) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                                                 have q124 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl)
                                                                                 have q125 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q116 _ q124) _ (@Tropic.Mag.plus q10 q28 q116 _ (@Tropic.Mag.marked q10 q28 q116 q22 _
                                                                                   (@Tropic.spot_intro q10 q28 14 _ 17 rfl rfl) (@Tropic.Mag.rightMark q10 q116 _ q22 (Tropic.Mag.leftMark _ _ _ _ q117))) _
                                                                                   (@Tropic.Mag.weak q10 q28 q116 q11 q22 _ (Tropic.spot_intro q10 q28 13 q22 17 rfl rfl) _ _ (@Tropic.spot_intro q10 q28 14 _ 17 rfl rfl)
                                                                                   (@Tropic.Step.cost_lb q10 q22) (Tropic.Step.cmp_z _ _ _ _ q105) (@Tropic.Mag.twoMark q10 q116)))
                                                                                 have q126 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 13 q22 17 rfl rfl) q123 q89 _ q125
                                                                                   (@Tropic.checked q10 q28 _ 17 rfl rfl)
                                                                                 have q127 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q28 15 q23 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) (@And.right _ _
                                                                                   (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q87) (@Tropic.Mag.rightMark q10 q116 _ q88 q117)
                                                                                 have q128 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 15 q23 17 rfl rfl) (@Iff.mp _ _
                                                                                   (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q89 _ q127 (@Tropic.checked q10 q28 _ 17 rfl rfl)
                                                                                 have q130 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                                 have q131 := @Iff.mp _ (¬Tropic.Cmp q10 q88 q24 q17) (@Iff.refl _) (And.left (And.right q130))
                                                                                 have q132 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q116 _ q124) _ (@Tropic.Mag.plus q10 q28 q116 _ (@Tropic.Mag.marked q10 q28 q116 q24 _
                                                                                   (@Tropic.spot_intro q10 q28 17 _ 17 rfl rfl) (@Tropic.Mag.rightMark q10 q116 _ q24 (Tropic.Mag.rootMark q10 q116))) _
                                                                                   (@Tropic.Mag.weak q10 q28 q116 q11 q24 _ (Tropic.spot_intro q10 q28 16 q24 17 rfl rfl) _ _ (@Tropic.spot_intro q10 q28 17 _ 17 rfl rfl)
                                                                                   (@Tropic.Step.cost_lb q10 q24) (@Tropic.Step.cmp_z q10 q88 q24 q17 q131) (@Tropic.Mag.twoMark q10 q116)))
                                                                                 have q133 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 16 q24 17 rfl rfl) q131 q89 _ q132
                                                                                   (@Tropic.checked q10 q28 _ 17 rfl rfl)
                                                                                 have q134 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q28 19 _ 17 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q118)
                                                                                 have q135 := @Iff.mp _ (¬Tropic.Cmp q10 q24 q25 q17) (@Iff.refl _) (@And.right _ _ (And.right q130))
                                                                                 have q136 := Tropic.spot_intro q10 q28 19 (Tropic.Step.cost q10 q25) 17 rfl rfl
                                                                                 have q137 := Tropic.Mag.weak _ _ _ q11 _ _ (Tropic.spot_intro q10 q28 18 q25 17 rfl rfl) _ _ q136 (Tropic.Step.cost_lb q10 q25)
                                                                                   (Tropic.Step.cmp_z _ _ _ _ q135) (Tropic.Mag.twoMark q10 q116)
                                                                                 have q138 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q116 _ q124) _ (Tropic.Mag.plus _ _ _ _ q134 _ q137)
                                                                                 have q139 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 18 q25 17 rfl rfl) (@Iff.mp _ _
                                                                                   (@Iff.refl _) (@And.right _ _ (And.right q130))) q89 _ q138 (@Tropic.checked q10 q28 _ 17 rfl rfl)
                                                                                 have q152 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q28 15 q23 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) (@And.right _ _
                                                                                   (@Settings.on_r q3)) (Tropic.Step.cmp_z _ _ _ _ q87) (@Tropic.Mag.rightMark q10 q107 _ q88 q108)
                                                                                 have q153 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 15 q23 17 rfl rfl) (@Iff.mp _ _
                                                                                   (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q89 _ q152 (@Tropic.checked q10 q28 _ 17 rfl rfl)
                                                                                 have q154 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q107 _ q124) _ (@Tropic.Mag.plus q10 q28 q107 _ (@Tropic.Mag.marked q10 q28 q107 q24 _
                                                                                   (@Tropic.spot_intro q10 q28 17 _ 17 rfl rfl) (@Tropic.Mag.rightMark q10 q107 _ q24 (Tropic.Mag.rootMark q10 q107))) _
                                                                                   (@Tropic.Mag.weak q10 q28 q107 q11 q24 _ (Tropic.spot_intro q10 q28 16 q24 17 rfl rfl) _ _ (@Tropic.spot_intro q10 q28 17 _ 17 rfl rfl)
                                                                                   (@Tropic.Step.cost_lb q10 q24) (@Tropic.Step.cmp_z q10 q88 q24 q17 q131) (Tropic.Mag.twoMark q10 q107)))
                                                                                 have q155 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 16 q24 17 rfl rfl) q131 q89 _ q154
                                                                                   (@Tropic.checked q10 q28 _ 17 rfl rfl)
                                                                                 have q157 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q107 _ q124) _ (@Tropic.Mag.plus q10 q28 q107 _ (@Tropic.Mag.marked q10 q28 q107 q25 _ q136
                                                                                   (@Tropic.Mag.leftMark q10 q107 q25 q22 (Tropic.Mag.leftMark _ _ _ _ q108))) _ (@Tropic.Mag.weak q10 q28 q107 q11 q25 _
                                                                                   (Tropic.spot_intro q10 q28 18 q25 17 rfl rfl) _ _ q136 (Tropic.Step.cost_lb q10 q25) (Tropic.Step.cmp_z _ _ _ _ q135) (Tropic.Mag.twoMark q10 q107)))
                                                                                 have q158 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 18 q25 17 rfl rfl) q135 q89 _ q157
                                                                                   (@Tropic.checked q10 q28 _ 17 rfl rfl)
                                                                                 have q162 := @Iff.mp _ (Tropic.Good q10 true true q27) (Tropic.Op.leSub q10 x q26) (@And.right _ _ h)
                                                                                 have q163 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q10 q28 21 q27 17 rfl rfl) q162
                                                                                 have q169 := fun (q97 : ¬Tropic.Cmp q10 q25 x q17) => have q141 := (fun (q115 : Tropic.Cmp q10 q11 x q15) => have q121 := (Tropic.Mag.plus _ _ _ _ q120 _
                                                                                   (@Tropic.Mag.plus q10 q28 q116 _ (@Tropic.Mag.weak q10 q28 q116 q11 q15 _ (Tropic.spot_intro q10 q28 6 q15 17 rfl rfl) _ _
                                                                                   (@Tropic.spot_intro q10 q28 12 _ 17 rfl rfl) (@Tropic.Step.cost_lb q10 q15) (Tropic.Step.cmp_z _ _ _ _ q68) (@Tropic.Mag.twoMark q10 q116)) _
                                                                                   (@Tropic.Mag.weak q10 q28 q116 q11 x _ (Tropic.spot_intro q10 q28 2 x 17 rfl rfl) q15 _ (Tropic.spot_intro q10 q28 6 q15 17 rfl rfl) q115
                                                                                   (@Tropic.Step.cmp_z q10 q25 x q17 q97) (@Tropic.Mag.twoMark q10 q116))) :); have q122 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                   (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 2 x 17 rfl rfl) q97 q89 _ q121 (@Tropic.checked q10 q28 _ 17 rfl rfl) :);
                                                                                   have q129 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q122 q126) q128 :); have q140 := (Tropic.Mag.joinOut _ _ _ _
                                                                                   (Tropic.Mag.joinOut _ _ _ _ q129 q133) q139 :); (Tropic.Mag.finish _ _ q140 :) :); have q142 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                   (Tropic.spot_intro q10 q28 6 q15 17 rfl rfl) q141 :); have q146 := (fun (q113 : ¬Tropic.Cmp q10 q11 x q16) =>
                                                                                   have q143 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q28 5 q16 17 rfl rfl) q113 :); have q144 := (Tropic.Lin.plus _ _ _ _
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q142 (Tropic.Pack.spot (Nat.pow 17 5)) q143 :); (Tropic.Lin.finish q10 q28 false x true
                                                                                   (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.spot_intro q10 q28 2 x 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Lin.plus _ _ _ _ _ q114 _ q144) 0
                                                                                   (@Tropic.checked q10 q28 _ 17 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q97) :) :); have q147 := (Tropic.Mag.weak q10 q28 q107 q11 x (Tropic.Pack.spot
                                                                                   (Nat.pow 17 2)) (Tropic.spot_intro q10 q28 2 x 17 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q10 q28 5 q16 17 rfl rfl)
                                                                                   (Classical.byContradiction q146) (Tropic.Step.cmp_z _ _ _ _ q97) (Tropic.Mag.twoMark q10 q107) :); have q148 := (Tropic.Step.cmp_link _ _ _ _
                                                                                   (Classical.byContradiction q146) (Tropic.Step.cmp_z _ _ _ _ q97) :); have q160 := (fun (q104 : Tropic.Cmp q10 q11 q16 q26) =>
                                                                                   have q149 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q28 5 q16 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 20 q26 17 rfl rfl) q104 q148
                                                                                   (Tropic.Mag.twoMark q10 q107) :); have q150 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q10 q28 q107 _ (@Tropic.Mag.weak q10 q28 q107 q11 q22 _
                                                                                   (Tropic.spot_intro q10 q28 13 q22 17 rfl rfl) _ _ (@Tropic.spot_intro q10 q28 14 _ 17 rfl rfl) (@Tropic.Step.cost_lb q10 q22)
                                                                                   (Tropic.Step.cmp_z _ _ _ _ q105) (@Tropic.Mag.twoMark q10 q107)) 2) _ (Tropic.Mag.plus _ _ _ _ q147 _ q149) :); have q151 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                   (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 2 x 17 rfl rfl) q97 q89 _ (Tropic.Mag.plus _ _ _ _ q112 _ q150)
                                                                                   (@Tropic.checked q10 q28 _ 17 rfl rfl) :); have q156 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q151 q153) q155 :); (Tropic.Mag.finish _ _
                                                                                   (Tropic.Mag.joinOut _ _ _ _ q156 q158) :) :); have q161 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q28 20 q26 17 rfl rfl) q160 :);
                                                                                   have q164 := (Tropic.Lin.plus q10 q28 true q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 20))) q161 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 17 21))) q163 :); have q167 := (fun (q165 : Tropic.Good q10 true false q16) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q146)
                                                                                   (Tropic.Step.cmp_z _ _ _ _ q97) (Tropic.Step.sign_zero _ _ q165 q43) :);
                                                                                   (Tropic.Lin.finish q10 q28 true q16 false (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.spot_intro q10 q28 5 q16 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap
                                                                                      (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 21)) (Tropic.Pack.spot (Nat.pow 17 20)))
                                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                      (Nat.pow 17 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 21))))) (Tropic.Lin.plus _ _ _ _ _ q103 _ q164) 0
                                                                                      (@Tropic.checked q10 q28 _ 17 rfl rfl) q167 :)
                                                                                 have q170 := Tropic.Op.impApp _ _ (@Scale.res_approx q4 x) (Classical.byContradiction q169)
                                                                                 have q171 := @Iff.mp _ (¬Tropic.Cmp q10 q25 q17 q14) (@Iff.refl _) q170
                                                                                 have q191 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q28 5 q16 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 2 x 17 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q10 q28 6 q15 17 rfl rfl) (Tropic.Op.subRow q10 q15 x)
                                                                                 have q192 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.rzNeg q10 q28 _ (@Tropic.Lin.radd q10 q28 q18 _ (Tropic.spot_intro q10 q28 7 q18 17 rfl rfl) q17 _
                                                                                   (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) q15 _ (Tropic.spot_intro q10 q28 6 q15 17 rfl rfl) (@Tropic.Op.subRow q10 q15 q17)))
                                                                                 have q193 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q191 _ q192)
                                                                                 have q204 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q65)
                                                                                 have q215 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q10 q28 5 q16 17 rfl rfl) q43
                                                                                 have q219 := fun (q217 : ¬Tropic.Good q10 true false q18) => @Iff.mp (1 < q15) _ (Tropic.Op.ltNot q10 q17 q15) (@And.left _ _ (@gaps_floorWide q2))
                                                                                   (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q15 q17) (@Tropic.Step.sign_cover q10 q18 q217))
                                                                                 have q220 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q10 q28 7 q18 17 rfl rfl) (Classical.byContradiction q219)
                                                                                 have q233 := fun (q1 : ¬q5 = q7) => have q79 := (fun (q77 : Tropic.Good q10 false false q21) => q1 (@Iff.mpr _ _ (@RTrop.eq q4 q5 q7) (@Iff.mpr _ _
                                                                                   (@Tropic.Op.eqSub q10 q12 q19) q77)) :); have q82 := (fun (q81 : q12 = q19) => q1 (@Iff.mpr _ _ (@RTrop.eq q4 q5 q7) q81) :);
                                                                                   have q83 := (Tropic.Op.impApp _ _ (@Scale.R.gap q4 q5 q7) (Iff.mpr (@Iff.refl _) q82) :); have q85 := (fun (q80 : ¬Tropic.Cmp q10 q25 q17 q21) => @Iff.mp _
                                                                                   (¬¬Grow q25 1 (q12 - q19)) (@Iff.refl _) q83 (@Iff.mpr _ _ (@Iff.refl _) q80) :); have q90 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                   (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 10 q21 17 rfl rfl) (Classical.byContradiction q85) q89
                                                                                   (Tropic.Mag.rootMark q10 q25) :); have q93 := (fun (q76 : Tropic.Cmp q10 q11 q21 q13) => have q91 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                   (Tropic.spot_intro q10 q28 10 q21 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 0 q13 17 rfl rfl) q76 q79 (Tropic.Mag.twoMark q10 q25) :);
                                                                                   have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) (@Iff.mp _ _
                                                                                   (@Iff.refl _) e) (Tropic.Step.cmp_link _ _ _ _ q76 q79) _ (Tropic.Mag.plus _ _ _ _ q90 _ q91) (@Tropic.checked q10 q28 _ 17 rfl rfl) :);
                                                                                   (Tropic.Mag.finish _ _ q92 :) :); have q94 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q28 0 q13 17 rfl rfl) q93 :);
                                                                                   have q95 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q21 _ q75) (Tropic.Pack.spot (Nat.pow 17 0)) q94 :); have q173 := (fun
                                                                                   (q96 : Tropic.Cmp q10 q11 q21 q14) => have q172 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 3 q14 17 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) q171 (Tropic.Step.cmp_link _ _ _ _ q96 q79) _ (@Tropic.Mag.plus q10 q28 q25 _ q90 _
                                                                                   (@Tropic.Mag.weak q10 q28 q25 q11 q21 _ (Tropic.spot_intro q10 q28 10 q21 17 rfl rfl) q14 _ (Tropic.spot_intro q10 q28 3 q14 17 rfl rfl) q96 q79
                                                                                   (Tropic.Mag.twoMark q10 q25))) (@Tropic.checked q10 q28 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q172 :) :);
                                                                                   have q174 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q28 3 q14 17 rfl rfl) q173 :); have q178 := (fun
                                                                                   (q73 : ¬Tropic.Cmp q10 q11 q21 q20) => have q175 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q28 9 q20 17 rfl rfl) q73 :);
                                                                                   have q176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q174 (Tropic.Pack.spot (Nat.pow 17 9)) q175 :);
                                                                                   (Tropic.Lin.finish q10 q28 false q21 false (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.spot_intro q10 q28 10 q21 17 rfl rfl) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot
                                                                                   (Nat.pow 17 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                   (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))
                                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 11))) (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 17 1))))))) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))
                                                                                   (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Lin.plus _ _ _ _ _ q95 _ q176) 0 (@Tropic.checked q10 q28 _ 17 rfl rfl) q79 :) :);
                                                                                   have q179 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q178) q79 :); have q181 := (fun (q72 : ¬Tropic.Cmp q10 q25 q17 q20) =>
                                                                                   have q180 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 9 q20 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) q72 q179 _
                                                                                   (@Tropic.Mag.plus q10 q28 q25 _ q90 _ (@Tropic.Mag.weak q10 q28 q25 q11 q21 _ (Tropic.spot_intro q10 q28 10 q21 17 rfl rfl) q20 _
                                                                                   (Tropic.spot_intro q10 q28 9 q20 17 rfl rfl) (Classical.byContradiction q178) q79 (Tropic.Mag.twoMark q10 q25))) (@Tropic.checked q10 q28 _ 17 rfl rfl) :);
                                                                                   (Tropic.Mag.finish _ _ q180 :) :); have q183 := (fun (q71 : Tropic.Cmp q10 q25 q6 q17) => @Iff.mp _ (¬Tropic.Cmp q10 q25 q17 q20) (@Iff.refl _)
                                                                                   (@Tropic.Op.impApp _ _ (@Scale.res_approx q4 q6) q71) (Classical.byContradiction q181) :); have q184 := (Tropic.Mag.strong _ _ q25 _ _ _
                                                                                   (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 1 q6 17 rfl rfl) q183 q89 :); have q187 := (fun
                                                                                   (q34 : Tropic.Cmp q10 q11 q6 q13) => have q70 := (Tropic.Step.cmp_link _ _ _ _ q34 (Tropic.Step.cmp_link _ q11 _ _ q66 q69) :);
                                                                                   have q185 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q28 1 q6 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 0 q13 17 rfl rfl) q34
                                                                                   (Tropic.Step.cmp_link _ q11 _ _ q66 q69) (Tropic.Mag.twoMark q10 q25) :); have q186 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                   (Tropic.spot_intro q10 q28 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) e) q70 _
                                                                                   (Tropic.Mag.plus _ _ _ _ q184 _ q185) (@Tropic.checked q10 q28 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q186 :) :);
                                                                                   have q188 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q10 q28 0 q13 17 rfl rfl) q187 :); have q210 := (fun
                                                                                   (q195 : ¬Tropic.Good q10 false false q12) => have q199 := (fun (q197 : Tropic.Cmp q10 q11 q6 q12) => have q198 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                   (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 1 q6 17 rfl rfl) q183 q89 _ (@Tropic.Mag.plus q10 q28 q25 _
                                                                                   (@Tropic.Mag.weak q10 q28 q25 q25 q12 _ (Tropic.spot_intro q10 q28 4 q12 17 rfl rfl) q17 _ (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl)
                                                                                   (@Scale.R.mod q4 q5) q195 (Tropic.Mag.rootMark q10 q25)) _ (@Tropic.Mag.weak q10 q28 q25 q11 q6 _ (Tropic.spot_intro q10 q28 1 q6 17 rfl rfl) q12 _
                                                                                   (Tropic.spot_intro q10 q28 4 q12 17 rfl rfl) q197 (Tropic.Step.cmp_link _ q11 _ _ q66 q69) (Tropic.Mag.twoMark q10 q25)))
                                                                                   (@Tropic.checked q10 q28 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q198 :) :); have q200 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                   (Tropic.spot_intro q10 q28 4 q12 17 rfl rfl) q199 :); have q201 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q31) (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 17 4))) q200 :); have q206 := (fun (q196 : ¬Tropic.Promo q10 true q6 q14) => have q202 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                   (Tropic.spot_intro q10 q28 3 q14 17 rfl rfl) q196 :); have q203 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 0)) q188 (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 17 3))) q202 :); (Tropic.Lin.finish q10 q28 true q6 true (Tropic.Pack.spot (Nat.pow 17 1))
                                                                                   (Tropic.spot_intro q10 q28 1 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 17 3))))) (Tropic.Lin.plus _ _ _ _ _ q201 _ q203) 0 (@Tropic.checked q10 q28 _ 17 rfl rfl) q204 :) :); have q207 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                   (Classical.byContradiction q206) :); have q208 := (Tropic.Step.cmp_link _ q11 _ _ q207 (Tropic.Step.cmp_link _ q11 _ _ q66 q69) :);
                                                                                   have q209 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 3 q14 17 rfl rfl) _ _ (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) q171 q208 _
                                                                                   (@Tropic.Mag.plus q10 q28 q25 _ q184 _ (@Tropic.Mag.weak q10 q28 q25 q11 q6 _ (Tropic.spot_intro q10 q28 1 q6 17 rfl rfl) q14 _
                                                                                   (Tropic.spot_intro q10 q28 3 q14 17 rfl rfl) q207 (Tropic.Step.cmp_link _ q11 _ _ q66 q69) (Tropic.Mag.twoMark q10 q25)))
                                                                                   (@Tropic.checked q10 q28 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q209 :) :); have q211 := (Tropic.Step.of_zero q10 q12 true
                                                                                   (Classical.byContradiction q210) :); have q212 := (fun (q194 : Tropic.Promo q10 true q17 q12) => Tropic.Step.promo_sign _ _ _ _ q194 q211 :);
                                                                                   have q213 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q28 4 q12 17 rfl rfl) q212 :); have q214 := (Tropic.Lin.plus _ _ _ _ _ q193
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) q213 :); have q224 := (fun (q190 : ¬Tropic.Promo q10 true q17 q14) =>
                                                                                   have q216 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q28 3 q14 17 rfl rfl) q190 :); have q221 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                   (Tropic.Pack.spot (Nat.pow 17 3))) q216 (Tropic.Pack.spot (Nat.pow 17 7)) q220 :); have q222 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                   (Nat.pow 17 5))) q215 _ q221 :); (Tropic.Lin.finish q10 q28 true q17 true (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl)
                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot
                                                                                   (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                   (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))))
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q214 _ q222) 0
                                                                                   (@Tropic.checked q10 q28 _ 17 rfl rfl) (Tropic.Step.pos_one q10) :) :); have q225 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q224) :);
                                                                                   have q227 := (fun (q189 : Tropic.Promo q10 true q6 q14) => have q226 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q28 3 q14 17 rfl rfl) _ _
                                                                                   (Tropic.spot_intro q10 q28 8 q17 17 rfl rfl) q171 (Tropic.Step.cmp_link _ q11 _ _ q225 q89) _ (@Tropic.Mag.plus q10 q28 q25 _ q184 _
                                                                                   (@Tropic.Mag.weak q10 q28 q25 q11 q6 _ (Tropic.spot_intro q10 q28 1 q6 17 rfl rfl) q14 _ (Tropic.spot_intro q10 q28 3 q14 17 rfl rfl)
                                                                                   (@Tropic.Step.promo_cmp q10 q6 q14 _ q189) (Tropic.Step.cmp_link _ q11 _ _ q66 q69) (Tropic.Mag.twoMark q10 q25))) (@Tropic.checked q10 q28 _ 17 rfl rfl) :);
                                                                                   (Tropic.Mag.finish _ _ q226 :) :); have q228 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q28 3 q14 17 rfl rfl) q227 :);
                                                                                   have q229 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 0)) q188 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q228 :); have q231 := (fun
                                                                                   (q8 : ¬Tropic.Cmp q10 q11 q6 q12) => have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q28 4 q12 17 rfl rfl) q8 :);
                                                                                   have q33 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q31) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) q32 :);
                                                                                   (Tropic.Lin.finish q10 q28 true q6 true (Tropic.Pack.spot (Nat.pow 17 1)) (@Tropic.spot_intro q10 _ 1 q6 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1)))
                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot
                                                                                   (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus
                                                                                   (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q229) 0
                                                                                   (@Tropic.checked q10 q28 _ 17 rfl rfl) q204 :) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q231) (Tropic.Step.cmp_link _ q11 _ _ q66 q69)
                                                                                                                                         (Classical.byContradiction q210) :)
                                                                                 exact Classical.byContradiction q233)]]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := Scale.v q3.r
   let q5 := q3.G
   have q6 := ticket h hs
   let q7 := Scale.v (Params.d q2)
   let q8 := Scale.R.val (Ticket.rent q6 - Scale.res q5 (clamp z m / q7))
   let q9 := Scale.upper q5 (ieval (Scale.roundCap q5) x)
   have q10 := ticket (here_clamp z q9) hs
   let q11 := Scale.R.val (Ticket.rent q10 - Scale.res q5 (clamp z q9 / q7))
   have q12 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q13 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q12 }
   let q14 := q8 - q11
   let q15 := max q14 0
   let q16 := Tropic.Step.zero q13
   let q17 := Tropic.Op.sub q13 q15 q16
   have q18 := ticket k hs
   let q19 := Tropic.Step.one q13
   let q20 : (Tropic.Basis q13) := { base := 27, env := Tropic.fork q13 6 (Tropic.fork q13 2 (Tropic.fork q13 0 (fun h => q17) (Tropic.fork q13 1 (fun h => q16) fun h => q15)) (Tropic.fork q13 4 (Tropic.fork q13 3 (fun h => Scale.R.val
                                       (Ticket.rent q6) - Scale.R.val (Scale.res q5 (clamp z m / q7))) fun h => Scale.R.val (Scale.res q5 (clamp z m / q7))) (Tropic.fork q13 5 (fun h => Scale.R.val (Ticket.rent q6)) fun h => Scale.R.val
                                       (Ticket.rent q10) - Scale.R.val (Scale.res q5 (clamp z q9 / q7))))) (Tropic.fork q13 9 (Tropic.fork q13 7 (fun h => Scale.R.val (Ticket.rent q10)) (Tropic.fork q13 8 (fun h => q14) fun h =>
     Tropic.Op.sub q13 q15 q14)) (Tropic.fork q13 11 (Tropic.fork q13 10 (fun h => Scale.R.val (Ticket.rent q6) - Scale.R.val (Ticket.rent q18)) fun h => Tropic.Op.sub q13 (max (Scale.R.val (Ticket.rent q6) - Scale.R.val
     (Ticket.rent q18)) 0) (Scale.R.val (Ticket.rent q6) - Scale.R.val (Ticket.rent q18))) (Tropic.fork q13 12 (fun h => max (Scale.R.val (Ticket.rent q6) - Scale.R.val (Ticket.rent q18)) 0) fun h => q19))) }
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q13 q20 0 q17 27 rfl rfl) _ _ (Tropic.spot_intro q13 q20 1 q16 27 rfl rfl) _ _ (Tropic.spot_intro q13 q20 2 q15 27 rfl rfl) (Tropic.Op.subRow q13 q15 q16)
   have q22 := Tropic.Lin.ofZero _ _ false q15 _ (Tropic.Lin.rzNeg _ _ _ q21)
   have q23 := Tropic.Lin.ofGood _ _ false q15 false _ _ (Tropic.spot_intro q13 q20 1 q16 27 rfl rfl) rfl
   let q25 := Tropic.Step.two q13
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q20 _ _ (@Tropic.spot_intro q13 q20 6 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q13 q20 4 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q13 q20 7 _ 27 rfl rfl) (@Tropic.Op.subRow q13 _ _)) _
     (@Tropic.Lin.rzNeg q13 q20 _ (@Tropic.Lin.radd q13 q20 q14 _ (@Tropic.spot_intro q13 q20 8 q14 27 rfl rfl) _ _ (@Tropic.spot_intro q13 q20 6 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q13 q20 3 _ 27 rfl rfl) (@Tropic.Op.subRow q13 _ _)))
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q13 q20 _ (@Tropic.Lin.radd q13 q20 _ _ (@Tropic.spot_intro q13 q20 3 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q13 q20 4 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q13 q20 5 _ 27 rfl rfl)
     (@Tropic.Op.subRow q13 _ _))) _ q27
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q13 q20 _ _ (@Tropic.spot_intro q13 q20 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q13 q20 7 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q13 q20 5 _ 27 rfl rfl) (@Tropic.Op.subRow q13 _ _)) _
     (@Tropic.Lin.rzNeg q13 q20 _ (@Tropic.Lin.radd q13 q20 _ _ (@Tropic.spot_intro q13 q20 11 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q13 q20 10 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q13 q20 12 _ 27 rfl rfl) (@Tropic.Op.subRow q13 _ _)))
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q13 q20 _ (@Tropic.Lin.radd q13 q20 _ _ (@Tropic.spot_intro q13 q20 9 _ 27 rfl rfl) q14 _ (@Tropic.spot_intro q13 q20 8 q14 27 rfl rfl) q15 _
     (Tropic.spot_intro q13 q20 2 q15 27 rfl rfl) (@Tropic.Op.subRow q13 q15 q14)) _ (Tropic.Lin.rzNeg _ _ _ q21)) _ q29
   have q31 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q30)
   have q32 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q16)
   have q33 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro q13 q20 1 q16 27 rfl rfl) q32
   have q34 := Tropic.Lin.plus _ _ _ _ _ q31 (Tropic.Pack.spot (Nat.pow 27 1)) q33
   let q38 := Scale.v q5
   have q39 := @Iff.mp _ (¬Tropic.Cmp q13 (Scale.v q3.h) q38 q19) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
   have q40 := Tropic.Step.cmp_link q13 (Scale.v q3.sharp) q38 q19 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q39)
   have q47 := Tropic.Lin.ofGood _ _ true q17 false _ _ (@Tropic.spot_intro q13 q20 11 _ 27 rfl rfl) (@Tropic.Op.maxX q13 _ q16)
   have q64 := fun (q1 : ¬AlmostLE q4 q8 q11) => have q37 := (fun (q36 : ¬Tropic.Cmp q13 q4 q19 q15) => q1 (@Iff.mpr _ _ (@Iff.refl _) q36) :); have q41 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q37) q40 :);
     have q57 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q13 q20 13 q19 27 rfl rfl) _ _ (Tropic.spot_intro q13 q20 2 q15 27 rfl rfl) (Classical.byContradiction q37) q40 (Tropic.Mag.rootMark q13 q4) :); have q60 := (fun
     (q24 : Tropic.Cmp q13 q25 q15 q17) => have q43 := (fun (q35 : ¬Tropic.Good q13 false false (Tropic.Op.sub q13 q15 q14)) => Tropic.Step.cmp_link _ _ _ _ q24 q41 (Tropic.Op.maxComp q13 q14 q16 q35) :);
     have q44 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q43) :); have q45 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q13 q20 9 _ 27 rfl rfl) q44 :); have q52 := (fun (q50 : Tropic.Good q13 true true q17) =>
     have q51 := (Tropic.Step.sign_zero _ q17 (Tropic.Op.maxY q13 q14 q16) q50 :); (Tropic.Step.cmp_link _ _ _ _ q24 q41 q51 :) :); have q54 := (fun (q26 : ¬Tropic.Promo q13 true q17 (max (Scale.R.val (Ticket.rent q6) - Scale.R.val
     (Ticket.rent q18)) 0)) => have q46 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q13 q20 12 _ 27 rfl rfl) q26 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q46
     (Tropic.Pack.spot (Nat.pow 27 11)) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q45 _ q48 :); (Tropic.Lin.finish q13 q20 true q17 true (Tropic.Pack.spot (Nat.pow 27 0))
     (Tropic.spot_intro q13 q20 0 q17 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot
     (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 7)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 12)))))))) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Pack.spot
     (Nat.pow 27 11))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q49) 0 (@Tropic.checked q13 q20 _ 27 rfl rfl) q52 :) :); have q55 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q54) :);
     have q56 := (Tropic.Step.cmp_link _ q25 _ _ q55 (Tropic.Step.cmp_link _ _ _ _ q24 q41) :); have q58 := (Tropic.Mag.plus _ _ _ _ q57 _ (@Tropic.Mag.plus q13 q20 q4 _ (@Tropic.Mag.weak q13 q20 q4 q25 q15 _
     (Tropic.spot_intro q13 q20 2 q15 27 rfl rfl) q17 _ (Tropic.spot_intro q13 q20 0 q17 27 rfl rfl) q24 q41 (@Tropic.Mag.twoMark q13 q4)) _ (@Tropic.Mag.weak q13 q20 q4 q25 q17 _ (Tropic.spot_intro q13 q20 0 q17 27 rfl rfl) _ _
     (@Tropic.spot_intro q13 q20 12 _ 27 rfl rfl) q55 (Tropic.Step.cmp_link _ _ _ _ q24 q41) (@Tropic.Mag.twoMark q13 q4))) :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q13 q20 12 _ 27 rfl rfl) _ _
     (Tropic.spot_intro q13 q20 13 q19 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Ticket.rent_mono z s x _ _ _ q6 q18 l)) q56 _ q58 (@Tropic.checked q13 q20 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :);
     have q61 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q13 q20 0 q17 27 rfl rfl) q60 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 1)) q23 (Tropic.Pack.spot (Nat.pow 27 0)) q61 :);
     (Tropic.Lin.finish q13 q20 false q15 false (Tropic.Pack.spot (Nat.pow 27 2)) (@Tropic.spot_intro _ _ 2 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0))
        (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.spot (Nat.pow 27 0)))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q62) 0
        (@Tropic.checked q13 q20 _ 27 rfl rfl) q41 :)
   exact Classical.byContradiction q64)

variable (z)

open Classical in
theorem exists_peak :
    ∃ w : Slot → ℝˢ, Legal w ∧ ∃ h : ∀ s, Here z (w s),
      ∀ s (hs : z.Live s) y (hy : Here z y), hy.rate hs ≤ₐ[z.r.v] (h s).rate hs := by
  obtain ⟨f,hf⟩ := z.representatives
  let score (i : SlotCode) (j : MeshIndex) :=
    if hs : z.Live (f i) then (here_clamp z (z.G.upper j)).rate hs else 0
  have h : Legal score := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => plot_dite (Plot.app (Plot.app (legal_and J_1) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2)
                               (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ)
                               (fun ρ => ρ.2.b) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand)
                               (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1) (Plot.app (legal_ieval_const f J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
                               (plot_id J_1))))))))) (legal_auto (slotCap z.toParams) J_1)))) (Plot.app (Plot.app (legal_and J_1) (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push
                               ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2⁻¹)
                               (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.a) (Transfer.Prog.plot_push PUnit.{1} (fun ρ =>
                               Band) (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
                               (legal_auto Transfer.Prog.empty J_1) (Plot.app (legal_ieval_const f J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))))))) (legal_auto (slotCap z.toParams) J_1))))
                               (Transfer.Prog.plot_readProp ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ρ.1.2 ≤ ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
                               (legal_auto Transfer.Prog.empty J_1) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J_1)
                               (Plot.app (legal_ieval_const f J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))))) (legal_auto (slotCap z.toParams) J_1))))) (Plot.app (Plot.app (Plot.app
                               (legal_rate J_1) (Plot.app (legal_clamp z J_1) (Plot.app (Scale.legal_upper z.G J_1) a_1))) (Plot.app (legal_ieval_const f J_1) (Plot.app (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1)
                               (plot_id J_1))))) (plot_proof fun i => here_clamp z (Scale.upper z.G (x_1 i)))) (plot_fun fun J_2 r_1 x_2 a => legal_auto 0 J_2)
  obtain ⟨u,lu,k⟩ := h.choose_max (by exact fun I => @plot_fun I (fun i => NSA.Obj.El SlotCode) (fun i x => Obj) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn SlotCode) (fun i x => instLawElInternalSpaceDyn
                                        (GermKit.U.standard Type)) (fun i i_1 => MeshIndex) fun J r x a => Transfer.Prog.plot_readType ((_ : PUnit.{1}) × ℕ) (fun ρ => Fin ρ.2) (@legal_auto (NSA.Obj.El (fixed (Option ((_ : PUnit.{1}) × ℕ))))
    (internalSpace Dyn) (instLawElInternalSpaceDyn (fixed (Option ((_ : PUnit.{1}) × ℕ)))) (NSA.instAllLegalEl (fixed (Option ((_ : PUnit.{1}) × ℕ)))) (Transfer.Prog.push PUnit.{1} (fun ρ => ℕ) (fixed ℕ) Transfer.Prog.empty horizonN) J))
  refine ⟨fun s => clamp z (z.G.upper (u (z.slotCode s))),by exact fun I => plot_fun fun J r x a => Plot.app (legal_clamp z J) (Plot.app (Scale.legal_upper z.G J) (Plot.app (lu J) (Transfer.Prog.plot_read
    ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2)
    (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type)
    (GermKit.U.standard Type) Transfer.Prog.empty MeshIndex) (ProdObj MeshIndex (ProdObj MeshIndex MeshIndex))) J) (Plot.app (legal_ieval_const (Scale.roundCap z.G) J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ =>
    ρ.2.a) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
    (legal_auto Transfer.Prog.empty J) a)))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ => ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push
    ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type)
    (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty MeshIndex) (ProdObj MeshIndex MeshIndex)) J) (Plot.app (legal_ieval_const (Scale.roundCap z.G) J)
    (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.b) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band)
    (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) a)))))) (Transfer.Prog.plot_read ((ρ : (ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) × ρ.1.2) (fun ρ =>
    ρ.1.1.1.2 × ρ.1.1.2) (fun ρ => (ρ.1.2, ρ.2)) (Transfer.Prog.plot_push ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2) (fun ρ => ρ.1.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2) (legal_auto
    (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty MeshIndex) MeshIndex) J) (Plot.app (legal_ieval_const
    (Scale.roundCap z.G) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
    (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp)
                                                               (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp)
                                                                 (legal_auto Transfer.Prog.empty J) a))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => Band.ell ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) a)))))))) (Plot.app (legal_ieval_const (Scale.roundCap z.G) J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => ℝ) (fun ρ => ρ.2.t) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) a))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 - ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2⁻¹) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.a) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) a))))))) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.2⁻¹) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Band) (fun ρ => ℝ) (fun ρ => ρ.2.b) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Band) (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × Stamp) (fun ρ => Band) (fun ρ => ρ.2.toBand) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => Stamp) (legal_auto Transfer.Prog.empty J) a))))))))))))))))))),fun _ => here_clamp z _,?_⟩
  intro s hs y hy
  obtain ⟨t,e⟩ := hf s hs
  have a := k (z.slotCode s) (z.G.roundCap y)
  dsimp only [score] at a
  rw [dif_pos t, dif_pos t] at a
  rw [hy.code_rate hs t e.symm, (here_clamp z _).code_rate hs t e.symm]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := Scale.v q3.r
   let q5 := q3.G
   let q6 := Scale.upper q5 (u (slotCode q2 s))
   have q7 := here_clamp z q6
   let q8 := Scale.R.val (Here.rate q7 t)
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := Scale.R.val (Here.rate hy t) - q8
   let q13 := max q12 0
   let q14 := Tropic.Step.zero q11
   let q15 := Tropic.Op.sub q11 q13 q14
   let q16 := Scale.upper q5 (ieval (Scale.roundCap q5) y)
   have q17 := here_clamp z q16
   let q18 := Scale.R.val (Here.rate q17 t)
   let q19 := max (Scale.R.val (Here.rate hy t) - q18) 0
   let q20 := Tropic.Step.one q11
   let q21 := Tropic.Op.sub q11 q13 q12
   let q22 := Tropic.Op.sub q11 q18 q8
   let q23 : (Tropic.Basis q11) := { base := 25, env := Tropic.fork q11 5 (Tropic.fork q11 2 (Tropic.fork q11 0 (fun h => q19) (Tropic.fork q11 1 (fun h => q20) fun h => q13)) (Tropic.fork q11 3 (fun h => q15) (Tropic.fork q11 4 (fun h =>
                                       q12) fun h => q8))) (Tropic.fork q11 8 (Tropic.fork q11 6 (fun h => Scale.R.val (Here.rate hy t)) (Tropic.fork q11 7 (fun h => q21) fun h => q14)) (Tropic.fork q11 10 (Tropic.fork q11 9 (fun h =>
     Scale.R.val (Here.rate hy t) - q18) fun h => q18) (Tropic.fork q11 11 (fun h => Tropic.Op.sub q11 q19 (Scale.R.val (Here.rate hy t) - q18)) fun h => q22))) }
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q23 7 q21 25 rfl rfl) _ _ (Tropic.spot_intro q11 q23 4 q12 25 rfl rfl) _ _ (Tropic.spot_intro q11 q23 2 q13 25 rfl rfl) (Tropic.Op.subRow q11 q13 q12)
   have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q23 3 q15 25 rfl rfl) _ _ (Tropic.spot_intro q11 q23 8 q14 25 rfl rfl) _ _ (Tropic.spot_intro q11 q23 2 q13 25 rfl rfl) (Tropic.Op.subRow q11 q13 q14)
   have q26 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzNeg _ _ _ q25)
   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 _ _ (@Tropic.Lin.radd q11 _ q12 _ (@Tropic.spot_intro q11 _ 4 q12 25 rfl rfl) q8 _ (@Tropic.spot_intro q11 _ 5 q8 25 rfl rfl) _ _ (@Tropic.spot_intro q11 _ 6 _ 25 rfl rfl)
     (@Tropic.Op.subRow q11 _ q8))) _ q26
   have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q23 12 q22 25 rfl rfl) _ _ (Tropic.spot_intro q11 q23 5 q8 25 rfl rfl) _ _ (Tropic.spot_intro q11 q23 10 q18 25 rfl rfl) (Tropic.Op.subRow q11 q18 q8)
   have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q23 _ (@Tropic.Lin.radd q11 q23 _ _ (@Tropic.spot_intro q11 q23 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q11 q23 9 _ 25 rfl rfl) q19 _
     (@Tropic.spot_intro q11 q23 0 q19 25 rfl rfl) (@Tropic.Op.subRow q11 q19 _))) _ q28
   have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q23 _ _ (@Tropic.spot_intro q11 q23 9 _ 25 rfl rfl) q18 _ (@Tropic.spot_intro q11 q23 10 q18 25 rfl rfl) _ _ (@Tropic.spot_intro q11 q23 6 _ 25 rfl rfl)
     (@Tropic.Op.subRow q11 _ q18)) _ q29
   have q31 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q30)
   have q32 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q14)
   have q33 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q11 q23 8 q14 25 rfl rfl) q32
   have q35 := Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q11 q23 8 q14 25 rfl rfl) rfl
   let q41 := Scale.v q5
   have q42 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q3.h) q41 q20) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
   have q43 := Tropic.Step.cmp_link q11 (Scale.v q3.sharp) q41 q20 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q42)
   have q51 := @Iff.mp _ (Tropic.Good q11 true true q22) (Tropic.Op.leSub q11 q18 q8) (@Iff.mp _ _ (@RTrop.le q5 _ _) a)
   have q52 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q11 q23 12 q22 25 rfl rfl) q51
   have q53 := Tropic.Lin.ofGood _ _ true q15 false _ _ (@Tropic.spot_intro q11 q23 11 _ 25 rfl rfl) (@Tropic.Op.maxX q11 _ q14)
   have q54 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) q52
   let q70 := Tropic.Step.two q11
   have q77 := Tropic.checked q11 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 2)) 1))) 25 rfl rfl
   have q82 := @Iff.mp _ (¬Tropic.Cmp q11 q4 q20 q19) (@Iff.refl _) (@Here.below_rounded z y _ hy t)
   have q83 := Tropic.checked q11 q23 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) 25 rfl rfl
   have q85 := fun (q1 : ¬AlmostLE q4 (Scale.R.val (Here.rate hy t)) q8) => have q40 := (fun (q39 : ¬Tropic.Cmp q11 q4 q20 q13) => q1 (@Iff.mpr _ _ (@Iff.refl _) q39) :); have q44 := (Tropic.Step.cmp_link _ _ _ _
     (byContradiction q40) q43 :); have q46 := (fun (q34 : ¬Tropic.Good q11 false false q21) => have q36 := (Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q11 q23 3 q15 25 rfl rfl) (Tropic.Op.maxComp q11 q12 q14 q34) :);
     have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q35 (Tropic.Pack.spot (Nat.pow 25 3)) q36 :); have q38 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q23 _ q13 _ (Tropic.Lin.rzNeg _ _ _ q25)) _ q37 :);
     (Tropic.Lin.finish q11 q23 false q13 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q11 q23 2 q13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
     (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) q38 0 (@Tropic.checked q11 q23 _ 25 rfl rfl) q44 :) :);
     have q47 := (Tropic.Step.of_zero _ _ true (byContradiction q46) :); have q48 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q11 q23 7 q21 25 rfl rfl) q47 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 25 8)) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q48 :); have q63 := (fun (q57 : Tropic.Good q11 true true q15) => have q58 := (Tropic.Step.sign_zero _ q15 (Tropic.Op.maxY q11 q12 q14) q57 :);
     have q59 := (Tropic.Lin.ofGood _ _ false q13 false _ _ (Tropic.spot_intro q11 q23 3 q15 25 rfl rfl) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q35 (Tropic.Pack.spot (Nat.pow 25 3)) q59 :);
     have q61 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q23 _ q13 _ (Tropic.Lin.rzNeg _ _ _ q25)) _ q60 :); (Tropic.Lin.finish q11 q23 false q13 false (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.spot_intro q11 q23 2 q13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) q61 0 (@Tropic.checked q11 q23 _ 25 rfl rfl) q44 :) :); have q65 := (fun (q9 : ¬Tropic.Promo q11 true q15 q19) =>
     have q50 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q23 0 q19 25 rfl rfl) q9 :); have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q50 _ q54 :);
     have q56 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q31 _ q49) _ q55 :); (Tropic.Lin.finish q11 q23 true q15 true (Tropic.Pack.spot (Nat.pow 25 3)) (@Tropic.spot_intro q11 _ 3 q15 25 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot
     (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 12)))))) q56 0 (@Tropic.checked q11 q23 _ 25 rfl rfl) q63 :) :); have q66 := (Tropic.Step.promo_cmp _ _ _ _ (byContradiction q65) :); have q69 := (fun (q67 : Tropic.Good q11 false false q15) =>
     Tropic.Lin.finish q11 q23 false q13 false (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q11 q23 2 q13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
     (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) (@Tropic.Lin.plus q11 q23 _ q13 _
     (@Tropic.Lin.ofZero q11 q23 _ q13 _ (Tropic.Lin.rzNeg _ _ _ q25)) _ (@Tropic.Lin.plus q11 q23 _ q13 _ q35 _ (@Tropic.Lin.ofGood q11 q23 _ q13 _ q15 _ (Tropic.spot_intro q11 q23 3 q15 25 rfl rfl) q67))) 0
     (@Tropic.checked q11 q23 _ 25 rfl rfl) q44 :); have q71 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 1 q20 25 rfl rfl) _ _ (Tropic.spot_intro q11 q23 2 q13 25 rfl rfl) (byContradiction q40) q43
     (Tropic.Mag.rootMark q11 q4) :); have q72 := (Tropic.Mag.weak _ _ _ q70 _ _ (Tropic.spot_intro q11 q23 3 q15 25 rfl rfl) _ _ (Tropic.spot_intro q11 q23 0 q19 25 rfl rfl) q66 q69 (Tropic.Mag.twoMark q11 q4) :); have q79 := (fun
     (q73 : ¬Tropic.Cmp q11 q70 q13 q15) => have q74 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q23 3 q15 25 rfl rfl) q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 8)) q35
     (Tropic.Pack.spot (Nat.pow 25 3)) q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q23 _ q13 _ (Tropic.Lin.rzNeg _ _ _ q25)) _ q75 :); (Tropic.Lin.finish q11 q23 false q13 false (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.spot_intro q11 q23 2 q13 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 3)))) q76 0 q77 q44 :) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q23 2 q13 25 rfl rfl) _ _
     (Tropic.spot_intro q11 q23 3 q15 25 rfl rfl) (byContradiction q79) q44 (Tropic.Mag.twoMark q11 q4) :); have q81 := (Tropic.Mag.plus _ _ _ _ q71 _ (Tropic.Mag.plus _ _ _ _ q72 _ q80) :); have q84 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q23 0 q19 25 rfl rfl) _ _ (Tropic.spot_intro q11 q23 1 q20 25 rfl rfl) q82 (Tropic.Step.cmp_link _ q70 _ _ q66 q69) _ q81 q83 :); (Tropic.Mag.finish _ _ q84 :)
   exact byContradiction q85)

def peak := (exists_peak z).choose

theorem legal_peak : Legal (peak z) := (exists_peak z).choose_spec.1

theorem here_peak (s) : Here z (peak z s) := (exists_peak z).choose_spec.2.choose s

variable {z} {s : Slot}

theorem maximize (hs : z.Live s) {y} (hy : Here z y) :
    hy.rate hs ≤ₐ[z.r.v] (here_peak z s).rate hs :=
  (exists_peak z).choose_spec.2.choose_spec s hs y hy

set_option maxHeartbeats 4000000 in
theorem Here.mod {x} (h : Here z x) (hs : z.Live s) :
    ((h.ticket hs).rent : ℝˢ) ≼ₐ[z.floorWide] 1 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := floorWide q2
   let q4 := q2.toSettings
   let q5 := q4.G
   have q6 := ticket h hs
   let q7 := Scale.R.val (Ticket.rent q6)
   have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q10 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q9 }
   let q11 := Scale.v q5
   let q12 := q2.K0
   let q13 := q12 * Slot.self s
   let q14 := Tropic.Step.one q10
   let q16 := Scale.R.val (Scale.res q5 q13)
   let q17 := q13 - q16
   let q19 := Tropic.Step.two q10
   let q20 := Tropic.Op.sub q10 q7 q16
   let q21 := slotCap q2
   let q22 := Tropic.Op.sub q10 (Slot.t s) q21
   let q23 := (Slot.a s)⁻¹
   let q24 := Tropic.Op.sub q10 q23 q21
   let q25 := HB.ell (Slot.I s)
   let q26 := Slot.t s * Slot.ell s
   let q27 := Slot.mu s * Slot.nu s
   let q28 := Slot.mu s / Slot.a s
   let q29 := Tropic.Op.sub q10 q14 q12
   let q30 := Tropic.Op.sub q10 (Slot.nu s) q28
   let q31 := Tropic.Step.zero q10
   have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q33 := Slot.t s * 2
   let q34 := q33 / Slot.a s
   let q35 := Slot.t s * q34
   let q36 := Tropic.Op.sub q10 (Slot.self s) q35
   let q37 := Slot.t s * Slot.nu s
   let q38 := q37 / 2
   let q39 := Tropic.Op.sub q10 q38 (Slot.self s)
   let q40 := Slot.mu s / Slot.b s
   let q41 := Tropic.Op.sub q10 q40 (Slot.nu s)
   let q42 := HB.b (Slot.I s)
   let q43 := HB.a (Slot.I s)
   let q44 := Tropic.Op.sub q10 q42 q43
   let q45 : (Tropic.Basis q10) := { base := 45, env := Tropic.fork q10 19 (Tropic.fork q10 9 (Tropic.fork q10 4 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q14) fun h => q13) (Tropic.fork q10 2 (fun h => q7) (Tropic.fork q10 3
                                       (fun h => q17) fun h => q20))) (Tropic.fork q10 6 (Tropic.fork q10 5 (fun h => q16) fun h => q22) (Tropic.fork q10 7 (fun h => q21) (Tropic.fork q10 8 (fun h => Slot.t s) fun h => q24))))
                                       (Tropic.fork q10 14 (Tropic.fork q10 11 (Tropic.fork q10 10 (fun h => q23) fun h => q25) (Tropic.fork q10 12 (fun h => q26) (Tropic.fork q10 13 (fun h => Slot.nu s) fun h => q27))) (Tropic.fork q10 16
                                       (Tropic.fork q10 15 (fun h => q28) fun h => Tropic.Step.cost q10 q21) (Tropic.fork q10 17 (fun h => q12) (Tropic.fork q10 18 (fun h => q3) fun h => Tropic.Step.cost q10 q3))))) (Tropic.fork q10 29
     (Tropic.fork q10 24 (Tropic.fork q10 21 (Tropic.fork q10 20 (fun h => Tropic.Op.sub q10 q14 q25) fun h => q29) (Tropic.fork q10 22 (fun h => q30) (Tropic.fork q10 23 (fun h => max (-q27 - q7) 0) fun h => -q27))) (Tropic.fork q10 26
     (Tropic.fork q10 25 (fun h => q31) fun h => -q27 - q7) (Tropic.fork q10 27 (fun h => Tropic.Op.sub q10 (max (-q27 - q7) 0) (-q27 - q7)) (Tropic.fork q10 28 (fun h => q33) fun h => Slot.self s)))) (Tropic.fork q10 34 (Tropic.fork q10 31
     (Tropic.fork q10 30 (fun h => q34) fun h => q35) (Tropic.fork q10 32 (fun h => q36) (Tropic.fork q10 33 (fun h => q38) fun h => q37))) (Tropic.fork q10 37 (Tropic.fork q10 35 (fun h => q39) (Tropic.fork q10 36 (fun h => q41) fun h =>
     q40)) (Tropic.fork q10 38 (fun h => q44) (Tropic.fork q10 39 (fun h => q43) fun h => q42))))) }
   have q46 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q45 4 q20 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 5 q16 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 2 q7 45 rfl rfl) (Tropic.Op.subRow q10 q7 q16)
   have q47 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q45 3 q17 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 5 q16 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 1 q13 45 rfl rfl) (Tropic.Op.subRow q10 q13 q16)
   have q48 := Tropic.Lin.rzPlus _ _ _ q46 _ (Tropic.Lin.rzNeg _ _ _ q47)
   have q52 := Tropic.spot_intro q10 q45 29 (Slot.self s) 45 rfl rfl
   have q54 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q4.h) q11 q14) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q4))
   have q55 := Tropic.Step.cmp_link q10 (Scale.v q4.sharp) q11 q14 (@And.right _ _ (@Settings.on_sharp q4)) (Tropic.Step.cmp_z _ _ _ _ q54)
   have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q45 _ (@Tropic.Lin.radd q10 q45 _ _ (@Tropic.spot_intro q10 q45 27 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q10 q45 26 _ 45 rfl rfl) _ _ (@Tropic.spot_intro q10 q45 23 _ 45 rfl rfl)
     (@Tropic.Op.subRow q10 _ _))) _ q46
   have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q10 q45 _ (@Tropic.Lin.radd q10 q45 _ _ (@Tropic.spot_intro q10 q45 24 _ 45 rfl rfl) q27 _ (@Tropic.spot_intro q10 q45 14 q27 45 rfl rfl) q31 _
     (@Tropic.spot_intro q10 q45 25 q31 45 rfl rfl) (@Tropic.Op.negRow q10 q27)) _ (@Tropic.Lin.radd q10 q45 _ _ (@Tropic.spot_intro q10 q45 26 _ 45 rfl rfl) q7 _ (Tropic.spot_intro q10 q45 2 q7 45 rfl rfl) _ _
     (@Tropic.spot_intro q10 q45 24 _ 45 rfl rfl) (@Tropic.Op.subRow q10 _ q7))) _ q57
   have q59 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) q31)
   have q60 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q10 q45 25 q31 45 rfl rfl) q59
   have q62 := Tropic.spot_intro q10 q45 13 (Slot.nu s) 45 rfl rfl
   have q64 := Tropic.spot_intro q10 q45 8 (Slot.t s) 45 rfl rfl
   have q67 := fun (q65 : Tropic.Good q10 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q10 true true (Slot.t s)) (Tropic.Op.ltNot q10 q31 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.of_zero q10 (Slot.t s) true q65)
   have q70 := fun (q68 : Tropic.Good q10 false false q25) => @Iff.mp (0 < q25) (¬Tropic.Good q10 true true q25) (Tropic.Op.ltNot q10 q31 q25) (HB.ell_pos (Slot.I s)) (Tropic.Step.of_zero q10 q25 true q68)
   have q71 := Tropic.Step.prod_nz q10 (Slot.t s) q25 q26 rfl q67 q70
   have q72 := Tropic.Mag.ofMul _ _ _ _ q64 _ _ (Tropic.spot_intro q10 q45 11 q25 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 12 q26 45 rfl rfl) rfl q71
   let q73 := Tropic.Mag.join q10 q3 q21
   have q74 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q73 _ q72) 2
   have q82 := fun (q80 : Tropic.Good q10 false false q23) => @Iff.mp (0 < q43) (¬Tropic.Good q10 true true q43) (Tropic.Op.ltNot q10 q31 q43) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q43 q23 rfl _ _)
     (@Tropic.Step.of_zero q10 q23 _ q80))
   have q83 := Tropic.Step.prod_nz q10 q26 q23 q28 (Tropic.Op.divRow q10 q26 q43) q71 q82
   have q84 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q45 12 q26 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 10 q23 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 15 q28 45 rfl rfl) (Tropic.Op.divRow q10 q26 q43) q83
   have q85 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q10 q73)
   have q86 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q45 16 _ 45 rfl rfl) q85
   have q87 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q4.u) q21 q14) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
   have q88 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q10 q45 7 q21 45 rfl rfl) _ _ (@Tropic.spot_intro q10 q45 16 _ 45 rfl rfl) (Tropic.Step.cost_lb q10 q21) (Tropic.Step.cmp_z _ _ _ _ q87) (Tropic.Mag.twoMark q10 q73)
   have q89 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q86 3) _ (Tropic.Mag.times _ _ _ _ q88 3)
   have q90 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q73 _ q84) _ q89
   have q92 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q45 21 q29 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 17 q12 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl) (Tropic.Op.subRow q10 q14 q12)
   have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q10 q45 _ (@Tropic.Lin.radd q10 q45 _ _ (@Tropic.spot_intro q10 q45 20 _ 45 rfl rfl) q25 _ (Tropic.spot_intro q10 q45 11 q25 45 rfl rfl) q14 _
     (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl) (@Tropic.Op.subRow q10 q14 q25))) _ q92
   have q96 := fun (q94 : ¬Tropic.Good q10 true false (Tropic.Op.sub q10 q14 q25)) => @Iff.mp (q25 < 1) _ (Tropic.Op.ltNot q10 q25 q14) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q14 q25) (@Tropic.Step.sign_cover q10 _ q94))
   have q97 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (@Tropic.spot_intro q10 q45 20 _ 45 rfl rfl) (Classical.byContradiction q96)
   have q98 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q25 _ q93) (Tropic.Pack.spot (Nat.pow 45 20)) q97
   have q100 := @Iff.mp (1 ≤ q12) (Tropic.Good q10 true true q29) (Tropic.Op.leSub q10 q14 q12) (@And.left _ _ (@Ambient.bound_K0 _))
   have q101 := Tropic.Lin.ofGood _ _ _ q25 _ _ _ (Tropic.spot_intro q10 q45 21 q29 45 rfl rfl) q100
   have q104 := fun (q91 : ¬Tropic.Promo q10 true q25 q12) => have q99 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q45 17 q12 45 rfl rfl) q91 :); have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 17))) q99 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21))) q101 :); (Tropic.Lin.finish q10 q45 true q25 true (Tropic.Pack.spot (Nat.pow 45 11)) (Tropic.spot_intro q10 q45 11 q25 45 rfl rfl) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 20)) (Tropic.Pack.spot
                                                                                             (Nat.pow 45 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 21))
                                                                                             (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 0))))) (Tropic.Pack.spot (Nat.pow 45 20))) (Tropic.Pack.plus
                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 21)))))
                                                                                             (Tropic.Lin.plus _ _ _ _ _ q98 _ q102) 0 (@Tropic.checked q10 q45 _ 45 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q10 q31 q25) (HB.ell_pos
     (Slot.I s))) :)
   have q105 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q104)
   have q106 := Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q10 q45 17 q12 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl) (@And.right _ _ (@Ambient.bound_K0 _)) (Tropic.Step.cmp_link _ q19 _ _ q105 q70)
     (Tropic.Mag.twoMark q10 q73)
   have q116 := @Iff.mp _ (Tropic.Good q10 true true q22) (Tropic.Op.leSub q10 (Slot.t s) q21) (@And.right _ _ (@And.right _ _ hs))
   have q117 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (Tropic.spot_intro q10 q45 6 q22 45 rfl rfl) q116
   have q121 := fun (q114 : ¬Tropic.Promo q10 true (Slot.t s) q21) => have q115 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q45 7 q21 45 rfl rfl) q114 :); have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 7))) q115 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) q117 :); have q119 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q45 _ _ _ (@Tropic.Lin.radd q10 q45 q22 _
     (@Tropic.spot_intro q10 q45 6 q22 45 rfl rfl) q21 _ (Tropic.spot_intro q10 q45 7 q21 45 rfl rfl) _ _ q64 (@Tropic.Op.subRow q10 _ q21))) _ q118 :);
     (Tropic.Lin.finish q10 q45 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 45 8)) q64 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 45 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))))) q119 0 (@Tropic.checked q10 q45 _ 45 rfl rfl) (@Iff.mp _ _
     (Tropic.Op.ltNot q10 q31 (Slot.t s)) (Slot.t_pos s)) :)
   have q122 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q121)
   have q123 := Tropic.Mag.weak _ _ _ q19 _ _ q64 _ _ (Tropic.spot_intro q10 q45 7 q21 45 rfl rfl) q122 q67 (Tropic.Mag.twoMark q10 q73)
   have q126 := @Iff.mp _ (Tropic.Good q10 true true q24) (Tropic.Op.leSub q10 q23 q21) (@And.left _ _ (@And.right _ _ hs))
   have q127 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro q10 q45 9 q24 45 rfl rfl) q126
   have q132 := fun (q130 : Tropic.Good q10 true true q23) => @Iff.mp (0 < q43) (¬Tropic.Good q10 true true q43) (Tropic.Op.ltNot q10 q31 q43) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q43 q23 rfl _ _) q130)
   have q134 := fun (q124 : ¬Tropic.Cmp q10 q19 q23 q21) => have q125 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q45 7 q21 45 rfl rfl) q124 :); have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 7))) q125 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))) q127 :); have q129 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q45 _ q23 _ (@Tropic.Lin.radd q10 q45 q24 _
     (@Tropic.spot_intro q10 q45 9 q24 45 rfl rfl) q21 _ (Tropic.spot_intro q10 q45 7 q21 45 rfl rfl) q23 _ (Tropic.spot_intro q10 q45 10 q23 45 rfl rfl) (@Tropic.Op.subRow q10 q23 q21))) _ q128 :);
     (Tropic.Lin.finish q10 q45 true q23 true (Tropic.Pack.spot (Nat.pow 45 10)) (Tropic.spot_intro q10 q45 10 q23 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 9)) (Tropic.Pack.spot
        (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 9))))) q129 0
        (@Tropic.checked q10 q45 _ 45 rfl rfl) q132 :)
   have q135 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q45 10 q23 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 7 q21 45 rfl rfl) (Classical.byContradiction q134) q82 (Tropic.Mag.twoMark q10 q73)
   have q136 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q123 2) _ q135
   have q140 := @Iff.mp _ (¬Tropic.Cmp q10 q21 q3 q14) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
   have q141 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl)
   have q142 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q73 _ q141) _ (@Tropic.Mag.plus q10 q45 q73 _ (@Tropic.Mag.marked q10 q45 q73 q3 _ (@Tropic.spot_intro q10 q45 19 _ 45 rfl rfl) (@Tropic.Mag.leftMark q10 q73 q3 q21
     (Tropic.Mag.rootMark q10 q73))) _ (@Tropic.Mag.weak q10 q45 q73 q19 q3 _ (Tropic.spot_intro q10 q45 18 q3 45 rfl rfl) _ _ (@Tropic.spot_intro q10 q45 19 _ 45 rfl rfl) (@Tropic.Step.cost_lb q10 q3)
     (@Tropic.Step.cmp_z q10 q21 q3 q14 q140) (Tropic.Mag.twoMark q10 q73)))
   have q143 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 18 q3 45 rfl rfl) q140 q55 _ q142 (@Tropic.checked q10 q45 _ 45 rfl rfl)
   have q147 := @Iff.mp _ (Tropic.Good q10 true true q30) (Tropic.Op.leSub q10 (Slot.nu s) q28) (And.right (Slot.nu_bounds s))
   have q148 := Tropic.Lin.ofGood _ _ _ (Slot.nu s) _ _ _ (Tropic.spot_intro q10 q45 22 q30 45 rfl rfl) q147
   have q154 := fun (q152 : ¬Tropic.Good q10 true false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q10 true true (Slot.t s)) (Tropic.Op.ltNot q10 q31 (Slot.t s)) (Slot.t_pos s) (Tropic.Step.sign_cover _ _ q152)
   have q157 := fun (q155 : ¬Tropic.Good q10 true false q25) => @Iff.mp (0 < q25) (¬Tropic.Good q10 true true q25) (Tropic.Op.ltNot q10 q31 q25) (HB.ell_pos (Slot.I s)) (Tropic.Step.sign_cover _ _ q155)
   have q158 := Tropic.Step.prod_sign q10 (Slot.t s) q25 q26 rfl false false (Classical.byContradiction q154) (Classical.byContradiction q157)
   let q167 := Scale.v q4.r
   have q176 := Tropic.Lin.ofGood _ _ true q20 false _ _ (@Tropic.spot_intro q10 q45 27 _ 45 rfl rfl) (@Tropic.Op.maxX q10 _ q31)
   have q202 := Tropic.Op.scaleMul _ _ _ _ _ _ (Tropic.Op.flipMul q10 (Slot.t s) 2 q33 rfl) (Tropic.Op.castRow q10 2)
   have q203 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q45 28 q33 45 rfl rfl) _ _ q64 _ _ q202
   have q204 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q10 q45 _ (@Tropic.Lin.radd q10 q45 q22 _ (Tropic.spot_intro q10 q45 6 q22 45 rfl rfl) q21 _ (Tropic.spot_intro q10 q45 7 q21 45 rfl rfl) _ _ q64
     (@Tropic.Op.subRow q10 _ q21)) 2) _ (Tropic.Lin.rzNeg _ _ _ q203)
   have q207 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro q10 q45 6 q22 45 rfl rfl) q116
   have q208 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) q207 2
   have q213 := fun (q211 : ¬Tropic.Good q10 true false q23) => @Iff.mp (0 < q43) (¬Tropic.Good q10 true true q43) (Tropic.Op.ltNot q10 q31 q43) (HB.a_pos (Slot.I s)) (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q43 q23 rfl _ _)
     (@Tropic.Step.sign_cover q10 q23 q211))
   have q231 := @Iff.mp _ (Tropic.Good q10 true true q36) (Tropic.Op.leSub q10 (Slot.self s) q35) (@And.right _ _ (@Slot.self_bounds s))
   have q232 := Tropic.Lin.ofGood _ _ _ (Slot.self s) _ _ _ (Tropic.spot_intro q10 q45 32 q36 45 rfl rfl) q231
   have q238 := fun (q236 : ¬Tropic.Good q10 true false q12) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q104) (Tropic.Step.sign_cover _ _ q236)
   have q284 := Tropic.Op.flipMul q10 q37 (Tropic.Op.inv q10 2) q38 (Tropic.Op.divRow q10 q37 2)
   have q285 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q10 2)
   have q286 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q10 q45 33 q38 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 34 q37 45 rfl rfl) _ _ (Tropic.Op.scaleMul _ _ _ _ _ _ q284 q285)
   have q287 := Tropic.Lin.rzPlus _ _ _ q286 _ (@Tropic.Lin.rzTimes q10 q45 _ (@Tropic.Lin.radd q10 q45 q39 _ (@Tropic.spot_intro q10 q45 35 q39 45 rfl rfl) _ _ q52 q38 _ (Tropic.spot_intro q10 q45 33 q38 45 rfl rfl)
     (@Tropic.Op.subRow q10 q38 _)) 2)
   let q290 := Tropic.Op.inv q10 q42
   have q292 := Tropic.Lin.ofZero _ _ true q42 _ (@Tropic.Lin.rzNeg q10 q45 _ (@Tropic.Lin.radd q10 q45 q44 _ (@Tropic.spot_intro q10 q45 38 q44 45 rfl rfl) q43 _ (@Tropic.spot_intro q10 q45 39 q43 45 rfl rfl) q42 _
     (Tropic.spot_intro q10 q45 40 q42 45 rfl rfl) (@Tropic.Op.subRow q10 q42 q43)))
   have q293 := Tropic.Lin.ofGood _ _ _ q42 _ _ _ (Tropic.spot_intro q10 q45 39 q43 45 rfl rfl) (@Iff.mp _ _ (@Tropic.Step.inv_good q10 q43 q23 rfl _ _) (Classical.byContradiction q213))
   have q296 := fun (q294 : ¬Tropic.Good q10 true false q44) => Iff.mp (Tropic.Op.ltNot q10 q43 q42) (HB.lt (Slot.I s)) (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q42 q43) (@Tropic.Step.sign_cover q10 q44 q294))
   have q297 := Tropic.Lin.ofGood _ _ _ q42 _ _ _ (Tropic.spot_intro q10 q45 38 q44 45 rfl rfl) (Classical.byContradiction q296)
   have q298 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 39)) q293 (Tropic.Pack.spot (Nat.pow 45 38)) q297
   have q300 := fun (q291 : ¬Tropic.Good q10 true false q42) => Tropic.Lin.finish q10 q45 true q42 false (Tropic.Pack.spot (Nat.pow 45 40)) (Tropic.spot_intro q10 q45 40 q42 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 38)) (Tropic.Pack.spot (Nat.pow 45 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 40))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 39)) (Tropic.Pack.spot (Nat.pow 45 38))))
     (Tropic.Lin.plus _ _ _ _ _ q292 _ q298) 0 (@Tropic.checked q10 q45 _ 45 rfl rfl) q291
   have q301 := Iff.mpr (Tropic.Step.inv_good q10 q42 q290 rfl true false) (Classical.byContradiction q300)
   have q302 := Tropic.Step.prod_sign q10 q26 q290 q40 (Tropic.Op.divRow q10 q26 q42) false false q158 q301
   have q303 := fun (q289 : Tropic.Promo q10 false (Slot.nu s) q40) => Tropic.Step.promo_sign _ _ _ _ q289 q302
   have q304 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q45 37 q40 45 rfl rfl) q303
   have q305 := @Iff.mp _ (Tropic.Good q10 true true q41) (Tropic.Op.leSub q10 q40 (Slot.nu s)) (And.left (Slot.nu_bounds s))
   have q306 := Tropic.Lin.ofGood _ _ _ (Slot.nu s) _ _ _ (Tropic.spot_intro q10 q45 36 q41 45 rfl rfl) q305
   have q307 := Tropic.Lin.plus q10 q45 true (Slot.nu s) (Tropic.Pack.spot (Nat.pow 45 37)) q304 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 36))) q306
   have q308 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q45 _ _ _ (@Tropic.Lin.radd q10 q45 q41 _ (@Tropic.spot_intro q10 q45 36 q41 45 rfl rfl) _ _ q62 q40 _ (@Tropic.spot_intro q10 q45 37 q40 45 rfl rfl)
     (@Tropic.Op.subRow q10 q40 _))) _ q307
   have q310 := fun (q288 : ¬Tropic.Good q10 true false (Slot.nu s)) => Tropic.Lin.finish q10 q45 true (Slot.nu s) false (Tropic.Pack.spot (Nat.pow 45 13)) q62 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 36)) (Tropic.Pack.spot (Nat.pow 45 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 37)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 37)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 36))))) q308 0
     (@Tropic.checked q10 q45 _ 45 rfl rfl) q288
   have q311 := Tropic.Step.prod_sign q10 (Slot.t s) (Slot.nu s) q37 rfl false false (Classical.byContradiction q154) (Classical.byContradiction q310)
   have q312 := Tropic.Lin.ofGood _ _ _ (Slot.self s) false _ _ (Tropic.spot_intro q10 q45 34 q37 45 rfl rfl) q311
   have q313 := @Iff.mp _ (Tropic.Good q10 true true q39) (Tropic.Op.leSub q10 q38 (Slot.self s)) (@And.left _ _ (@Slot.self_bounds s))
   have q314 := Tropic.Lin.ofGood _ _ _ (Slot.self s) _ _ _ (Tropic.spot_intro q10 q45 35 q39 45 rfl rfl) q313
   have q315 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))) q314 2
   have q316 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 34)) q312 _ q315
   have q317 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true (Slot.self s) _ q287) _ q316
   have q319 := fun (q283 : ¬Tropic.Good q10 true false (Slot.self s)) => Tropic.Lin.finish q10 q45 true (Slot.self s) false (Tropic.Pack.spot (Nat.pow 45 29)) q52 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 45 33)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 34)) 1))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 35)) (Tropic.Pack.spot
     (Nat.pow 45 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 33)))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 34)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 35))) 2))) q317 1
     (@Tropic.checked q10 q45 _ 45 rfl rfl) q283
   have q320 := Tropic.Step.prod_sign q10 q12 (Slot.self s) q13 rfl false false (Classical.byContradiction q238) (Classical.byContradiction q319)
   have q332 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q10 q73)
   have q333 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q45 19 _ 45 rfl rfl) q332
   have q339 := Tropic.checked q10 q45 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 8)) 2)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 28)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8))) 2))) 45 rfl rfl
   have q340 := @Iff.mp (0 < Slot.t s) (¬Tropic.Good q10 true true (Slot.t s)) (Tropic.Op.ltNot q10 q31 (Slot.t s)) (Slot.t_pos s)
   have q342 := fun (q336 : ¬Tropic.Cmp q10 q19 (Slot.t s) q33) => have q337 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q45 28 q33 45 rfl rfl) q336 :); have q338 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q10 q45 _ _ _ q203) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 28))) q337 :);
     (Tropic.Lin.finish q10 q45 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 45 8)) q64 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 45 8)) 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 28)))) q338 1 q339 q340 :)
   have q343 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q342) q67
   have q344 := Tropic.Step.prod_nz q10 q33 q23 q34 (Tropic.Op.divRow q10 q33 q43) q343 q82
   have q345 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q45 28 q33 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 10 q23 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 30 q34 45 rfl rfl) (Tropic.Op.divRow q10 q33 q43) q344
   have q379 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q10 q45 16 _ 45 rfl rfl) (Tropic.Mag.rootMark q10 q21)
   have q380 := Tropic.Mag.ofUnit _ _ q21 _ q141
   have q384 := fun (q378 : Tropic.Cmp q10 q19 q3 q23) => have q381 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q45 q21 q19 q21 _ (Tropic.spot_intro q10 q45 7 q21 45 rfl rfl) _ _ (@Tropic.spot_intro q10 q45 16 _ 45 rfl rfl)
     (Tropic.Step.cost_lb q10 q21) (Tropic.Step.cmp_z _ _ _ _ q87) (@Tropic.Mag.twoMark q10 q21)) _ (@Tropic.Mag.plus q10 q45 q21 _ (@Tropic.Mag.weak q10 q45 q21 q19 q23 _ (Tropic.spot_intro q10 q45 10 q23 45 rfl rfl) q21 _
     (Tropic.spot_intro q10 q45 7 q21 45 rfl rfl) (Classical.byContradiction q134) q82 (@Tropic.Mag.twoMark q10 q21)) _ (@Tropic.Mag.weak q10 q45 q21 q19 q3 _ (Tropic.spot_intro q10 q45 18 q3 45 rfl rfl) q23 _
     (Tropic.spot_intro q10 q45 10 q23 45 rfl rfl) q378 (@Tropic.Step.cmp_z q10 q21 q3 q14 q140) (@Tropic.Mag.twoMark q10 q21))) :); have q382 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q380 _ q379) _ q381 :);
     have q383 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 18 q3 45 rfl rfl) q140 q55 _ q382 (@Tropic.checked q10 q45 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q383 :)
   have q385 := Tropic.Mag.strong _ _ q73 _ _ _ (Tropic.spot_intro q10 q45 10 q23 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 18 q3 45 rfl rfl) q384 q82
   have q402 := fun (q1 : ¬Grow q3 q7 1) => have q168 := (Tropic.Mag.strong _ _ q167 _ _ _ (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 2 q7 45 rfl rfl) q1 q55 :); have q328 := (fun
     (q49 : Tropic.Cmp q10 q19 q7 q20) => have q75 := (Tropic.Step.cmp_link _ _ _ _ q49 (Tropic.Step.cmp_z q10 q3 q7 q14 q1) :); have q107 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q106 2) _ (@Tropic.Mag.plus q10 q45 q73 _
     (@Tropic.Mag.weak q10 q45 q73 q19 q7 _ (Tropic.spot_intro q10 q45 2 q7 45 rfl rfl) q20 _ (Tropic.spot_intro q10 q45 4 q20 45 rfl rfl) q49 (Tropic.Step.cmp_z q10 q3 q7 q14 q1) (Tropic.Mag.twoMark q10 q73)) _
     (@Tropic.Mag.times q10 q45 q73 _ (@Tropic.Mag.weak q10 q45 q73 q19 q25 _ (Tropic.spot_intro q10 q45 11 q25 45 rfl rfl) q12 _ (Tropic.spot_intro q10 q45 17 q12 45 rfl rfl) q105 q70 (Tropic.Mag.twoMark q10 q73)) 2)) :); have q162 := (fun
     (q61 : Tropic.Promo q10 true q20 q27) => have q76 := (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.promo_cmp _ _ _ _ q61) q75 :); have q77 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q45 12 q26 45 rfl rfl) _ _ q62 _ _
     (Tropic.spot_intro q10 q45 14 q27 45 rfl rfl) rfl q76 :); have q78 := (Tropic.Mag.plus _ _ _ _ q74 _ (Tropic.Mag.ofUnit _ _ q73 _ q77) :); have q79 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q45 _ _
     (@Tropic.Mag.negUnit q10 q45 _ (@Tropic.Mag.ofOne q10 q45 _ (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl)))) _ q78 :); have q108 := (Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q10 q45 4 q20 45 rfl rfl) _ _
     (Tropic.spot_intro q10 q45 14 q27 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q61) q75 (Tropic.Mag.twoMark q10 q73) :); have q112 := (fun (q109 : Tropic.Good q10 false false (Slot.nu s)) => have q110 := (Tropic.Step.prod_right q10 q26
     (Slot.nu s) q27 rfl q109 :); (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.promo_cmp _ _ _ _ q61) q75 q110 :) :); have q145 := (fun (q63 : Tropic.Cmp q10 q19 (Slot.nu s) q28) => have q113 := (Tropic.Mag.weak _ _ _ _ _ _ q62 _ _
     (Tropic.spot_intro q10 q45 15 q28 45 rfl rfl) q63 q112 (Tropic.Mag.twoMark q10 q73) :); have q137 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q108 _ q113) _ q136 :); have q138 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q79 _ q90) _ (Tropic.Mag.plus _ _ _ _ q107 _ q137) :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 2 q7 45 rfl rfl) q1 q55 _ q138
     (@Tropic.checked q10 q45 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q139 q143) :) :); have q146 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q45 15 q28 45 rfl rfl) q145 :);
     have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) q146 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))) q148 :); have q150 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q45 _ _ _
     (@Tropic.Lin.radd q10 q45 q30 _ (@Tropic.spot_intro q10 q45 22 q30 45 rfl rfl) q28 _ (@Tropic.spot_intro q10 q45 15 q28 45 rfl rfl) _ _ q62 (@Tropic.Op.subRow q10 _ q28))) _ q149 :); have q160 := (fun (q151 : Tropic.Good q10 true true
     (Slot.nu s)) => have q159 := (Tropic.Step.prod_sign q10 q26 (Slot.nu s) q27 rfl false true q158 q151 :); (Tropic.Step.promo_sign _ _ _ _ q61 q159 :) :); (Tropic.Lin.finish q10 q45 true (Slot.nu s) true (Tropic.Pack.spot
     (Nat.pow 45 13)) q62 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 22)) (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 13)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 22))))) q150 0 (@Tropic.checked q10 q45 _ 45 rfl rfl) q160 :) :); have q163 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q10 q45 14 q27 45 rfl rfl) q162 :); have q164 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 25)) q60 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14))) q163 :); have q165 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q20 _ q58) _ q164 :); have q169 := (Tropic.Mag.weak q10 q45 q167 q19 q7 (Tropic.Pack.spot (Nat.pow 45 2)) (Tropic.spot_intro q10 q45 2 q7 45 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 45 4))
     (Tropic.spot_intro q10 q45 4 q20 45 rfl rfl) q49 (Tropic.Step.cmp_z q10 q3 q7 q14 q1) (Tropic.Mag.twoMark q10 q167) :); have q173 := (fun (q166 : Tropic.Promo q10 true q20 (max (-q27 - q7) 0)) =>
     have q170 := (Tropic.Mag.weak _ _ _ q19 _ _ (Tropic.spot_intro q10 q45 4 q20 45 rfl rfl) _ _ (@Tropic.spot_intro q10 q45 23 _ 45 rfl rfl) (@Tropic.Step.promo_cmp q10 q20 _ _ q166) q75 (Tropic.Mag.twoMark q10 q167) :);
     have q171 := (Tropic.Mag.plus _ _ _ _ q168 _ (Tropic.Mag.plus _ _ _ _ q169 _ q170) :); have q172 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 q45 23 _ 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl)
     (@Iff.mp _ _ (@Iff.refl _) (@Ticket.rent_lower z s x _ q6)) (@Tropic.Step.cmp_link q10 q19 q20 _ (@Tropic.Step.promo_cmp q10 q20 _ _ q166) q75) _ q171 (@Tropic.checked q10 q45 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q172 :) :);
     have q174 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (@Tropic.spot_intro q10 q45 23 _ 45 rfl rfl) q173 :); have q182 := (fun (q179 : Tropic.Good q10 true false q20) => have q180 := (Tropic.Step.sign_zero _ _ q179 (@Iff.mp _ _
     (@Tropic.Op.leSub q10 q7 q16) (@Iff.mp _ _ (@RTrop.le q5 _ _) (@Ticket.rent_upper z s x _ q6))) :); (Tropic.Step.cmp_link _ _ _ _ q49 (Tropic.Step.cmp_z q10 q3 q7 q14 q1) q180 :) :); have q184 := (fun
     (q56 : ¬Tropic.Promo q10 true q20 q16) => have q175 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q45 5 q16 45 rfl rfl) q56 :); have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 27)) q176
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5))) q175 :); have q178 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) q174 _ q177 :); (Tropic.Lin.finish q10 q45 true q20 false (Tropic.Pack.spot
     (Nat.pow 45 4)) (Tropic.spot_intro q10 q45 4 q20 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 24)) (Tropic.Pack.spot
     (Nat.pow 45 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 26)) (Tropic.Pack.spot (Nat.pow 45 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 24)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 27)) (Tropic.Pack.spot (Nat.pow 45 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot (Nat.pow 45 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 14)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 23))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 5)))))) (Tropic.Lin.plus _ _ _ _ _ q165 _ q178) 0
     (@Tropic.checked q10 q45 _ 45 rfl rfl) q182 :) :); have q185 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q184) :); have q242 := (fun (q51 : Tropic.Promo q10 true q16 q13) => have q186 := (Tropic.Step.cmp_link _ q19 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q51) (Tropic.Step.cmp_link _ q19 _ _ q185 q75) :); have q187 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q45 17 q12 45 rfl rfl) _ _ q52 _ _
     (Tropic.spot_intro q10 q45 1 q13 45 rfl rfl) rfl q186 :); have q188 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q73 _ q187) _ q89 :); have q193 := (fun (q190 : Tropic.Good q10 false false (Slot.self s)) =>
     have q191 := (Tropic.Step.prod_right q10 q12 (Slot.self s) q13 rfl q190 :); (Tropic.Step.cmp_link _ q19 _ _ (Tropic.Step.promo_cmp _ _ _ _ q51) (Tropic.Step.cmp_link _ q19 _ _ q185 q75) q191 :) :); have q229 := (fun
     (q53 : Tropic.Promo q10 true (Slot.self s) q35) => have q196 := (fun (q189 : Tropic.Good q10 false false q34) => have q194 := (Tropic.Step.prod_right q10 (Slot.t s) q34 q35 rfl q189 :); (Tropic.Step.cmp_link _ q19 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q53) q193 q194 :) :); have q197 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q10 q45 28 q33 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 10 q23 45 rfl rfl) _ _
     (Tropic.spot_intro q10 q45 30 q34 45 rfl rfl) (Tropic.Op.divRow q10 q33 q43) q196 :); have q198 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q73 _ q197) _ (@Tropic.Mag.ofUnit q10 q45 q73 _ (@Tropic.Mag.ofMul q10 q45 _ _ q64 q34 _
     (Tropic.spot_intro q10 q45 30 q34 45 rfl rfl) q35 _ (Tropic.spot_intro q10 q45 31 q35 45 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q19 _ q35 (Tropic.Step.promo_cmp _ _ _ _ q53) q193))) :); have q199 := (Tropic.Mag.plus _ _ _ _ q188 _
     (Tropic.Mag.plus _ _ _ _ q106 _ q198) :); have q200 := (Tropic.Mag.weak _ _ _ q19 _ _ q52 _ _ (Tropic.spot_intro q10 q45 31 q35 45 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q53) q193 (Tropic.Mag.twoMark q10 q73) :); have q216 := (fun
     (q210 : Tropic.Good q10 true true q33) => have q214 := (Tropic.Step.prod_sign q10 q33 q23 q34 (Tropic.Op.divRow q10 q33 q43) true false q210 (Classical.byContradiction q213) :); have q215 := (Tropic.Step.prod_sign q10
     (Slot.t s) q34 q35 rfl false true (Classical.byContradiction q154) q214 :); (Tropic.Step.promo_sign _ _ _ _ q53 q215 :) :); have q218 := (fun (q201 : ¬Tropic.Cmp q10 q19 q33 q21) => have q205 := (Tropic.Lin.ofSmall _ _ true _ true _ _
     (Tropic.spot_intro q10 q45 7 q21 45 rfl rfl) q201 :); have q206 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))) q205 2 :); have q209 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q33 _ q204) _ (Tropic.Lin.plus _ _ _ _ _ q206 _ q208) :); (Tropic.Lin.finish q10 q45 true q33 true (Tropic.Pack.spot (Nat.pow 45 28)) (Tropic.spot_intro q10 q45 28 q33 45 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 8)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 8)) 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))) 2)
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) 2))) q209 0 (@Tropic.checked q10 q45 _ 45 rfl rfl) q216 :) :); have q223 := (fun (q219 : Tropic.Good q10 false false q33) =>
     have q220 := (Tropic.Step.prod_left q10 q33 q23 q34 (Tropic.Op.divRow q10 q33 q43) q219 :); have q221 := (Tropic.Step.prod_right q10 (Slot.t s) q34 q35 rfl q220 :); (Tropic.Step.cmp_link _ q19 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q53) q193 q221 :) :); have q224 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q45 28 q33 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 7 q21 45 rfl rfl) (Classical.byContradiction q218) q223
     (Tropic.Mag.twoMark q10 q73) :); have q225 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q45 q73 _ (@Tropic.Mag.weak q10 q45 q73 q19 q20 _ (Tropic.spot_intro q10 q45 4 q20 45 rfl rfl) q16 _
     (Tropic.spot_intro q10 q45 5 q16 45 rfl rfl) q185 q75 (Tropic.Mag.twoMark q10 q73)) _ (@Tropic.Mag.weak q10 q45 q73 q19 q16 _ (Tropic.spot_intro q10 q45 5 q16 45 rfl rfl) q13 _ (Tropic.spot_intro q10 q45 1 q13 45 rfl rfl)
     (Tropic.Step.promo_cmp _ _ _ _ q51) (Tropic.Step.cmp_link _ q19 _ _ q185 q75) (Tropic.Mag.twoMark q10 q73))) _ (Tropic.Mag.plus _ _ _ _ q200 _ q224) :); have q226 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q45 q73 _
     (@Tropic.Mag.weak q10 q45 q73 q19 q7 _ (Tropic.spot_intro q10 q45 2 q7 45 rfl rfl) q20 _ (Tropic.spot_intro q10 q45 4 q20 45 rfl rfl) q49 (Tropic.Step.cmp_z q10 q3 q7 q14 q1) (Tropic.Mag.twoMark q10 q73)) _
     (@Tropic.Mag.plus q10 q45 q73 _ q123 _ q135)) _ q225 :); have q227 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 2 q7 45 rfl rfl) q1 q55 _
     (Tropic.Mag.plus _ _ _ _ q199 _ q226) (@Tropic.checked q10 q45 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q227 q143) :) :); have q230 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q10 q45 31 q35 45 rfl rfl) q229 :); have q233 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q230 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 32))) q232 :);
     have q234 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q45 _ _ _ (@Tropic.Lin.radd q10 q45 q36 _ (@Tropic.spot_intro q10 q45 32 q36 45 rfl rfl) q35 _ (@Tropic.spot_intro q10 q45 31 q35 45 rfl rfl) _ _ q52
     (@Tropic.Op.subRow q10 _ q35))) _ q233 :); have q240 := (fun (q235 : Tropic.Good q10 true true (Slot.self s)) => have q239 := (Tropic.Step.prod_sign q10 q12 (Slot.self s) q13 rfl false true (Classical.byContradiction q238) q235 :);
     (Tropic.Step.promo_sign _ _ _ _ q51 q239 :) :); (Tropic.Lin.finish q10 q45 true (Slot.self s) true (Tropic.Pack.spot (Nat.pow 45 29)) q52 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 32))
     (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 32))))) q234 0
     (@Tropic.checked q10 q45 _ 45 rfl rfl) q240 :) :); have q243 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q45 1 q13 45 rfl rfl) q242 :); have q247 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q184) :);
     have q249 := (fun (q50 : ¬Tropic.Promo q10 false q16 q17) => have q244 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q45 3 q17 45 rfl rfl) q50 :); have q245 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 45 1))) q243 (Tropic.Pack.spot (Nat.pow 45 3)) q244 :); have q246 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q45 _ q16 _ (Tropic.Lin.rzNeg _ _ _ q47)) _ q245 :); (Tropic.Lin.finish q10 q45 true q16 true
     (Tropic.Pack.spot (Nat.pow 45 5)) (Tropic.spot_intro q10 q45 5 q16 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.spot (Nat.pow 45 3)))) q246 0 (@Tropic.checked q10 q45 _ 45 rfl rfl) q247 :) :);
     have q255 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q249) :); have q256 := (Tropic.Step.cmp_link _ q19 _ _ q255 (Tropic.Step.cmp_link _ q19 _ _ q185 q75) :); have q260 := (fun (q258 : q7 = q16) =>
     Tropic.Step.cmp_link _ _ _ _ q49 (Tropic.Step.cmp_z q10 q3 q7 q14 q1) (@Iff.mp _ _ (@Tropic.Op.eqSub q10 q7 q16) q258) :); have q261 := (Tropic.Op.impApp _ _ (@Scale.R.gap q5 _ _) (Iff.mpr (@Iff.refl _) q260) :); have q263 := (fun
     (q257 : ¬Tropic.Cmp q10 q11 q14 q20) => @Iff.mp _ (¬¬Grow q11 1 (q7 - q16)) (@Iff.refl _) q261 (@Iff.mpr _ _ (@Iff.refl _) q257) :); have q264 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl) _ _
     (Tropic.spot_intro q10 q45 4 q20 45 rfl rfl) (Classical.byContradiction q263) q55 (Tropic.Mag.rootMark q10 q11) :); have q265 := (Tropic.Mag.plus _ _ _ _ q264 _ (@Tropic.Mag.plus q10 q45 q11 _ (@Tropic.Mag.weak q10 q45 q11 q19 q20 _
     (Tropic.spot_intro q10 q45 4 q20 45 rfl rfl) q16 _ (Tropic.spot_intro q10 q45 5 q16 45 rfl rfl) q185 q75 (@Tropic.Mag.twoMark q10 q11)) _ (@Tropic.Mag.weak q10 q45 q11 q19 q16 _ (Tropic.spot_intro q10 q45 5 q16 45 rfl rfl) q17 _
     (Tropic.spot_intro q10 q45 3 q17 45 rfl rfl) q255 (Tropic.Step.cmp_link _ q19 _ _ q185 q75) (@Tropic.Mag.twoMark q10 q11))) :); have q267 := (fun (q254 : ¬Tropic.Cmp q10 q11 q14 q17) => have q266 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q10 q45 3 q17 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl) q254 q256 _ q265 (@Tropic.checked q10 q45 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q266 :) :); have q269 := (fun
     (q253 : Tropic.Cmp q10 q11 q13 q14) => @Iff.mp _ (¬Tropic.Cmp q10 q11 q14 q17) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q5 q13) q253) (Classical.byContradiction q267) :); have q271 := (fun
     (q252 : Tropic.Promo q10 true q13 q7) => have q270 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 1 q13 45 rfl rfl) q269 q55 _ (@Tropic.Mag.plus q10 q45 q11 _
     (@Tropic.Mag.weak q10 q45 q11 q11 q7 _ (Tropic.spot_intro q10 q45 2 q7 45 rfl rfl) q14 _ (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl) (@Scale.R.mod q5 _) (Tropic.Step.cmp_z q10 q3 q7 q14 q1) (Tropic.Mag.rootMark q10 q11)) _
     (@Tropic.Mag.weak q10 q45 q11 q19 q13 _ (Tropic.spot_intro q10 q45 1 q13 45 rfl rfl) q7 _ (Tropic.spot_intro q10 q45 2 q7 45 rfl rfl) (@Tropic.Step.promo_cmp q10 q13 q7 _ q252) (@Tropic.Step.cmp_z q10 q11 q13 q14 q269)
     (@Tropic.Mag.twoMark q10 q11))) (@Tropic.checked q10 q45 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q270 :) :); have q272 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q45 2 q7 45 rfl rfl) q271 :);
     have q273 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q45 _ q13 _ (@Tropic.Lin.rzPlus q10 q45 _ (@Tropic.Lin.rzNeg q10 q45 _ q46) _ q47)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))) q272 :);
     have q275 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q45 5 q16 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl) (@Scale.R.mod q5 _) (Tropic.Step.cmp_link _ q19 _ _ q185 q75) (Tropic.Mag.rootMark q10 q11) :);
     have q278 := (fun (q274 : Tropic.Cmp q10 q19 q13 q20) => have q276 := (Tropic.Mag.plus _ _ _ _ q275 _ (@Tropic.Mag.plus q10 q45 q11 _ (@Tropic.Mag.weak q10 q45 q11 q19 q13 _ (Tropic.spot_intro q10 q45 1 q13 45 rfl rfl) q20 _
     (Tropic.spot_intro q10 q45 4 q20 45 rfl rfl) q274 (@Tropic.Step.cmp_z q10 q11 q13 q14 q269) (@Tropic.Mag.twoMark q10 q11)) _ (@Tropic.Mag.weak q10 q45 q11 q19 q20 _ (Tropic.spot_intro q10 q45 4 q20 45 rfl rfl) q16 _
     (Tropic.spot_intro q10 q45 5 q16 45 rfl rfl) q185 q75 (@Tropic.Mag.twoMark q10 q11))) :); have q277 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl) _ _
     (Tropic.spot_intro q10 q45 1 q13 45 rfl rfl) q269 q55 _ q276 (@Tropic.checked q10 q45 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q277 :) :); have q279 := (Tropic.Lin.ofSmall _ _ true _ false _ _
     (Tropic.spot_intro q10 q45 4 q20 45 rfl rfl) q278 :); have q322 := (fun (q282 : Tropic.Good q10 true true q13) => Tropic.Step.cmp_z _ _ _ _ q269 (Tropic.Step.sign_zero _ _ q320 q282) :); have q324 := (fun
     (q251 : ¬Tropic.Promo q10 true q13 q17) => have q280 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q45 3 q17 45 rfl rfl) q251 :); have q281 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 45 4)) q279
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 3))) q280 :); (Tropic.Lin.finish q10 q45 true q13 true (Tropic.Pack.spot (Nat.pow 45 1)) (Tropic.spot_intro q10 q45 1 q13 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot (Nat.pow 45 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 45 3)) (Tropic.Pack.spot (Nat.pow 45 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 3))))) (Tropic.Lin.plus _ _ _ _ _ q273 _ q281) 0 (@Tropic.checked q10 q45 _ 45 rfl rfl) q322 :) :); have q326 := (fun (q250 : ¬Tropic.Good q10 true false q17) => Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q324) (Tropic.Step.sign_cover _ _ q250) :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q249) (Classical.byContradiction q326) :) :); have q329 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q10 q45 4 q20 45 rfl rfl) q328 :); have q330 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q7 _ q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4))) q329 :); have q390 := (fun
     (q331 : Tropic.Cmp q10 q19 q7 q13) => have q334 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q45 q73 q19 q3 _ (Tropic.spot_intro q10 q45 18 q3 45 rfl rfl) _ _ (@Tropic.spot_intro q10 q45 19 _ 45 rfl rfl)
     (@Tropic.Step.cost_lb q10 q3) (@Tropic.Step.cmp_z q10 q21 q3 q14 q140) (Tropic.Mag.twoMark q10 q73)) _ (@Tropic.Mag.ofUnit q10 q45 q73 _ (@Tropic.Mag.ofMul q10 q45 q12 _ (Tropic.spot_intro q10 q45 17 q12 45 rfl rfl) _ _ q52 q13 _
     (Tropic.spot_intro q10 q45 1 q13 45 rfl rfl) rfl (@Tropic.Step.cmp_link q10 q19 q7 q13 q331 (Tropic.Step.cmp_z q10 q3 q7 q14 q1)))) :); have q335 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q333 _ q334) _
     (@Tropic.Mag.plus q10 q45 q73 _ (@Tropic.Mag.times q10 q45 q73 _ q86 2) _ (@Tropic.Mag.plus q10 q45 q73 _ (@Tropic.Mag.times q10 q45 q73 _ q88 2) _ q106)) :); have q346 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q10 q45 2 q7 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 1 q13 45 rfl rfl) q331 (Tropic.Step.cmp_z q10 q3 q7 q14 q1) (Tropic.Mag.twoMark q10 q73) :); have q347 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q10 q45 q73 _ (@Tropic.Mag.ofMul q10 q45 _ _ q64 q34 _ (Tropic.spot_intro q10 q45 30 q34 45 rfl rfl) q35 _ (Tropic.spot_intro q10 q45 31 q35 45 rfl rfl) rfl
     (@Tropic.Step.prod_nz q10 _ q34 q35 rfl q67 q344))) _ q346 :); have q348 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q73 _ q345) _ q347 :); have q357 := (fun (q353 : Tropic.Good q10 true true (Slot.self s)) =>
     have q354 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q319) q353 :); have q355 := (Tropic.Step.prod_right q10 q12 (Slot.self s) q13 rfl q354 :); (Tropic.Step.cmp_link _ _ _ _ q331
     (Tropic.Step.cmp_z q10 q3 q7 q14 q1) q355 :) :); have q359 := (fun (q349 : ¬Tropic.Promo q10 true (Slot.self s) q35) => have q350 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q10 q45 31 q35 45 rfl rfl) q349 :);
     have q351 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) q350 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 32))) q232 :); have q352 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q10 q45 _ _ _
     (@Tropic.Lin.radd q10 q45 q36 _ (Tropic.spot_intro q10 q45 32 q36 45 rfl rfl) q35 _ (Tropic.spot_intro q10 q45 31 q35 45 rfl rfl) _ _ q52 (@Tropic.Op.subRow q10 _ q35))) _ q351 :); (Tropic.Lin.finish q10 q45 true (Slot.self s) true
     (Tropic.Pack.spot (Nat.pow 45 29)) q52 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 32)) (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 29))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 32))))) q352 0 (@Tropic.checked q10 q45 _ 45 rfl rfl) q357 :) :); have q360 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q359) :); have q364 := (fun (q361 : Tropic.Good q10 false false (Slot.self s)) => have q362 := (Tropic.Step.prod_right q10 q12 (Slot.self s) q13 rfl q361 :); (Tropic.Step.cmp_link _ _ _ _ q331
     (Tropic.Step.cmp_z q10 q3 q7 q14 q1) q362 :) :); have q365 := (Tropic.Mag.weak _ _ _ q19 _ _ q52 _ _ (Tropic.spot_intro q10 q45 31 q35 45 rfl rfl) q360 q364 (Tropic.Mag.twoMark q10 q73) :); have q374 := (fun
     (q370 : Tropic.Good q10 true true q33) => have q371 := (Tropic.Step.prod_sign q10 q33 q23 q34 (Tropic.Op.divRow q10 q33 q43) true false q370 (Classical.byContradiction q213) :); have q372 := (Tropic.Step.prod_sign q10
     (Slot.t s) q34 q35 rfl false true (Classical.byContradiction q154) q371 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q359) q372 :) :); have q376 := (fun (q366 : ¬Tropic.Cmp q10 q19 q33 q21) =>
     have q367 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q45 7 q21 45 rfl rfl) q366 :); have q368 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))) q367 2 :);
     have q369 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q33 _ q204) _ (Tropic.Lin.plus _ _ _ _ _ q368 _ q208) :); (Tropic.Lin.finish q10 q45 true q33 true (Tropic.Pack.spot (Nat.pow 45 28))
     (Tropic.spot_intro q10 q45 28 q33 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 6)) (Tropic.Pack.spot (Nat.pow 45 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 45 8)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 45 8)) 2))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 7))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 6))) 2))) q369 0 (@Tropic.checked q10 q45 _ 45 rfl rfl) q374 :) :);
     have q377 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q45 28 q33 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 7 q21 45 rfl rfl) (Classical.byContradiction q376) q343 (Tropic.Mag.twoMark q10 q73) :);
     have q386 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q123 _ q365) _ (Tropic.Mag.plus _ _ _ _ q377 _ q385) :); have q387 := (Tropic.Mag.plus _ _ _ _ q335 _ (Tropic.Mag.plus _ _ _ _ q348 _ q386) :);
     have q388 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl) _ _ (Tropic.spot_intro q10 q45 2 q7 45 rfl rfl) q1 q55 _ q387 (@Tropic.checked q10 q45 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q388 q143) :) :); have q391 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q45 1 q13 45 rfl rfl) q390 :); have q395 := (fun (q18 : ¬Tropic.Cmp q10 q19 q7 q17) =>
     have q392 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q45 3 q17 45 rfl rfl) q18 :); have q393 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))) q391 (Tropic.Pack.spot
     (Nat.pow 45 3)) q392 :); (Tropic.Lin.finish q10 q45 false q7 true (Tropic.Pack.spot (Nat.pow 45 2)) (@Tropic.spot_intro q10 _ 2 q7 45 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 45 4)) (Tropic.Pack.spot (Nat.pow 45 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 45 3)) (Tropic.Pack.spot
     (Nat.pow 45 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 45 1))) (Tropic.Pack.spot (Nat.pow 45 3))))
     (Tropic.Lin.plus _ _ _ _ _ q330 _ q393) 0 (@Tropic.checked q10 q45 _ 45 rfl rfl) (Tropic.Step.cmp_z q10 q3 q7 q14 q1) :) :); have q396 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q395)
     (Tropic.Step.cmp_z q10 q3 q7 q14 q1) :); have q398 := (fun (q15 : ¬Tropic.Cmp q10 q11 q14 q17) => have q397 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q10 _ 3 q17 45 rfl rfl) _ _
     (@Tropic.spot_intro q10 _ 0 q14 45 rfl rfl) q15 q396 _ (@Tropic.Mag.plus q10 q45 q11 _ (@Tropic.Mag.strong q10 q45 q11 q3 q14 _ (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl) q7 _ (Tropic.spot_intro q10 q45 2 q7 45 rfl rfl) q1 q55) _
     (@Tropic.Mag.weak q10 q45 q11 q19 q7 _ (Tropic.spot_intro q10 q45 2 q7 45 rfl rfl) q17 _ (Tropic.spot_intro q10 q45 3 q17 45 rfl rfl) (Classical.byContradiction q395) (Tropic.Step.cmp_z q10 q3 q7 q14 q1) (@Tropic.Mag.twoMark q10 q11)))
     (@Tropic.checked q10 q45 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q397 :) :); have q400 := (fun (q8 : Tropic.Cmp q10 q11 q13 q14) => @Iff.mp _ (¬Tropic.Cmp q10 q11 q14 q17) (@Iff.refl _) (@Tropic.Op.impApp _ _
     (@Scale.res_approx q5 q13) q8) (Classical.byContradiction q398) :); have q401 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 45 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 45 rfl rfl) q400 q55 _
     (@Tropic.Mag.plus q10 q45 q11 _ (@Tropic.Mag.weak q10 q45 q11 q11 q7 _ (Tropic.spot_intro q10 q45 2 q7 45 rfl rfl) q14 _ (Tropic.spot_intro q10 q45 0 q14 45 rfl rfl) (@Scale.R.mod q5 _) (Tropic.Step.cmp_z q10 q3 q7 q14 q1)
     (Tropic.Mag.rootMark q10 q11)) _ (@Tropic.Mag.strong q10 q45 q11 q19 q13 _ (Tropic.spot_intro q10 q45 1 q13 45 rfl rfl) q7 _ (Tropic.spot_intro q10 q45 2 q7 45 rfl rfl) q390 (@Tropic.Step.cmp_z q10 q11 q13 q14 q400)))
     (@Tropic.checked q10 q45 _ 45 rfl rfl) :); (Tropic.Mag.finish _ _ q401 :)
   exact Classical.byContradiction q402)

set_option maxHeartbeats 4000000 in
theorem room (hs : z.Live s) :
    peak z s + 3 * z.floorWide ≤ z.d.v^2 := by
  have h := maximize hs (here_start z)
  unfold Here.rate Scale.res' at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := peak z s
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q4 := z.toParams
   let q5 := floorWide q4
   let q6 := q2 + 3 * q5
   let q7 := Scale.v (Params.d q4)
   let q8 := q7 ^ 2
   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q11 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q10 }
   let q12 := q4.toSettings
   let q13 := q12.G
   let q14 := Scale.v q13
   let q15 := q2 / q7
   let q16 := Tropic.Step.one q11
   let q17 := Scale.v q12.h
   have q18 := @Iff.mp _ (¬Tropic.Cmp q11 q17 q14 q16) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q12))
   have q19 := Tropic.Step.cmp_link q11 (Scale.v q12.sharp) q14 q16 (@And.right _ _ (@Settings.on_sharp q12)) (Tropic.Step.cmp_z _ _ _ _ q18)
   let q20 := Scale.v q12.u
   have q21 := @Iff.mp _ (¬Tropic.Cmp q11 q20 q7 q16) (@Iff.refl _) (@And.left _ _ (@gaps_d q4))
   let q22 := Scale.res q13 q15
   let q23 := Scale.R.val q22
   let q24 := q15 - q23
   let q25 := Tropic.Op.inv q11 q7
   let q26 := Tropic.Op.sub q11 q5 q2
   let q27 := Tropic.Op.sub q11 q5 q16
   let q28 := Tropic.Op.sub q11 q2 q8
   have q29 := Here.ticket (here_peak z s) hs
   let q30 := Scale.R.val (Ticket.rent q29)
   have q31 := Here.ticket (here_start z) hs
   let q32 := Ticket.rent q31
   let q33 := q5 / q7
   let q34 := Scale.res q13 q33
   let q35 := Scale.R.val (q32 - q34) - Scale.R.val (Ticket.rent q29 - q22)
   let q36 := max q35 0
   let q37 := Scale.R.val q32
   let q38 := Scale.R.val q34
   let q39 := q37 - q38
   let q40 := Tropic.Op.sub q11 q36 q35
   let q41 := Tropic.Step.zero q11
   let q42 := Tropic.Op.sub q11 q36 q41
   have q43 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q44 := Tropic.Op.sub q11 2 q7
   let q45 := q33 - q38
   let q46 : (Tropic.Basis q11) := { base := 31, env := Tropic.fork q11 17 (Tropic.fork q11 8 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q24) fun h => q16) (Tropic.fork q11 2 (fun h => q7) fun h => q8))
                                       (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => q25) fun h => q2) (Tropic.fork q11 6 (fun h => q15) (Tropic.fork q11 7 (fun h => q26) fun h => Tropic.Step.cost q11 q7)))) (Tropic.fork q11 12
                                       (Tropic.fork q11 10 (Tropic.fork q11 9 (fun h => q12.bar) fun h => q17) (Tropic.fork q11 11 (fun h => Tropic.Step.cost q11 q17) fun h => q14)) (Tropic.fork q11 14 (Tropic.fork q11 13 (fun h =>
                                       Tropic.Step.cost q11 q14) fun h => q5) (Tropic.fork q11 15 (fun h => q27) (Tropic.fork q11 16 (fun h => q28) fun h => 3 * q5))))) (Tropic.fork q11 26 (Tropic.fork q11 21 (Tropic.fork q11 19
     (Tropic.fork q11 18 (fun h => q6) fun h => Tropic.Op.sub q11 q6 q8) (Tropic.fork q11 20 (fun h => Tropic.Step.cost q11 q5) fun h => q23)) (Tropic.fork q11 23 (Tropic.fork q11 22 (fun h => q30) fun h => q36) (Tropic.fork q11 24
     (fun h => q30 - q23) (Tropic.fork q11 25 (fun h => q35) fun h => q39)))) (Tropic.fork q11 30 (Tropic.fork q11 28 (Tropic.fork q11 27 (fun h => q40) fun h => q42) (Tropic.fork q11 29 (fun h => q41) fun h => 2)) (Tropic.fork q11 32
     (Tropic.fork q11 31 (fun h => q44) fun h => q37) (Tropic.fork q11 33 (fun h => q38) (Tropic.fork q11 34 (fun h => q33) fun h => q45))))) }
   have q47 := Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 3 q8 31 rfl rfl) _ (@Eq.refl (Hy ℝ) q8) (Tropic.Step.cmp_z _ _ _ _ q21)
   let q48 := Scale.v q12.r
   let q49 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q14 q7) q48) q17
   have q50 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q11 q49 _ q48 (@Tropic.Mag.leftMark q11 q49 _ q17 (@Tropic.Mag.rootMark q11 q49)))
   have q51 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q46 8 _ 31 rfl rfl) q50
   have q52 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q49 _ q47) _ q51
   have q53 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ (@Tropic.Mag.ofOne q11 _ _ (@Tropic.spot_intro q11 _ 1 q16 31 rfl rfl))) _ q52
   have q54 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 4 q25 31 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q21)
   have q55 := Tropic.Mag.ofUnit _ _ q49 _ (Tropic.Mag.negUnit _ _ _ q54)
   have q56 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q11 q46 q49 _ q7 _ (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q46 8 _ 31 rfl rfl) (@Tropic.Step.cost_lb q11 q7) (Tropic.Step.cmp_z _ _ _ _ q21)
     (@Tropic.Mag.twoMark q11 q49)) _ q55
   have q58 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 5 q2 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 14 q5 31 rfl rfl) (Tropic.Op.subRow q11 q5 q2)
   have q59 := Tropic.Lin.rzPlus _ _ _ q58 _ (@Tropic.Lin.rzNeg q11 q46 _ (@Tropic.Lin.radd q11 q46 q27 _ (@Tropic.spot_intro q11 q46 15 q27 31 rfl rfl) q16 _ (@Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) q5 _
     (Tropic.spot_intro q11 q46 14 q5 31 rfl rfl) (@Tropic.Op.subRow q11 q5 q16)))
   have q62 := fun (q60 : ¬Tropic.Good q11 true false q16) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q60)
   have q63 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) (Classical.byContradiction q62)
   have q64 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q59) (Tropic.Pack.spot (Nat.pow 31 1)) q63
   have q68 := fun (q66 : ¬Tropic.Good q11 true false q27) => @Iff.mp (1 < q5) _ (Tropic.Op.ltNot q11 q16 q5) (@And.left _ _ (@gaps_floorWide q4)) (@Iff.mpr _ _ (@Tropic.Op.leSub q11 q5 q16) (@Tropic.Step.sign_cover q11 q27 q66))
   have q69 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q11 q46 15 q27 31 rfl rfl) (Classical.byContradiction q68)
   let q73 := Tropic.Step.two q11
   have q74 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q46 15 q27 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 14 q5 31 rfl rfl) (Tropic.Op.subRow q11 q5 q16)
   have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q46 _ (@Tropic.Lin.radd q11 q46 q28 _ (@Tropic.spot_intro q11 q46 16 q28 31 rfl rfl) q8 _ (Tropic.spot_intro q11 q46 3 q8 31 rfl rfl) q2 _
     (Tropic.spot_intro q11 q46 5 q2 31 rfl rfl) (@Tropic.Op.subRow q11 q2 q8))) _ q74
   have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q46 _ q58) _ q75
   have q78 := @Iff.mp _ (¬Tropic.Cmp q11 q5 q7 q16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q4)))
   have q79 := Tropic.Mag.strong _ _ q5 _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) q78 q19
   have q82 := fun (q80 : Tropic.Good q11 false false q8) => Tropic.Step.cmp_z _ _ _ _ q21 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q11 q7 q8 1 (@Eq.refl (Hy ℝ) q8)) q80)
   have q86 := fun (q77 : Tropic.Cmp q11 q73 q8 q16) => have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q46 3 q8 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) q77 q82 (Tropic.Mag.twoMark q11 q5) :);
     have q84 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q46 q5 _ (@Tropic.Mag.ofUnit q11 q46 q5 _ (@Tropic.Mag.ofOne q11 q46 _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl))) _ (@Tropic.Mag.ofUnit q11 q46 q5 _
     (@Tropic.Mag.negUnit q11 q46 _ q47))) _ (Tropic.Mag.plus _ _ _ _ q79 _ q83) :); have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) q78 q19 _ q84
     (@Tropic.checked q11 q46 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q85 :)
   have q87 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) q86
   have q88 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q76) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))) q87
   have q91 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl)
   have q92 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q5 _ q91) 2
   have q93 := Tropic.Mag.plus _ _ _ _ q92 _ (@Tropic.Mag.plus q11 q46 q5 _ (@Tropic.Mag.ofUnit q11 q46 q5 _ (@Tropic.Mag.negUnit q11 q46 _ q47)) _ (@Tropic.Mag.marked q11 q46 q5 q5 _ (@Tropic.spot_intro q11 q46 20 _ 31 rfl rfl)
     (@Tropic.Mag.rootMark q11 q5)))
   have q94 := @Iff.mp _ (¬Tropic.Cmp q11 (slotCap q4) q5 q16) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q4)))
   have q95 := Tropic.Mag.weak _ _ _ q73 _ _ (Tropic.spot_intro q11 q46 14 q5 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q46 20 _ 31 rfl rfl) (Tropic.Step.cost_lb q11 q5) (Tropic.Step.cmp_z _ _ _ _ q94) (Tropic.Mag.twoMark q11 q5)
   have q98 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q11 q46 _ _ (@Tropic.spot_intro q11 q46 17 _ 31 rfl rfl) q5 _ (Tropic.spot_intro q11 q46 14 q5 31 rfl rfl) 1 3 (@Tropic.Op.scaleMul q11 _ q5 _ 1 3 rfl (@Tropic.Op.castRow q11 3)))
   have q99 := Tropic.Lin.rzPlus _ _ _ q98 _ (@Tropic.Lin.radd q11 q46 q2 _ (Tropic.spot_intro q11 q46 5 q2 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q46 17 _ 31 rfl rfl) q6 _ (@Tropic.spot_intro q11 q46 18 q6 31 rfl rfl) rfl)
   have q100 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q46 16 q28 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 3 q8 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 5 q2 31 rfl rfl) (Tropic.Op.subRow q11 q2 q8)
   have q101 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q46 _ (@Tropic.Lin.radd q11 q46 _ _ (@Tropic.spot_intro q11 q46 19 _ 31 rfl rfl) q8 _ (Tropic.spot_intro q11 q46 3 q8 31 rfl rfl) q6 _
     (@Tropic.spot_intro q11 q46 18 q6 31 rfl rfl) (@Tropic.Op.subRow q11 q6 q8))) _ q100
   have q102 := Tropic.Lin.ofZero _ _ true q28 _ (Tropic.Lin.rzPlus _ _ _ q99 _ q101)
   have q126 := fun (q124 : Tropic.Good q11 true true q27) => @Iff.mp (1 < q5) _ (Tropic.Op.ltNot q11 q16 q5) (@And.left _ _ (@gaps_floorWide q4)) (@Iff.mpr _ _ (@Tropic.Op.leSub q11 q5 q16) q124)
   have q127 := Tropic.Lin.ofGood _ _ _ q27 _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) (Classical.byContradiction q62)
   have q131 := Tropic.checked q11 q46 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 14))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) 1))) 31 rfl rfl
   have q133 := fun (q123 : ¬Tropic.Cmp q11 q73 q27 q5) => have q128 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q46 14 q5 31 rfl rfl) q123 :); have q129 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 31 1)) q127 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) q128 :); have q130 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q46 _ q27 _ (@Tropic.Lin.rzNeg q11 q46 _ q74)) _ q129 :);
     (Tropic.Lin.finish q11 q46 true q27 true (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.spot_intro q11 q46 15 q27 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15))
        (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) q130 0 q131 q126 :)
   have q137 := fun (q134 : Tropic.Good q11 false false q27) => have q135 := (@Iff.mpr _ (Tropic.Good q11 true true q27) (Tropic.Op.leSub q11 q5 q16) (Tropic.Step.of_zero _ _ true q134) :);
     (@Iff.mp (1 < q5) _ (Tropic.Op.ltNot q11 q16 q5) (And.left (gaps_floorWide q4)) q135 :)
   have q138 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q46 15 q27 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 14 q5 31 rfl rfl) (Classical.byContradiction q133) q137 (Tropic.Mag.twoMark q11 q5)
   have q141 := fun (q121 : Tropic.Cmp q11 q73 q8 q27) => have q122 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q46 3 q8 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 15 q27 31 rfl rfl) q121 q82 (Tropic.Mag.twoMark q11 q5) :);
     have q139 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q95 _ q79) _ (Tropic.Mag.plus _ _ _ _ q122 _ q138) :); have q140 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _
     (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) q78 q19 _ (Tropic.Mag.plus _ _ _ _ q93 _ q139) (@Tropic.checked q11 q46 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q140 :)
   have q142 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q46 15 q27 31 rfl rfl) q141
   have q147 := fun (q145 : Tropic.Good q11 true true q8) => Tropic.Step.cmp_z _ _ _ _ q21 (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q11 q7 q8 1 (@Eq.refl (Hy ℝ) q8)) (@Tropic.Step.sign_zero q11 q8 (@Tropic.Step.pow_even q11 q7 q8 1
     (@Eq.refl (Hy ℝ) q8)) q145))
   have q159 := fun (q157 : Tropic.Good q11 false false q25) => Tropic.Step.cmp_z _ _ _ _ q21 (@Iff.mp _ _ (@Tropic.Step.inv_good q11 q7 q25 rfl _ _) q157)
   have q164 := @Iff.mp _ (Tropic.Good q11 true true q28) (Tropic.Op.leSub q11 q2 q8) (@And.right _ _ (here_peak z s))
   have q165 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q11 q46 16 q28 31 rfl rfl) q164
   have q175 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q12)))
   have q176 := @Iff.mp _ (¬Tropic.Cmp q11 q20 q12.bar q16) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q12)))
   have q177 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q11 q46 9 _ 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) (And.left q175) (Tropic.Step.cmp_z _ _ _ _ q176) (@Tropic.Mag.rightMark q11 q49 _ q48
     (@Tropic.Mag.leftMark q11 q49 _ q17 (@Tropic.Mag.rootMark q11 q49)))
   have q178 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q46 9 _ 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q4))) q19 _ q177
     (@Tropic.checked q11 q46 _ 31 rfl rfl)
   have q179 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q46 11 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 q49 _ q17 (@Tropic.Mag.rootMark q11 q49))
   have q180 := @Iff.mp _ (¬Tropic.Cmp q11 q48 q17 q16) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q12))
   have q181 := Tropic.Mag.weak _ _ _ q73 _ _ (Tropic.spot_intro q11 q46 10 q17 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q46 11 _ 31 rfl rfl) (Tropic.Step.cost_lb q11 q17) (Tropic.Step.cmp_z _ _ _ _ q180) (Tropic.Mag.twoMark q11 q49)
   have q182 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q49 _ q91) _ (Tropic.Mag.plus _ _ _ _ q179 _ q181)
   have q183 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 10 q17 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q12))) q19 _ q182
     (@Tropic.checked q11 q46 _ 31 rfl rfl)
   have q185 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q11 q49 _ q48 (@Tropic.Mag.leftMark q11 q49 _ q17 (@Tropic.Mag.rootMark q11 q49)))
   have q186 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q46 13 _ 31 rfl rfl) q185
   have q187 := Tropic.Mag.plus _ _ _ _ q186 _ (@Tropic.Mag.weak q11 q46 q49 q73 q14 _ (Tropic.spot_intro q11 q46 12 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q46 13 _ 31 rfl rfl) (@Tropic.Step.cost_lb q11 q14)
     (Tropic.Step.cmp_z _ _ _ _ q18) (Tropic.Mag.twoMark q11 q49))
   have q188 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q49 _ q91) _ q187
   have q189 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 12 q14 31 rfl rfl) q18 q19 _ q188 (@Tropic.checked q11 q46 _ 31 rfl rfl)
   have q197 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q46 _ (@Tropic.Lin.radd q11 q46 _ _ (@Tropic.spot_intro q11 q46 24 _ 31 rfl rfl) q23 _ (Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) q30 _
     (@Tropic.spot_intro q11 q46 22 q30 31 rfl rfl) (@Tropic.Op.subRow q11 q30 q23))) _ (@Tropic.Lin.radd q11 q46 q35 _ (@Tropic.spot_intro q11 q46 25 q35 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q46 24 _ 31 rfl rfl) q39 _
     (@Tropic.spot_intro q11 q46 26 q39 31 rfl rfl) (@Tropic.Op.subRow q11 q39 _))
   have q198 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q46 _ (@Tropic.Lin.radd q11 q46 q40 _ (Tropic.spot_intro q11 q46 27 q40 31 rfl rfl) q35 _ (@Tropic.spot_intro q11 q46 25 q35 31 rfl rfl) q36 _
     (@Tropic.spot_intro q11 q46 23 q36 31 rfl rfl) (@Tropic.Op.subRow q11 q36 q35))) _ (@Tropic.Lin.rzPlus q11 q46 _ (@Tropic.Lin.radd q11 q46 q42 _ (@Tropic.spot_intro q11 q46 28 q42 31 rfl rfl) q41 _
     (@Tropic.spot_intro q11 q46 29 q41 31 rfl rfl) q36 _ (@Tropic.spot_intro q11 q46 23 q36 31 rfl rfl) (@Tropic.Op.subRow q11 q36 q41)) _ (@Tropic.Lin.radd q11 q46 q24 _ (Tropic.spot_intro q11 q46 0 q24 31 rfl rfl) q23 _
     (Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) q15 _ (Tropic.spot_intro q11 q46 6 q15 31 rfl rfl) (@Tropic.Op.subRow q11 q15 q23)))
   have q199 := Tropic.Lin.ofZero _ _ true q40 _ (Tropic.Lin.rzPlus _ _ _ q197 _ q198)
   have q200 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q41)
   have q201 := Tropic.Lin.ofGood _ _ _ q40 _ _ _ (Tropic.spot_intro q11 q46 29 q41 31 rfl rfl) q200
   have q204 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q11 q46 q35 _ (@Tropic.spot_intro q11 q46 25 q35 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q46 24 _ 31 rfl rfl) q39 _ (@Tropic.spot_intro q11 q46 26 q39 31 rfl rfl)
     (@Tropic.Op.subRow q11 q39 _)) _ (@Tropic.Lin.rzNeg q11 q46 _ (@Tropic.Lin.radd q11 q46 q40 _ (Tropic.spot_intro q11 q46 27 q40 31 rfl rfl) q35 _ (@Tropic.spot_intro q11 q46 25 q35 31 rfl rfl) q36 _
     (@Tropic.spot_intro q11 q46 23 q36 31 rfl rfl) (@Tropic.Op.subRow q11 q36 q35)))
   have q205 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q11 q46 _ (@Tropic.Lin.radd q11 q46 _ _ (@Tropic.spot_intro q11 q46 24 _ 31 rfl rfl) q23 _ (Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) q30 _
     (Tropic.spot_intro q11 q46 22 q30 31 rfl rfl) (@Tropic.Op.subRow q11 q30 q23))) _ q204
   let q218 := Tropic.Mag.join q11 q17 q14
   let q219 := Tropic.Mag.join q11 (Tropic.Mag.join q11 q218 q7) q48
   have q220 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q219)
   have q221 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q220)
   have q222 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q46 13 _ 31 rfl rfl) q221
   have q223 := Tropic.Mag.plus _ _ _ _ q222 _ (@Tropic.Mag.weak q11 q46 q219 q73 q14 _ (Tropic.spot_intro q11 q46 12 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q46 13 _ 31 rfl rfl) (@Tropic.Step.cost_lb q11 q14)
     (Tropic.Step.cmp_z _ _ _ _ q18) (@Tropic.Mag.twoMark q11 q219))
   have q224 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q46 _ _ q91) _ q223
   have q225 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 12 q14 31 rfl rfl) q18 q19 _ q224 (@Tropic.checked q11 q46 _ 31 rfl rfl)
   let q227 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q218 q5) q7) q48
   have q228 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q11 q227)
   have q229 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q228)
   have q230 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q46 13 _ 31 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q229)
   have q231 := Tropic.Mag.plus _ _ _ _ q230 _ (@Tropic.Mag.weak q11 q46 q227 q73 q14 _ (Tropic.spot_intro q11 q46 12 q14 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q46 13 _ 31 rfl rfl) (@Tropic.Step.cost_lb q11 q14)
     (Tropic.Step.cmp_z _ _ _ _ q18) (@Tropic.Mag.twoMark q11 q227))
   have q232 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q46 _ _ q91) _ q231
   have q233 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 12 q14 31 rfl rfl) q18 q19 _ q232 (@Tropic.checked q11 q46 _ 31 rfl rfl)
   have q234 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q227 _ q91) 2
   have q235 := Tropic.Mag.plus _ _ _ _ q234 _ (@Tropic.Mag.plus q11 q46 q227 _ (@Tropic.Mag.marked q11 q46 q227 q5 _ (@Tropic.spot_intro q11 q46 20 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 q227 q218 q5
     (Tropic.Mag.leftMark _ _ _ _ q228))) _ (@Tropic.Mag.weak q11 q46 q227 q73 q5 _ (Tropic.spot_intro q11 q46 14 q5 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q46 20 _ 31 rfl rfl) (Tropic.Step.cost_lb q11 q5) (Tropic.Step.cmp_z _ _ _ _ q94)
     (@Tropic.Mag.twoMark q11 q227)))
   have q236 := Tropic.Mag.strong _ _ q227 _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) q78 q19
   have q237 := Tropic.Step.prod_nz _ q5 _ q33 (Tropic.Op.divRow q11 q5 q7) (Tropic.Step.cmp_z _ _ _ _ q94) q159
   have q238 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q11 q46 14 q5 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 4 q25 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 34 q33 31 rfl rfl) (Tropic.Op.divRow q11 q5 q7) q237
   have q239 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q46 q227 _ (Tropic.Mag.negUnit _ _ _ q54)) _ (Tropic.Mag.ofUnit _ _ q227 _ q238)
   have q240 := Tropic.Mag.plus _ _ _ _ q235 _ (Tropic.Mag.plus _ _ _ _ q236 _ q239)
   have q242 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q227 _ q91) _ (@Tropic.Mag.plus q11 q46 q227 _ (@Tropic.Mag.marked q11 q46 q227 q7 _ (@Tropic.spot_intro q11 q46 8 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 q227 _ q7 q228)) _
     (@Tropic.Mag.weak q11 q46 q227 q73 q7 _ (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q46 8 _ 31 rfl rfl) (@Tropic.Step.cost_lb q11 q7) (Tropic.Step.cmp_z _ _ _ _ q21) (@Tropic.Mag.twoMark q11 q227)))
   have q243 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) q78 q19 _ q242 (@Tropic.checked q11 q46 _ 31 rfl rfl)
   have q245 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q46 9 _ 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q4))) q19 _
     (@Tropic.Mag.weak q11 q46 q227 q48 _ _ (@Tropic.spot_intro q11 q46 9 _ 31 rfl rfl) q16 _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) (And.left q175) (Tropic.Step.cmp_z _ _ _ _ q176) (@Tropic.Mag.rightMark q11 q227 _ q48
     (Tropic.Mag.rootMark q11 q227))) (@Tropic.checked q11 q46 _ 31 rfl rfl)
   have q246 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q227 _ q91) _ (@Tropic.Mag.plus q11 q46 q227 _ (@Tropic.Mag.marked q11 q46 q227 q17 _ (@Tropic.spot_intro q11 q46 11 _ 31 rfl rfl)
     (@Tropic.Mag.leftMark q11 q227 q17 q14 q229)) _ (@Tropic.Mag.weak q11 q46 q227 q73 q17 _ (Tropic.spot_intro q11 q46 10 q17 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q46 11 _ 31 rfl rfl) (Tropic.Step.cost_lb q11 q17)
     (Tropic.Step.cmp_z _ _ _ _ q180) (@Tropic.Mag.twoMark q11 q227)))
   have q247 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 10 q17 31 rfl rfl) q180 q19 _ q246 (@Tropic.checked q11 q46 _ 31 rfl rfl)
   have q249 := fun (q226 : ¬Tropic.Cmp q11 q14 q33 q16) => have q241 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 34 q33 31 rfl rfl) q226 q19 _ q240
     (@Tropic.checked q11 q46 _ 31 rfl rfl) :); have q244 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q233 q241) q243 :); have q248 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q244 q245) q247 :);
     (Tropic.Mag.finish _ _ q248 :)
   have q250 := Tropic.Op.impApp _ _ (@Scale.res_approx q13 q33) (Classical.byContradiction q249)
   have q251 := @Iff.mp _ (¬Tropic.Cmp q11 q14 q16 q45) (@Iff.refl _) q250
   have q254 := Tropic.Mag.plus _ _ _ _ q93 _ (@Tropic.Mag.plus q11 q46 q5 _ q95 _ (@Tropic.Mag.plus q11 q46 q5 _ q79 _ (@Tropic.Mag.ofUnit q11 q46 q5 _ q238)))
   have q297 := Tropic.Lin.ofZero _ _ true q16 _ (@Tropic.Lin.rzPlus q11 q46 _ (@Tropic.Lin.rscale q11 q46 _ _ (@Tropic.spot_intro q11 q46 30 _ 31 rfl rfl) q16 _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) 1 2 (@Tropic.Op.castRow q11 2)) _
     (@Tropic.Lin.radd q11 q46 q44 _ (@Tropic.spot_intro q11 q46 31 q44 31 rfl rfl) q7 _ (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q46 30 _ 31 rfl rfl) (@Tropic.Op.subRow q11 _ q7)))
   have q300 := @Iff.mp _ (Tropic.Good q11 true true q44) (Tropic.Op.leSub q11 2 q7) (@Scale.two_le _)
   have q301 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro q11 q46 31 q44 31 rfl rfl) q300
   have q304 := fun (q296 : ¬Tropic.Good q11 true false q25) => have q298 := (Iff.mp (Tropic.Step.inv_good q11 q7 q25 rfl true true) (Tropic.Step.sign_cover _ _ q296) :); have q299 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _
     (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) q298 :); have q302 := (Tropic.Lin.plus q11 q46 true q16 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) q299 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 31))) q301 :);
     (Tropic.Lin.finish q11 q46 true q16 true (Tropic.Pack.spot (Nat.pow 31 1)) (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 30)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 31)) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 31 30))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 31))))) (Tropic.Lin.plus _ _ _ _ _ q297 _ q302) 1 (@Tropic.checked q11 q46 _ 31 rfl rfl)
        (Tropic.Step.pos_one q11) :)
   have q349 := Tropic.Mag.strong _ _ q219 _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 14 q5 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ (gaps_floorWide q4)))) q19
   have q350 := Tropic.Mag.plus _ _ _ _ q349 _ (@Tropic.Mag.plus q11 q46 q219 _ (@Tropic.Mag.marked q11 q46 q219 q7 _ (@Tropic.spot_intro q11 q46 8 _ 31 rfl rfl) (@Tropic.Mag.rightMark q11 q219 q218 q7 q220)) _
     (@Tropic.Mag.weak q11 q46 q219 q73 q7 _ (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q46 8 _ 31 rfl rfl) (@Tropic.Step.cost_lb q11 q7) (Tropic.Step.cmp_z _ _ _ _ q21) (@Tropic.Mag.twoMark q11 q219)))
   have q353 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q46 9 _ 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q4))) q19 _
     (@Tropic.Mag.weak q11 q46 q219 q48 _ _ (@Tropic.spot_intro q11 q46 9 _ 31 rfl rfl) q16 _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) (And.left q175) (Tropic.Step.cmp_z _ _ _ _ q176) (@Tropic.Mag.rightMark q11 q219 _ q48
     (Tropic.Mag.rootMark q11 q219))) (@Tropic.checked q11 q46 _ 31 rfl rfl)
   have q355 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q219 _ q91) _ (@Tropic.Mag.plus q11 q46 q219 _ (@Tropic.Mag.marked q11 q46 q219 q17 _ (@Tropic.spot_intro q11 q46 11 _ 31 rfl rfl) (@Tropic.Mag.leftMark q11 q219 q17 q14
     (Tropic.Mag.leftMark _ _ _ _ q220))) _ (@Tropic.Mag.weak q11 q46 q219 q73 q17 _ (Tropic.spot_intro q11 q46 10 q17 31 rfl rfl) _ _ (@Tropic.spot_intro q11 q46 11 _ 31 rfl rfl) (Tropic.Step.cost_lb q11 q17)
     (Tropic.Step.cmp_z _ _ _ _ q180) (@Tropic.Mag.twoMark q11 q219)))
   have q356 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 10 q17 31 rfl rfl) q180 q19 _ q355 (@Tropic.checked q11 q46 _ 31 rfl rfl)
   have q407 := fun (q1 : ¬q6 ≤ q8) => have q107 := (fun (q105 : ¬Tropic.Good q11 true false (Tropic.Op.sub q11 q6 q8)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q11 q6 q8) (@Tropic.Step.sign_cover q11 _ q105)) :);
     have q108 := (Tropic.Lin.ofGood _ _ _ q28 _ _ _ (@Tropic.spot_intro q11 q46 19 _ 31 rfl rfl) (Classical.byContradiction q107) :); have q119 := (fun (q90 : Tropic.Cmp q11 q73 q8 q28) => have q96 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q11 q46 3 q8 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 16 q28 31 rfl rfl) q90 q82 (Tropic.Mag.twoMark q11 q5) :); have q112 := (fun (q110 : Tropic.Good q11 true false q28) =>
     have q111 := (Tropic.Step.sign_zero _ _ q110 (@Iff.mp _ _ (@Tropic.Op.leSub q11 q2 q8) (@And.right _ _ (here_peak z s))) :); (Tropic.Step.cmp_link _ _ _ _ q90 q82 q111 :) :); have q114 := (fun (q97 : ¬Tropic.Promo q11 true q28 q5) =>
     have q103 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q46 14 q5 31 rfl rfl) q97 :); have q104 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) q103 3 :);
     have q109 := (Tropic.Lin.plus _ _ _ _ _ q104 (Tropic.Pack.spot (Nat.pow 31 19)) q108 :); (Tropic.Lin.finish q11 q46 true q28 false (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.spot_intro q11 q46 16 q28 31 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 17)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 31 14)) 3)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 31 19)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 5)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) 3) (Tropic.Pack.spot (Nat.pow 31 19)))) (Tropic.Lin.plus _ _ _ _ _ q102 _ q109) 0
     (@Tropic.checked q11 q46 _ 31 rfl rfl) q112 :) :); have q115 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q114) :); have q116 := (Tropic.Mag.weak _ _ _ q73 _ _ (Tropic.spot_intro q11 q46 16 q28 31 rfl rfl) _ _
     (Tropic.spot_intro q11 q46 14 q5 31 rfl rfl) q115 (Tropic.Step.cmp_link _ _ _ _ q90 q82) (Tropic.Mag.twoMark q11 q5) :); have q117 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q95 _ q79) _
     (Tropic.Mag.plus _ _ _ _ q96 _ q116) :); have q118 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) q78 q19 _ (Tropic.Mag.plus _ _ _ _ q93 _ q117)
     (@Tropic.checked q11 q46 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q118 :) :); have q120 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q11 q46 16 q28 31 rfl rfl) q119 :); have q143 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 31 16)) q120 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q142 :); have q149 := (fun (q72 : ¬Tropic.Cmp q11 q73 q8 q26) => have q89 := (Tropic.Lin.ofSmall _ _ true _ false _ _
     (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) q72 :); have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 7)) q89 _ q143 :); (Tropic.Lin.finish q11 q46 true q8 true (Tropic.Pack.spot (Nat.pow 31 3))
     (Tropic.spot_intro q11 q46 3 q8 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15)))))) (Tropic.Lin.plus _ _ _ _ _ q88 _ q144) 0
     (@Tropic.checked q11 q46 _ 31 rfl rfl) q147 :) :); have q152 := (fun (q71 : Tropic.Good q11 true false q26) => have q150 := (Tropic.Step.sign_zero _ _ q71 (@Iff.mp _ _ (@Tropic.Op.leSub q11 q5 q2) (@And.left _ _ (here_peak z s))) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q149) q82 q150 :) :); have q154 := (fun (q57 : ¬Tropic.Promo q11 true q26 q2) => have q65 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q11 q46 5 q2 31 rfl rfl) q57 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) q65 (Tropic.Pack.spot (Nat.pow 31 15)) q69 :); (Tropic.Lin.finish q11 q46 true q26 false
     (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot
     (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 14)))))) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Pack.spot (Nat.pow 31 15)))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q70) 0
     (@Tropic.checked q11 q46 _ 31 rfl rfl) q152 :) :); have q155 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q154) :); have q156 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q149) q82 :);
     have q160 := (Tropic.Step.prod_nz q11 q2 q25 q15 (Tropic.Op.divRow q11 q2 q7) (Tropic.Step.cmp_link _ q73 _ _ q155 q156) q159 :); have q161 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q11 q46 5 q2 31 rfl rfl) _ _
     (Tropic.spot_intro q11 q46 4 q25 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 6 q15 31 rfl rfl) (Tropic.Op.divRow q11 q2 q7) q160 :); have q168 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q154) :); have q170 := (fun
     (q162 : ¬Tropic.Cmp q11 q73 q2 q8) => have q163 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q46 3 q8 31 rfl rfl) q162 :); have q166 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 3))) q163 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) q165 :); have q167 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q46 _ q2 _ q100) _ q166 :); (Tropic.Lin.finish q11 q46 true q2 true (Tropic.Pack.spot
     (Nat.pow 31 5)) (Tropic.spot_intro q11 q46 5 q2 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))))) q167 0 (@Tropic.checked q11 q46 _ 31 rfl rfl) q168 :) :);
     have q171 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q46 5 q2 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 3 q8 31 rfl rfl) (Classical.byContradiction q170) (Tropic.Step.cmp_link _ q73 _ _ q155 q156)
     (Tropic.Mag.twoMark q11 q49) :); have q172 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q49 _ q161) _ q171 :); have q173 := (Tropic.Mag.plus _ _ _ _ q53 _ (Tropic.Mag.plus _ _ _ _ q56 _ q172) :); have q191 := (fun
     (q9 : ¬Tropic.Cmp q11 q14 q15 q16) => have q174 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q11 _ 1 q16 31 rfl rfl) _ _ (@Tropic.spot_intro q11 _ 6 q15 31 rfl rfl) q9 q19 _ q173 (@Tropic.checked q11 q46 _ 31 rfl rfl) :);
     have q184 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q174 q178) q183 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q184 q189) :) :); have q192 := (Tropic.Op.impApp _ _ (@Scale.res_approx _ _)
     (Classical.byContradiction q191) :); have q193 := (@Iff.mp _ (¬Tropic.Cmp q11 q14 q16 q24) (@Iff.refl _) q192 :); have q266 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q46 q48 _ (@Tropic.Mag.ofUnit q11 q46 q48 _
     (@Tropic.Mag.negUnit q11 q46 _ q47)) _ (@Tropic.Mag.strong q11 q46 q48 q5 q16 _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) q7 _ (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) q78 q19)) _ (@Tropic.Mag.plus q11 q46 q48 _
     (@Tropic.Mag.ofUnit q11 q46 q48 _ q54) _ (@Tropic.Mag.ofUnit q11 q46 q48 _ (@Tropic.Mag.negUnit q11 q46 _ q161))) :); have q295 := (fun (q293 : ¬Tropic.Good q11 true false q2) => Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q154) (Tropic.Step.sign_cover _ _ q293) :); have q305 := (Tropic.Step.prod_sign q11 q2 q25 q15 (Tropic.Op.divRow q11 q2 q7) false false (Classical.byContradiction q295) (Classical.byContradiction q304) :);
     have q306 := (Tropic.Lin.ofGood _ _ _ q40 false _ _ (Tropic.spot_intro q11 q46 6 q15 31 rfl rfl) q305 :); have q317 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q46 q14 _ (@Tropic.Mag.ofUnit q11 q46 q14 _
     (@Tropic.Mag.negUnit q11 q46 _ q47)) _ (@Tropic.Mag.strong q11 q46 q14 q5 q16 _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) q7 _ (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) q78 q19)) _ (@Tropic.Mag.plus q11 q46 q14 _
     (@Tropic.Mag.ofUnit q11 q46 q14 _ q54) _ (@Tropic.Mag.ofUnit q11 q46 q14 _ (@Tropic.Mag.negUnit q11 q46 _ q161))) :); have q337 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q46 3 q8 31 rfl rfl) _ _
     (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) (Classical.byContradiction q149) q82 (Tropic.Mag.twoMark q11 q5) :); have q396 := (fun (q195 : Tropic.Cmp q11 q73 q15 q23) => have q213 := (fun (q206 : Tropic.Cmp q11 q73 q23 q30) =>
     have q207 := (Tropic.Step.cmp_link _ _ _ _ q206 (Tropic.Step.cmp_link _ _ _ _ q195 q160) :); have q208 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q46 22 q30 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl)
     (Here.mod (here_peak z s) hs) q207 (Tropic.Mag.rootMark q11 q5) :); have q209 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q46 q5 _ (@Tropic.Mag.negUnit q11 q46 _ q47)) _ q208 :); have q210 := (Tropic.Mag.plus _ _ _ _ q209 _
     (@Tropic.Mag.plus q11 q46 q5 _ (@Tropic.Mag.ofUnit q11 q46 q5 _ q54) _ (@Tropic.Mag.ofUnit q11 q46 q5 _ (@Tropic.Mag.negUnit q11 q46 _ q161))) :); have q211 := (Tropic.Mag.plus _ _ _ _ q210 _ (@Tropic.Mag.plus q11 q46 q5 _
     (@Tropic.Mag.plus q11 q46 q5 _ (@Tropic.Mag.weak q11 q46 q5 q73 q8 _ (Tropic.spot_intro q11 q46 3 q8 31 rfl rfl) q26 _ (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) (Classical.byContradiction q149) q82 (Tropic.Mag.twoMark q11 q5)) _
     (@Tropic.Mag.weak q11 q46 q5 q73 q26 _ (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) q2 _ (Tropic.spot_intro q11 q46 5 q2 31 rfl rfl) q155 q156 (Tropic.Mag.twoMark q11 q5))) _ (@Tropic.Mag.plus q11 q46 q5 _
     (@Tropic.Mag.weak q11 q46 q5 q73 q15 _ (Tropic.spot_intro q11 q46 6 q15 31 rfl rfl) q23 _ (Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) q195 q160 (Tropic.Mag.twoMark q11 q5)) _ (@Tropic.Mag.weak q11 q46 q5 q73 q23 _
     (Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) q30 _ (Tropic.spot_intro q11 q46 22 q30 31 rfl rfl) q206 (Tropic.Step.cmp_link _ _ _ _ q195 q160) (Tropic.Mag.twoMark q11 q5)))) :); have q212 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) q78 q19 _ q211 (@Tropic.checked q11 q46 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q212 :) :);
     have q214 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q46 22 q30 31 rfl rfl) q213 :); have q215 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q23 _ q205) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 22))) q214 :); have q258 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q46 6 q15 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) q195 q160 (Tropic.Mag.twoMark q11 q5) :); have q269 := (fun
     (q264 : Tropic.Cmp q11 q73 q23 q36) => have q265 := (Tropic.Step.cmp_link _ _ _ _ q264 (Tropic.Step.cmp_link _ _ _ _ q195 q160) :); have q267 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q46 q48 _
     (@Tropic.Mag.weak q11 q46 q48 q73 q8 _ (Tropic.spot_intro q11 q46 3 q8 31 rfl rfl) q26 _ (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) (Classical.byContradiction q149) q82 (@Tropic.Mag.twoMark q11 q48)) _
     (@Tropic.Mag.weak q11 q46 q48 q73 q26 _ (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) q2 _ (Tropic.spot_intro q11 q46 5 q2 31 rfl rfl) q155 q156 (@Tropic.Mag.twoMark q11 q48))) _ (@Tropic.Mag.plus q11 q46 q48 _
     (@Tropic.Mag.weak q11 q46 q48 q73 q15 _ (Tropic.spot_intro q11 q46 6 q15 31 rfl rfl) q23 _ (Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) q195 q160 (@Tropic.Mag.twoMark q11 q48)) _ (@Tropic.Mag.weak q11 q46 q48 q73 q23 _
     (Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) q36 _ (Tropic.spot_intro q11 q46 23 q36 31 rfl rfl) q264 (Tropic.Step.cmp_link _ _ _ _ q195 q160) (@Tropic.Mag.twoMark q11 q48))) :); have q268 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q46 23 q36 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) h) q265 _ (Tropic.Mag.plus _ _ _ _ q266 _ q267) (@Tropic.checked q11 q46 _ 31 rfl rfl) :);
     (Tropic.Mag.finish _ _ q268 :) :); have q270 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q46 23 q36 31 rfl rfl) q269 :); have q318 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q46 6 q15 31 rfl rfl) _ _
     (Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) q195 q160 (Tropic.Mag.twoMark q11 q14) :); have q358 := (fun (q217 : ¬Tropic.Good q11 false false q39) => have q322 := (fun (q259 : ¬Tropic.Cmp q11 q73 q23 q39) =>
     have q263 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q46 26 q39 31 rfl rfl) q259 :); have q275 := (fun (q262 : ¬Tropic.Cmp q11 q73 q23 q40) => have q271 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q11 q46 27 q40 31 rfl rfl) q262 :); have q272 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))) q270 (Tropic.Pack.spot (Nat.pow 31 27)) q271 :); have q273 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 31 26)) q263 _ q272 :); (Tropic.Lin.finish q11 q46 false q23 true (Tropic.Pack.spot (Nat.pow 31 21)) (Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 24)) (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 25)) (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 27)) (Tropic.Pack.spot
     (Nat.pow 31 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 23))) (Tropic.Pack.spot (Nat.pow 31 27))))) (Tropic.Lin.plus _ _ _ _ _ q215 _ q273) 0 (@Tropic.checked q11 q46 _ 31 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q195 q160) :) :);
     have q276 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q275) (Tropic.Step.cmp_link _ _ _ _ q195 q160) :); have q283 := (fun (q261 : Tropic.Promo q11 true q40 q30) => have q277 := (Tropic.Step.cmp_link _ q73 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q261) q276 :); have q278 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q46 22 q30 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) (Here.mod (here_peak z s) hs) q277
     (Tropic.Mag.rootMark q11 q5) :); have q279 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q46 q5 _ (@Tropic.Mag.negUnit q11 q46 _ q47)) _ q278 :); have q280 := (Tropic.Mag.plus _ _ _ _ q279 _ (@Tropic.Mag.plus q11 q46 q5 _
     (@Tropic.Mag.ofUnit q11 q46 q5 _ q54) _ (@Tropic.Mag.ofUnit q11 q46 q5 _ (@Tropic.Mag.negUnit q11 q46 _ q161))) :); have q281 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q46 q5 _ (@Tropic.Mag.weak q11 q46 q5 q73 q8 _
     (Tropic.spot_intro q11 q46 3 q8 31 rfl rfl) q26 _ (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) (Classical.byContradiction q149) q82 (Tropic.Mag.twoMark q11 q5)) _ (@Tropic.Mag.weak q11 q46 q5 q73 q26 _
     (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) q2 _ (Tropic.spot_intro q11 q46 5 q2 31 rfl rfl) q155 q156 (Tropic.Mag.twoMark q11 q5))) _ (@Tropic.Mag.plus q11 q46 q5 _ q258 _ (@Tropic.Mag.plus q11 q46 q5 _
     (@Tropic.Mag.weak q11 q46 q5 q73 q23 _ (Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) q40 _ (Tropic.spot_intro q11 q46 27 q40 31 rfl rfl) (Classical.byContradiction q275) (Tropic.Step.cmp_link _ _ _ _ q195 q160)
     (Tropic.Mag.twoMark q11 q5)) _ (@Tropic.Mag.weak q11 q46 q5 q73 q40 _ (Tropic.spot_intro q11 q46 27 q40 31 rfl rfl) q30 _ (Tropic.spot_intro q11 q46 22 q30 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q261) q276
     (Tropic.Mag.twoMark q11 q5)))) :); have q282 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) q78 q19 _ (Tropic.Mag.plus _ _ _ _ q280 _ q281)
     (@Tropic.checked q11 q46 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q282 :) :); have q284 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q46 22 q30 31 rfl rfl) q283 :); have q285 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29))) q201 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22))) q284 :); have q288 := (fun (q286 : Tropic.Promo q11 false q40 q39) => have q287 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q46 26 q39 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) q259 q217 _ (@Tropic.Mag.plus q11 q46 q73 _ (@Tropic.Mag.weak q11 q46 q73 q73 q23 _ (Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) q40 _
     (Tropic.spot_intro q11 q46 27 q40 31 rfl rfl) (Classical.byContradiction q275) (Tropic.Step.cmp_link _ _ _ _ q195 q160) (@Tropic.Mag.rootMark q11 q73)) _ (@Tropic.Mag.weak q11 q46 q73 q73 q40 _
     (Tropic.spot_intro q11 q46 27 q40 31 rfl rfl) q39 _ (Tropic.spot_intro q11 q46 26 q39 31 rfl rfl) (@Tropic.Step.promo_cmp q11 q40 q39 _ q286) q276 (@Tropic.Mag.rootMark q11 q73))) (@Tropic.checked q11 q46 _ 31 rfl rfl) :);
     (Tropic.Mag.finish _ _ q287 :) :); have q289 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q46 26 q39 31 rfl rfl) q288 :); have q290 := (Tropic.Step.of_zero _ q42 true (Tropic.Op.maxComp q11 q35 q41 q276) :);
     have q291 := (Tropic.Lin.ofGood q11 q46 true q40 true q42 (Tropic.Pack.spot (Nat.pow 31 28)) (Tropic.spot_intro q11 q46 28 q42 31 rfl rfl) q290 :); have q292 := (Tropic.Lin.plus q11 q46 true q40 (Tropic.Pack.spot (Nat.pow 31 26)) q289
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28))) q291 :); have q313 := (fun (q310 : Tropic.Good q11 true true q40) => have q311 := (Tropic.Step.sign_zero _ q40 (Tropic.Op.maxX q11 q35 q41) q310 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q275) (Tropic.Step.cmp_link _ _ _ _ q195 q160) q311 :) :); have q315 := (fun (q260 : ¬Tropic.Promo q11 true q40 q24) => have q307 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q11 q46 0 q24 31 rfl rfl) q260 :); have q308 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 6)) q306 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q307 :); have q309 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q199 _ q285) _ (Tropic.Lin.plus _ _ _ _ _ q292 _ q308) :); (Tropic.Lin.finish q11 q46 true q40 true (Tropic.Pack.spot (Nat.pow 31 27)) (Tropic.spot_intro q11 q46 27 q40 31 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 24)) (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 25)) (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 27)) (Tropic.Pack.spot (Nat.pow 31 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 28)) (Tropic.Pack.spot
     (Nat.pow 31 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 28)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))))) q309 0 (@Tropic.checked q11 q46 _ 31 rfl rfl) q313 :) :); have q316 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q315) :); have q319 := (Tropic.Mag.plus _ _ _ _ q318 _ (@Tropic.Mag.plus q11 q46 q14 _ (@Tropic.Mag.weak q11 q46 q14 q73 q23 _ (Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) q40 _
     (Tropic.spot_intro q11 q46 27 q40 31 rfl rfl) (Classical.byContradiction q275) (Tropic.Step.cmp_link _ _ _ _ q195 q160) (Tropic.Mag.twoMark q11 q14)) _ (@Tropic.Mag.weak q11 q46 q14 q73 q40 _
     (Tropic.spot_intro q11 q46 27 q40 31 rfl rfl) q24 _ (Tropic.spot_intro q11 q46 0 q24 31 rfl rfl) q316 q276 (Tropic.Mag.twoMark q11 q14))) :); have q320 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q46 q14 _
     (@Tropic.Mag.weak q11 q46 q14 q73 q8 _ (Tropic.spot_intro q11 q46 3 q8 31 rfl rfl) q26 _ (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) (Classical.byContradiction q149) q82 (@Tropic.Mag.twoMark q11 q14)) _
     (@Tropic.Mag.weak q11 q46 q14 q73 q26 _ (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) q2 _ (Tropic.spot_intro q11 q46 5 q2 31 rfl rfl) q155 q156 (@Tropic.Mag.twoMark q11 q14))) _ q319 :); have q321 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q46 0 q24 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) q193 (Tropic.Step.cmp_link _ q73 _ _ q316 q276) _ (Tropic.Mag.plus _ _ _ _ q317 _ q320) (@Tropic.checked q11 q46 _ 31 rfl rfl) :);
     (Tropic.Mag.finish _ _ q321 :) :); have q323 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 26 q39 31 rfl rfl) (Classical.byContradiction q322)
     (Tropic.Step.cmp_link _ _ _ _ q195 q160) (Tropic.Mag.twoMark q11 q5) :); have q328 := (fun (q256 : Tropic.Cmp q11 q73 q39 q37) => have q257 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q46 q5 _ (@Tropic.Mag.ofUnit q11 q46 q5 _
     (@Tropic.Mag.negUnit q11 q46 _ q47)) _ (@Tropic.Mag.weak q11 q46 q5 q5 q37 _ (Tropic.spot_intro q11 q46 32 q37 31 rfl rfl) q16 _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) (@Here.mod z s q5 (here_start z) hs)
     (@Tropic.Step.cmp_link q11 q73 q39 q37 q256 q217) (Tropic.Mag.rootMark q11 q5))) _ (@Tropic.Mag.plus q11 q46 q5 _ (@Tropic.Mag.ofUnit q11 q46 q5 _ q54) _ (@Tropic.Mag.ofUnit q11 q46 q5 _ (@Tropic.Mag.negUnit q11 q46 _ q161))) :);
     have q324 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q46 26 q39 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 32 q37 31 rfl rfl) q256 q217 (Tropic.Mag.twoMark q11 q5) :); have q325 := (Tropic.Mag.plus _ _ _ _ q258 _
     (Tropic.Mag.plus _ _ _ _ q323 _ q324) :); have q326 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q46 q5 _ (@Tropic.Mag.weak q11 q46 q5 q73 q8 _ (Tropic.spot_intro q11 q46 3 q8 31 rfl rfl) q26 _
     (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) (Classical.byContradiction q149) q82 (Tropic.Mag.twoMark q11 q5)) _ (@Tropic.Mag.weak q11 q46 q5 q73 q26 _ (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) q2 _
     (Tropic.spot_intro q11 q46 5 q2 31 rfl rfl) q155 q156 (Tropic.Mag.twoMark q11 q5))) _ q325 :); have q327 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _
     (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) q78 q19 _ (Tropic.Mag.plus _ _ _ _ q257 _ q326) (@Tropic.checked q11 q46 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q327 :) :); have q329 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q11 q46 32 q37 31 rfl rfl) q328 :); have q334 := (fun (q255 : ¬Tropic.Cmp q11 q73 q39 q38) => have q330 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q46 33 q38 31 rfl rfl) q255 :);
     have q331 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 32)) q329 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 33))) q330 :); have q332 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q46 _ q39 _
     (@Tropic.Lin.radd q11 q46 q39 _ (Tropic.spot_intro q11 q46 26 q39 31 rfl rfl) q38 _ (Tropic.spot_intro q11 q46 33 q38 31 rfl rfl) q37 _ (@Tropic.spot_intro q11 q46 32 q37 31 rfl rfl) (@Tropic.Op.subRow q11 q37 q38))) _ q331 :);
     (Tropic.Lin.finish q11 q46 false q39 false (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.spot_intro q11 q46 26 q39 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.spot
     (Nat.pow 31 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 32)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 32)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 33))))) q332 0
     (@Tropic.checked q11 q46 _ 31 rfl rfl) q217 :) :); have q335 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q334) q217 :); have q341 := (fun (q253 : Tropic.Cmp q11 q73 q38 q33) => have q336 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q11 q46 33 q38 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 34 q33 31 rfl rfl) q253 q335 (Tropic.Mag.twoMark q11 q5) :); have q338 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q46 q5 _
     (@Tropic.Mag.negUnit q11 q46 _ q161)) _ (Tropic.Mag.plus _ _ _ _ q336 _ q337) :); have q339 := (Tropic.Mag.plus _ _ _ _ q338 _ (@Tropic.Mag.plus q11 q46 q5 _ (@Tropic.Mag.plus q11 q46 q5 _ (@Tropic.Mag.weak q11 q46 q5 q73 q26 _
     (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) q2 _ (Tropic.spot_intro q11 q46 5 q2 31 rfl rfl) q155 q156 (Tropic.Mag.twoMark q11 q5)) _ q258) _ (@Tropic.Mag.plus q11 q46 q5 _ q323 _ (@Tropic.Mag.weak q11 q46 q5 q73 q39 _
     (Tropic.spot_intro q11 q46 26 q39 31 rfl rfl) q38 _ (Tropic.spot_intro q11 q46 33 q38 31 rfl rfl) (Classical.byContradiction q334) q217 (Tropic.Mag.twoMark q11 q5)))) :); have q340 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) q78 q19 _ (Tropic.Mag.plus _ _ _ _ q254 _ q339) (@Tropic.checked q11 q46 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q340 :) :);
     have q342 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q46 34 q33 31 rfl rfl) q341 :); have q347 := (fun (q252 : ¬Tropic.Cmp q11 q73 q38 q45) => have q343 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (Tropic.spot_intro q11 q46 35 q45 31 rfl rfl) q252 :); have q344 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 34)) q342 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 35))) q343 :); have q345 := (Tropic.Lin.plus _ _ _ _ _
     (@Tropic.Lin.ofZero q11 q46 _ q38 _ (@Tropic.Lin.radd q11 q46 q45 _ (Tropic.spot_intro q11 q46 35 q45 31 rfl rfl) q38 _ (Tropic.spot_intro q11 q46 33 q38 31 rfl rfl) q33 _ (Tropic.spot_intro q11 q46 34 q33 31 rfl rfl)
     (@Tropic.Op.subRow q11 q33 q38))) _ q344 :); (Tropic.Lin.finish q11 q46 false q38 false (Tropic.Pack.spot (Nat.pow 31 33)) (Tropic.spot_intro q11 q46 33 q38 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 35)) (Tropic.Pack.spot (Nat.pow 31 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 34)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 34)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 35))))) q345 0 (@Tropic.checked q11 q46 _ 31 rfl rfl) q335 :) :); have q348 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q347) q335 :); have q351 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q46 q219 _
     (@Tropic.Mag.ofUnit q11 q46 q219 _ q54) _ (@Tropic.Mag.ofUnit q11 q46 q219 _ (@Tropic.Mag.negUnit q11 q46 _ q238))) _ (@Tropic.Mag.plus q11 q46 q219 _ (@Tropic.Mag.strong q11 q46 q219 q73 q33 _
     (Tropic.spot_intro q11 q46 34 q33 31 rfl rfl) q38 _ (Tropic.spot_intro q11 q46 33 q38 31 rfl rfl) q341 q237) _ (@Tropic.Mag.weak q11 q46 q219 q73 q38 _ (Tropic.spot_intro q11 q46 33 q38 31 rfl rfl) q45 _
     (Tropic.spot_intro q11 q46 35 q45 31 rfl rfl) (Classical.byContradiction q347) q335 (@Tropic.Mag.twoMark q11 q219))) :); have q352 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q46 35 q45 31 rfl rfl) _ _
     (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) q251 q348 _ (Tropic.Mag.plus _ _ _ _ q350 _ q351) (@Tropic.checked q11 q46 _ 31 rfl rfl) :); have q354 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q225 q352) q353 :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q354 q356) :) :); have q360 := (fun (q216 : Tropic.Cmp q11 q73 q23 q39) => Tropic.Step.cmp_link _ _ _ _ q216 (Tropic.Step.cmp_link _ _ _ _ q195 q160)
     (Classical.byContradiction q358) :); have q361 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q46 26 q39 31 rfl rfl) q360 :); have q366 := (fun (q203 : ¬Tropic.Cmp q11 q73 q23 q40) =>
     have q362 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q11 q46 27 q40 31 rfl rfl) q203 :); have q363 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))) q270 (Tropic.Pack.spot
     (Nat.pow 31 27)) q362 :); have q364 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 26)) q361 _ q363 :); (Tropic.Lin.finish q11 q46 false q23 true (Tropic.Pack.spot (Nat.pow 31 21))
     (Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 24)) (Tropic.Pack.spot (Nat.pow 31 21)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 25)) (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 27)) (Tropic.Pack.spot (Nat.pow 31 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 22)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))) (Tropic.Pack.spot (Nat.pow 31 27))))) (Tropic.Lin.plus _ _ _ _ _ q215 _ q364) 0
     (@Tropic.checked q11 q46 _ 31 rfl rfl) (Tropic.Step.cmp_link _ _ _ _ q195 q160) :) :); have q367 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q366) (Tropic.Step.cmp_link _ _ _ _ q195 q160) :); have q374 := (fun
     (q202 : Tropic.Promo q11 true q40 q30) => have q368 := (Tropic.Step.cmp_link _ q73 _ _ (Tropic.Step.promo_cmp _ _ _ _ q202) q367 :); have q369 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q46 22 q30 31 rfl rfl) _ _
     (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) (Here.mod (here_peak z s) hs) q368 (Tropic.Mag.rootMark q11 q5) :); have q370 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 q46 q5 _ (@Tropic.Mag.negUnit q11 q46 _ q47)) _ q369 :);
     have q371 := (Tropic.Mag.plus _ _ _ _ q370 _ (@Tropic.Mag.plus q11 q46 q5 _ (@Tropic.Mag.ofUnit q11 q46 q5 _ q54) _ (@Tropic.Mag.ofUnit q11 q46 q5 _ (@Tropic.Mag.negUnit q11 q46 _ q161))) :); have q372 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q11 q46 q5 _ q337 _ (@Tropic.Mag.weak q11 q46 q5 q73 q26 _ (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) q2 _ (Tropic.spot_intro q11 q46 5 q2 31 rfl rfl) q155 q156 (Tropic.Mag.twoMark q11 q5))) _
     (@Tropic.Mag.plus q11 q46 q5 _ q258 _ (@Tropic.Mag.plus q11 q46 q5 _ (@Tropic.Mag.weak q11 q46 q5 q73 q23 _ (Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) q40 _ (Tropic.spot_intro q11 q46 27 q40 31 rfl rfl)
     (Classical.byContradiction q366) (Tropic.Step.cmp_link _ _ _ _ q195 q160) (Tropic.Mag.twoMark q11 q5)) _ (@Tropic.Mag.weak q11 q46 q5 q73 q40 _ (Tropic.spot_intro q11 q46 27 q40 31 rfl rfl) q30 _
     (Tropic.spot_intro q11 q46 22 q30 31 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q202) q367 (Tropic.Mag.twoMark q11 q5)))) :); have q373 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) _ _
     (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) q78 q19 _ (Tropic.Mag.plus _ _ _ _ q371 _ q372) (@Tropic.checked q11 q46 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q373 :) :); have q375 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q11 q46 22 q30 31 rfl rfl) q374 :); have q376 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29))) q201 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22))) q375 :);
     have q378 := (Tropic.Step.of_zero q11 q39 false (Classical.byContradiction q358) :); have q379 := (fun (q377 : Tropic.Promo q11 false q40 q39) => Tropic.Step.promo_sign _ _ _ _ q377 q378 :);
     have q380 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q11 q46 26 q39 31 rfl rfl) q379 :); have q381 := (Tropic.Step.of_zero _ q42 true (Tropic.Op.maxComp q11 q35 q41 q367) :);
     have q382 := (Tropic.Lin.ofGood q11 q46 true q40 true q42 (Tropic.Pack.spot (Nat.pow 31 28)) (Tropic.spot_intro q11 q46 28 q42 31 rfl rfl) q381 :); have q383 := (Tropic.Lin.plus q11 q46 true q40 (Tropic.Pack.spot (Nat.pow 31 26)) q380
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 28))) q382 :); have q390 := (fun (q387 : Tropic.Good q11 true true q40) => have q388 := (Tropic.Step.sign_zero _ q40 (Tropic.Op.maxX q11 q35 q41) q387 :); (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q366) (Tropic.Step.cmp_link _ _ _ _ q195 q160) q388 :) :); have q392 := (fun (q196 : ¬Tropic.Promo q11 true q40 q24) => have q384 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q11 q46 0 q24 31 rfl rfl) q196 :); have q385 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 6)) q306 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) q384 :); have q386 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q199 _ q376) _ (Tropic.Lin.plus _ _ _ _ _ q383 _ q385) :); (Tropic.Lin.finish q11 q46 true q40 true (Tropic.Pack.spot (Nat.pow 31 27)) (Tropic.spot_intro q11 q46 27 q40 31 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 24)) (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 25)) (Tropic.Pack.spot (Nat.pow 31 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 26))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 31 27)) (Tropic.Pack.spot (Nat.pow 31 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 28)) (Tropic.Pack.spot
     (Nat.pow 31 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 23)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 26)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 31 28)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0)))))) q386 0 (@Tropic.checked q11 q46 _ 31 rfl rfl) q390 :) :); have q393 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q392) :); have q394 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q46 q14 _ (@Tropic.Mag.weak q11 q46 q14 q73 q8 _ (Tropic.spot_intro q11 q46 3 q8 31 rfl rfl) q26 _
     (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) (Classical.byContradiction q149) q82 (Tropic.Mag.twoMark q11 q14)) _ (@Tropic.Mag.weak q11 q46 q14 q73 q26 _ (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) q2 _
     (Tropic.spot_intro q11 q46 5 q2 31 rfl rfl) q155 q156 (Tropic.Mag.twoMark q11 q14))) _ (@Tropic.Mag.plus q11 q46 q14 _ q318 _ (@Tropic.Mag.plus q11 q46 q14 _ (@Tropic.Mag.weak q11 q46 q14 q73 q23 _
     (Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) q40 _ (Tropic.spot_intro q11 q46 27 q40 31 rfl rfl) (Classical.byContradiction q366) (Tropic.Step.cmp_link _ _ _ _ q195 q160) (Tropic.Mag.twoMark q11 q14)) _
     (@Tropic.Mag.weak q11 q46 q14 q73 q40 _ (Tropic.spot_intro q11 q46 27 q40 31 rfl rfl) q24 _ (Tropic.spot_intro q11 q46 0 q24 31 rfl rfl) q393 q367 (Tropic.Mag.twoMark q11 q14)))) :); have q395 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q11 q46 0 q24 31 rfl rfl) _ _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) q193 (Tropic.Step.cmp_link _ q73 _ _ q393 q367) _ (Tropic.Mag.plus _ _ _ _ q317 _ q394) (@Tropic.checked q11 q46 _ 31 rfl rfl) :);
     (Tropic.Mag.finish _ _ q395 :) :); have q397 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) q396 :); have q402 := (fun (q194 : ¬Tropic.Cmp q11 q73 q15 q24) =>
     have q398 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q46 0 q24 31 rfl rfl) q194 :); have q399 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))) q397 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 31 0))) q398 :); have q400 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q11 q46 _ q15 _ (@Tropic.Lin.radd q11 q46 q24 _ (@Tropic.spot_intro q11 q46 0 q24 31 rfl rfl) q23 _
     (@Tropic.spot_intro q11 q46 21 q23 31 rfl rfl) q15 _ (Tropic.spot_intro q11 q46 6 q15 31 rfl rfl) (@Tropic.Op.subRow q11 q15 q23))) _ q399 :); (Tropic.Lin.finish q11 q46 false q15 true (Tropic.Pack.spot (Nat.pow 31 6))
     (Tropic.spot_intro q11 q46 6 q15 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))))) q400 0 (@Tropic.checked q11 q46 _ 31 rfl rfl) q160 :) :); have q403 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q402) q160 :); have q404 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q11 q46 q14 _ (@Tropic.Mag.ofUnit q11 q46 q14 _ (@Tropic.Mag.negUnit q11 q46 _ q161)) _ (@Tropic.Mag.weak q11 q46 q14 q73 q8 _
     (Tropic.spot_intro q11 q46 3 q8 31 rfl rfl) q26 _ (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) (Classical.byContradiction q149) q82 (Tropic.Mag.twoMark q11 q14))) _ (@Tropic.Mag.plus q11 q46 q14 _
     (@Tropic.Mag.weak q11 q46 q14 q73 q26 _ (Tropic.spot_intro q11 q46 7 q26 31 rfl rfl) q2 _ (Tropic.spot_intro q11 q46 5 q2 31 rfl rfl) q155 q156 (Tropic.Mag.twoMark q11 q14)) _ (@Tropic.Mag.weak q11 q46 q14 q73 q15 _
     (Tropic.spot_intro q11 q46 6 q15 31 rfl rfl) q24 _ (Tropic.spot_intro q11 q46 0 q24 31 rfl rfl) (Classical.byContradiction q402) q160 (Tropic.Mag.twoMark q11 q14))) :); have q405 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q11 q46 q14 _ (@Tropic.Mag.ofUnit q11 q46 q14 _ (@Tropic.Mag.negUnit q11 q46 _ q47)) _ (@Tropic.Mag.plus q11 q46 q14 _ (@Tropic.Mag.strong q11 q46 q14 q5 q16 _ (Tropic.spot_intro q11 q46 1 q16 31 rfl rfl) q7 _
     (Tropic.spot_intro q11 q46 2 q7 31 rfl rfl) q78 q19) _ (@Tropic.Mag.ofUnit q11 q46 q14 _ q54))) _ q404 :); have q406 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 31 rfl rfl) _ _
     (@Tropic.spot_intro _ _ 1 _ 31 rfl rfl) q193 q403 _ q405 (@Tropic.checked q11 q46 _ 31 rfl rfl) :); (Tropic.Mag.finish _ _ q406 :)
   exact Classical.byContradiction q407)

set_option maxHeartbeats 4000000 in
theorem level (hs : z.Live s) {x i} (a : z.Ticket s x i)
    (l : peak z s ≤ x) (u : x ≤ peak z s + 3 * z.floorWide) :
    a.rent =ₐ[z.u.v] ((here_peak z s).ticket hs).rent := by
  have hy : Here z x := by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                            let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                            let q4 := z.toParams
                            let q5 := Scale.v (Params.d q4) ^ 2
                            let q6 := Tropic.Op.sub q3 x q5
                            have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                            let q8 := peak z s + 3 * floorWide q4
                            let q9 := Tropic.Op.sub q3 q8 q5
                            let q10 := Tropic.Op.sub q3 x q8
                            let q11 : (Tropic.Basis q3) := { base := 13, env := Tropic.fork q3 2 (Tropic.fork q3 0 (fun h => q6) (Tropic.fork q3 1 (fun h => q5) fun h => x)) (Tropic.fork q3 3 (fun h => q9) (Tropic.fork q3 4 (fun h => q8)
                              fun h => q10)) }
                            have q12 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 0 q6 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 x 13 rfl rfl) (Tropic.Op.subRow q3 x q5)
                            have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 3 q9 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 1 q5 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 4 q8 13 rfl rfl) (Tropic.Op.subRow q3 q8 q5)
                            have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q3 q11 5 q10 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 4 q8 13 rfl rfl) _ _ (Tropic.spot_intro q3 q11 2 x 13 rfl rfl) (Tropic.Op.subRow q3 x q8)
                            have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q12) _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
                            have q16 := @Iff.mp _ (Tropic.Good q3 true true q9) (Tropic.Op.leSub q3 q8 q5) (room hs)
                            have q17 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q3 q11 3 q9 13 rfl rfl) q16
                            have q18 := @Iff.mp _ (Tropic.Good q3 true true q10) (Tropic.Op.leSub q3 x q8) u
                            have q19 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro q3 q11 5 q10 13 rfl rfl) q18
                            have q20 := Tropic.Lin.plus q3 q11 true q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))) q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))) q19
                            have q21 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q15) _ q20
                            have q26 := fun (q1 : ¬Here z x) => have q24 := (fun (q22 : Tropic.Good q3 true true q6) => have q23 := (And.intro (@And.right _ _ (@Tropic.Op.impApp _ _ (@Ticket.wide z s x i) a)) (@Iff.mpr _ _
                              (@Tropic.Op.leSub q3 x q5) q22) :); (q1 q23 :) :); (Tropic.Lin.finish q3 q11 true q6 true (Tropic.Pack.spot (Nat.pow 13 0)) (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap
                                                                                    (Tropic.Pack.spot (Nat.pow 13 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot
                                                                                    (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5))
                                                                                    (Tropic.Pack.spot (Nat.pow 13 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                    (Nat.pow 13 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))) q21 0 (@Tropic.checked q3 q11 _ 13 rfl rfl) q24 :)
                            exact Classical.byContradiction q26)
  rw [a.rent_eq (hy.ticket hs)]
  have k := maximize hs hy
  unfold Here.rate Scale.res' at k
  have m := here_peak z s
  rw [show x / z.d.v = peak z s / z.d.v + (x - peak z s) / z.d.v by ring,
    Scale.res_add (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := z.toParams
                       let q3 := q2.toSettings
                       let q4 := q3.G
                       let q5 := peak z s
                       let q6 := Scale.v (Params.d q2)
                       let q7 := q5 / q6
                       have q8 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                       have q9 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q10 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q9 }
                       let q11 := q3.bar
                       let q12 := Tropic.Step.one q10
                       have q13 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q3.u) q11 q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                       let q14 := Scale.v q3.r
                       have q15 := Tropic.Step.cmp_link q10 q14 q11 q12 (And.left q8) (Tropic.Step.cmp_z _ _ _ _ q13)
                       let q16 := floorWide q2
                       have q17 := @Iff.mp _ (¬Tropic.Cmp q10 q16 q6 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                       let q18 := Tropic.Op.sub q10 q16 q12
                       let q19 := Scale.v q4
                       let q20 := Tropic.Op.sub q10 q16 q5
                       let q21 : (Tropic.Basis q10) := { base := 17, env := Tropic.fork q10 7 (Tropic.fork q10 3 (Tropic.fork q10 1 (Tropic.fork q10 0 (fun h => q12) fun h => q7) (Tropic.fork q10 2 (fun h => q6) fun h =>
                                                           Tropic.Op.inv q10 q6)) (Tropic.fork q10 5 (Tropic.fork q10 4 (fun h => q5) fun h => x) (Tropic.fork q10 6 (fun h => q18) fun h => q11))) (Tropic.fork q10 11 (Tropic.fork q10 9
                         (Tropic.fork q10 8 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q10 (Scale.v q3.h)) (Tropic.fork q10 10 (fun h => q19) fun h => Tropic.Step.cost q10 q19)) (Tropic.fork q10 13 (Tropic.fork q10 12 (fun h =>
                         Tropic.Op.sub q10 q16 x) fun h => q16) (Tropic.fork q10 14 (fun h => q20) fun h => Tropic.Op.sub q10 q5 x))) }
                       have q22 := Tropic.spot_intro q10 q21 3 (Tropic.Op.inv q10 q6) 17 rfl rfl
                       have q23 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Op.inv q10 q6)
                       have q24 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q10 q21 2 q6 17 rfl rfl) _ _ q22 q23 (Tropic.Step.cmp_z _ _ _ _ q17)
                       have q25 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q19 q6) q14) (Scale.v q3.h)) _ (Tropic.Mag.negUnit _ _ _ q24)
                       have q28 := And.right (@And.left _ _ (@Tropic.Op.impApp _ _ (@Ticket.wide z s x i) a))
                       let q30 := Tropic.Step.two q10
                       have q31 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q10 q21 _ _ (@Tropic.spot_intro q10 q21 12 _ 17 rfl rfl) x _ (Tropic.spot_intro q10 q21 5 x 17 rfl rfl) q16 _ (@Tropic.spot_intro q10 q21 13 q16 17 rfl rfl)
                         (@Tropic.Op.subRow q10 q16 x)) _ (@Tropic.Lin.rzNeg q10 q21 _ (@Tropic.Lin.radd q10 q21 q18 _ (@Tropic.spot_intro q10 q21 6 q18 17 rfl rfl) q12 _ (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl) q16 _
                         (@Tropic.spot_intro q10 q21 13 q16 17 rfl rfl) (@Tropic.Op.subRow q10 q16 q12)))
                       have q36 := fun (q34 : ¬Tropic.Good q10 true false q18) => @Iff.mp (1 < q16) _ (Tropic.Op.ltNot q10 q12 q16) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q16 q12)
                         (@Tropic.Step.sign_cover q10 q18 q34))
                       have q37 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q10 q21 6 q18 17 rfl rfl) (Classical.byContradiction q36)
                       have q38 := Tropic.spot_intro q10 q21 12 (Tropic.Op.sub q10 q16 x) 17 rfl rfl
                       have q39 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q16 x)) (Tropic.Op.leSub q10 q16 x) (@And.left _ _ hy)
                       have q40 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q38 q39) (Tropic.Pack.spot (Nat.pow 17 6)) q37
                       have q42 := fun (q29 : ¬Tropic.Cmp q10 q30 q12 x) => have q32 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q21 5 x 17 rfl rfl) q29 :); have q33 := (Tropic.Lin.plus _ _ _ _ _
                         (Tropic.Lin.ofZero _ _ true q12 _ q31) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q32 :);
                         (Tropic.Lin.finish q10 q21 true q12 true (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6))
                            (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 17 12))) (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Lin.plus _ _ _ _ _ q33 _ q40) 0 (@Tropic.checked q10 q21 _ 17 rfl rfl) (Tropic.Step.pos_one q10) :)
                       have q43 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q42) q15
                       have q44 := Tropic.Mag.rootMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q19 q6) q14) (Scale.v q3.h))
                       have q45 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q44)
                       have q46 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q21 5 x 17 rfl rfl) _ _ (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl) q28 q43 (Tropic.Mag.rightMark _ _ _ _ q45)
                       have q47 := Tropic.Mag.plus _ _ _ _ q46 _ (@Tropic.Mag.strong q10 q21 _ q16 q12 _ (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl) q6 _ (Tropic.spot_intro q10 q21 2 q6 17 rfl rfl) q17 q15)
                       have q49 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q10 q21 14 q20 17 rfl rfl) _ _ (Tropic.spot_intro q10 q21 4 q5 17 rfl rfl) _ _ (Tropic.spot_intro q10 q21 13 q16 17 rfl rfl) (Tropic.Op.subRow q10 q16 q5)
                       have q50 := Tropic.Lin.rzPlus _ _ _ q49 _ (@Tropic.Lin.rzNeg q10 q21 _ (@Tropic.Lin.radd q10 q21 q18 _ (Tropic.spot_intro q10 q21 6 q18 17 rfl rfl) q12 _ (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl) q16 _
                         (Tropic.spot_intro q10 q21 13 q16 17 rfl rfl) (@Tropic.Op.subRow q10 q16 q12)))
                       have q52 := Tropic.Mag.strong _ _ q19 _ _ _ (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl) _ _ (Tropic.spot_intro q10 q21 2 q6 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_d q2))) q15
                       have q65 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzPlus q10 q21 _ (@Tropic.Lin.radd q10 q21 _ _ (@Tropic.spot_intro q10 q21 15 _ 17 rfl rfl) x _ (Tropic.spot_intro q10 q21 5 x 17 rfl rfl) q5 _
                         (Tropic.spot_intro q10 q21 4 q5 17 rfl rfl) (@Tropic.Op.subRow q10 q5 x)) _ q50)
                       have q68 := fun (q66 : ¬Tropic.Good q10 true false q12) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q66)
                       have q69 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl) (Classical.byContradiction q68)
                       have q70 := Tropic.Lin.plus _ _ _ _ _ q65 (Tropic.Pack.spot (Nat.pow 17 0)) q69
                       have q72 := Tropic.spot_intro q10 q21 15 (Tropic.Op.sub q10 q5 x) 17 rfl rfl
                       have q73 := @Iff.mp _ (Tropic.Good q10 true true (Tropic.Op.sub q10 q5 x)) (Tropic.Op.leSub q10 q5 x) l
                       have q74 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q10 q21 6 q18 17 rfl rfl) (Classical.byContradiction q36)
                       have q75 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q72 q73) (Tropic.Pack.spot (Nat.pow 17 6)) q74
                       have q82 := Tropic.Mag.twoMark q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 (Tropic.Mag.join q10 q19 q6) q14) (Scale.v q3.h))
                       have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl) _ _ (Tropic.spot_intro q10 q21 7 q11 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q15 _
                         (@Tropic.Mag.weak q10 q21 _ q14 q11 _ (Tropic.spot_intro q10 q21 7 q11 17 rfl rfl) q12 _ (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl) (And.left q8) (Tropic.Step.cmp_z _ _ _ _ q13) (@Tropic.Mag.rightMark q10 _ _ q14
                         (Tropic.Mag.leftMark _ _ _ _ q44))) (@Tropic.checked q10 q21 _ 17 rfl rfl)
                       have q88 := @Iff.mp _ (¬Tropic.Cmp q10 q14 (Scale.v q3.h) q12) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q8))
                       have q89 := Tropic.Mag.weak _ _ _ q30 _ _ (@Tropic.spot_intro q10 q21 8 _ 17 rfl rfl) _ _ (@Tropic.spot_intro q10 q21 9 _ 17 rfl rfl) (@Tropic.Step.cost_lb q10 _) (Tropic.Step.cmp_z _ _ _ _ q88) q82
                       have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q21 _ _ _ (@Tropic.spot_intro q10 q21 9 _ 17 rfl rfl) (@Tropic.Mag.rightMark q10 _ _ _ q44)) _ q89
                       have q91 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q21 _ _ (@Tropic.Mag.ofOne q10 q21 _ (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl))) _ q90
                       have q92 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl) _ _ (@Tropic.spot_intro q10 q21 8 _ 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q8))) q15 _ q91
                         (@Tropic.checked q10 q21 _ 17 rfl rfl)
                       have q94 := @Iff.mp _ (¬Tropic.Cmp q10 (Scale.v q3.h) q19 q12) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q8))
                       have q95 := Tropic.Mag.weak _ _ _ q30 _ _ (Tropic.spot_intro q10 q21 10 q19 17 rfl rfl) _ _ (@Tropic.spot_intro q10 q21 11 _ 17 rfl rfl) (Tropic.Step.cost_lb q10 q19) (Tropic.Step.cmp_z _ _ _ _ q94) q82
                       have q96 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q10 q21 _ q19 _ (@Tropic.spot_intro q10 q21 11 _ 17 rfl rfl) (@Tropic.Mag.leftMark q10 _ q19 q6 q45)) _ q95
                       have q97 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q21 _ _ (@Tropic.Mag.ofOne q10 q21 _ (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl))) _ q96
                       have q98 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl) _ _ (Tropic.spot_intro q10 q21 10 q19 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ q8))) q15 _ q97
                         (@Tropic.checked q10 q21 _ 17 rfl rfl)
                       have q108 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzPlus q10 q21 _ (@Tropic.Lin.radd q10 q21 _ _ q72 x _ (Tropic.spot_intro q10 q21 5 x 17 rfl rfl) q5 _ (Tropic.spot_intro q10 q21 4 q5 17 rfl rfl)
                         (@Tropic.Op.subRow q10 q5 x)) _ q50)
                       have q109 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl) (Classical.byContradiction q68)
                       have q110 := Tropic.Lin.plus _ _ _ _ _ q108 (Tropic.Pack.spot (Nat.pow 17 0)) q109
                       have q112 := @Iff.mp _ (Tropic.Good q10 true true q20) (Tropic.Op.leSub q10 q16 q5) (@And.left _ _ m)
                       have q113 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro q10 q21 14 q20 17 rfl rfl) q112
                       have q114 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q72 q73) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))) q113
                       have q118 := fun (q116 : Tropic.Good q10 true true q18) => @Iff.mp (1 < q16) _ (Tropic.Op.ltNot q10 q12 q16) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q10 q16 q12) q116)
                       have q120 := fun (q107 : ¬Tropic.Cmp q10 q30 q18 x) => have q111 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q21 5 x 17 rfl rfl) q107 :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 17 5))) q111 _ q114 :); (Tropic.Lin.finish q10 q21 true q18 true (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro q10 q21 6 q18 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 15)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                               (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap
                                                                               (Tropic.Pack.spot (Nat.pow 17 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 0)))
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))))))) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                               (Nat.pow 17 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))))))
                                                                               (Tropic.Lin.plus _ _ _ _ _ q110 _ q115) 0 (@Tropic.checked q10 q21 _ 17 rfl rfl) q118 :)
                       have q124 := fun (q121 : Tropic.Good q10 false false q18) => have q122 := (@Iff.mpr _ (Tropic.Good q10 true true q18) (Tropic.Op.leSub q10 q16 q12) (Tropic.Step.of_zero _ _ true q121) :);
                         (@Iff.mp (1 < q16) _ (Tropic.Op.ltNot q10 q12 q16) (And.left (gaps_floorWide q2)) q122 :)
                       have q125 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q21 6 q18 17 rfl rfl) _ _ (Tropic.spot_intro q10 q21 5 x 17 rfl rfl) (Classical.byContradiction q120) q124 q82
                       have q127 := Tropic.checked q10 q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 17 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4))
                         (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))))))) 17 rfl rfl
                       have q131 := fun (q1 : ¬Scale.Mod q4 q7) => have q26 := (Tropic.Mag.plus _ _ _ _ q25 _ (@Tropic.Mag.ofUnit q10 q21 _ _ (@Tropic.Mag.ofMul q10 q21 q5 _ (@Tropic.spot_intro q10 q21 4 q5 17 rfl rfl) _ _ q22 q7 _
                         (@Tropic.spot_intro q10 q21 1 q7 17 rfl rfl) (@Tropic.Op.divRow q10 q5 q6) (@Tropic.Step.cmp_z q10 q19 q7 q12 q1))) :); have q27 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 _ _ _ (@Tropic.Mag.ofOne q10 _ _
                         (@Tropic.spot_intro q10 _ 0 q12 17 rfl rfl))) _ q26 :); have q55 := (fun (q53 : Tropic.Good q10 false false q5) => Tropic.Step.cmp_z q10 q19 q7 q12 q1 (@Tropic.Step.prod_left q10 q5 _ q7
                         (@Tropic.Op.divRow q10 q5 q6) q53) :); have q60 := (fun (q51 : Tropic.Cmp q10 q30 q5 q12) => have q56 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q21 4 q5 17 rfl rfl) _ _
                         (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl) q51 q55 (Tropic.Mag.twoMark q10 q19) :); have q57 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q10 q21 q19 _ (@Tropic.Mag.ofMul q10 q21 q5 _
                         (Tropic.spot_intro q10 q21 4 q5 17 rfl rfl) _ _ q22 q7 _ (Tropic.spot_intro q10 q21 1 q7 17 rfl rfl) (@Tropic.Op.divRow q10 q5 q6) (@Tropic.Step.cmp_z q10 q19 q7 q12 q1))) _ (Tropic.Mag.plus _ _ _ _ q52 _ q56) :);
                         have q58 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q10 q21 q19 _ (@Tropic.Mag.ofUnit q10 q21 q19 _ (@Tropic.Mag.ofOne q10 q21 _ (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl))) _ (@Tropic.Mag.ofUnit q10 q21 q19 _
                         (Tropic.Mag.negUnit _ _ _ q24))) _ q57 :); have q59 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl) _ _ (Tropic.spot_intro q10 q21 1 q7 17 rfl rfl) q1 q15 _ q58
                         (@Tropic.checked q10 q21 _ 17 rfl rfl) :); (Tropic.Mag.finish _ _ q59 :) :); have q61 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl) q60 :);
                         have q62 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q5 _ q50) (Tropic.Pack.spot (Nat.pow 17 0)) q61 :); have q100 := (fun (q63 : Tropic.Cmp q10 q30 q5 q20) => have q79 := (fun
                         (q77 : Tropic.Good q10 true false q20) => have q78 := (Tropic.Step.sign_zero _ _ q77 (@Iff.mp _ _ (@Tropic.Op.leSub q10 q16 q5) (@And.left _ _ m)) :); (Tropic.Step.cmp_link _ _ _ _ q63 q55 q78 :) :);
                         have q81 := (fun (q64 : ¬Tropic.Cmp q10 q30 q20 x) => have q71 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q10 q21 5 x 17 rfl rfl) q64 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 17 5))) q71 _ q75 :); (Tropic.Lin.finish q10 q21 true q20 false (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.spot_intro q10 q21 14 q20 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 15)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                         (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))))))) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))
                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15))) (Tropic.Pack.spot (Nat.pow 17 6))))) (Tropic.Lin.plus _ _ _ _ _ q70 _ q76) 0 (@Tropic.checked q10 q21 _ 17 rfl rfl) q79 :) :);
                         have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q10 q21 14 q20 17 rfl rfl) _ _ (Tropic.spot_intro q10 q21 5 x 17 rfl rfl) (Classical.byContradiction q81) (Tropic.Step.cmp_link _ _ _ _ q63 q55) q82 :);
                         have q84 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q10 q21 _ q30 q5 _ (Tropic.spot_intro q10 q21 4 q5 17 rfl rfl) q20 _ (Tropic.spot_intro q10 q21 14 q20 17 rfl rfl) q63 q55
                         (@Tropic.Mag.twoMark q10 _)) _ q83 :); have q85 := (Tropic.Mag.plus _ _ _ _ q27 _ (Tropic.Mag.plus _ _ _ _ q47 _ q84) :); have q86 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl) _ _
                         (Tropic.spot_intro q10 q21 1 q7 17 rfl rfl) q1 q15 _ q85 (@Tropic.checked q10 q21 _ 17 rfl rfl) :); have q93 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q86 q87) q92 :); (Tropic.Mag.finish _ _
                         (Tropic.Mag.joinOut _ _ _ _ q93 q98) :) :); have q101 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q10 q21 14 q20 17 rfl rfl) q100 :); have q105 := (fun (q48 : ¬Tropic.Cmp q10 q30 q5 q18) =>
                         have q102 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q10 q21 6 q18 17 rfl rfl) q48 :); have q103 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))) q101
                         (Tropic.Pack.spot (Nat.pow 17 6)) q102 :); (Tropic.Lin.finish q10 q21 false q5 false (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro q10 q21 4 q5 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13)))) (Tropic.Pack.swap (Tropic.Pack.plus
                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13)))))) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.plus (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 17 14))) (Tropic.Pack.spot (Nat.pow 17 6)))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q103) 0 (@Tropic.checked q10 q21 _ 17 rfl rfl) q55 :) :); have q106 := (Tropic.Mag.weak _ _ _ _ _ _
                         (Tropic.spot_intro q10 q21 4 q5 17 rfl rfl) _ _ (Tropic.spot_intro q10 q21 6 q18 17 rfl rfl) (Classical.byContradiction q105) q55 q82 :); have q126 := (Tropic.Mag.plus _ _ _ _ q47 _
                         (Tropic.Mag.plus _ _ _ _ q106 _ q125) :); have q128 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q10 q21 0 q12 17 rfl rfl) _ _ (Tropic.spot_intro q10 q21 1 q7 17 rfl rfl) q1 q15 _
                         (Tropic.Mag.plus _ _ _ _ q27 _ q126) q127 :); have q129 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q128 q87) q92 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q129 q98) :)
                       exact Classical.byContradiction q131)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                   let q2 := z.toParams
                                                                   let q3 := q2.toSettings
                                                                   let q4 := q3.G
                                                                   let q5 := peak z s
                                                                   let q6 := x - q5
                                                                   let q7 := Scale.v (Params.d q2)
                                                                   let q8 := q6 / q7
                                                                   have q9 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                   have q10 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                   let q11 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q10 }
                                                                   let q12 := q3.bar
                                                                   let q13 := Tropic.Step.one q11
                                                                   have q14 := @Iff.mp _ (¬Tropic.Cmp q11 (Scale.v q3.u) q12 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                                   let q15 := Scale.v q3.r
                                                                   have q16 := Tropic.Step.cmp_link q11 q15 q12 q13 (And.left q9) (Tropic.Step.cmp_z _ _ _ _ q14)
                                                                   let q17 := floorWide q2
                                                                   have q18 := @Iff.mp _ (¬Tropic.Cmp q11 q17 q7 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                                   let q19 := Tropic.Op.inv q11 q7
                                                                   let q20 := Tropic.Op.sub q11 q5 x
                                                                   let q21 := Scale.v q3.h
                                                                   let q22 := Scale.v q4
                                                                   let q23 := Tropic.Op.sub q11 q17 x
                                                                   let q24 := Tropic.Op.sub q11 q17 q5
                                                                   let q25 : (Tropic.Basis q11) := { base := 17, env := Tropic.fork q11 7 (Tropic.fork q11 3 (Tropic.fork q11 1 (Tropic.fork q11 0 (fun h => q13) fun h => q8)
                                                                                                       (Tropic.fork q11 2 (fun h => q7) fun h => q19)) (Tropic.fork q11 5 (Tropic.fork q11 4 (fun h => q6) fun h => x) (Tropic.fork q11 6
                                                                                                       (fun h => q20) fun h => q12))) (Tropic.fork q11 11 (Tropic.fork q11 9 (Tropic.fork q11 8 (fun h => q21) fun h =>
                                                                     Tropic.Step.cost q11 q21) (Tropic.fork q11 10 (fun h => q22) fun h => Tropic.Step.cost q11 q22)) (Tropic.fork q11 13 (Tropic.fork q11 12 (fun h => q23) fun h => q17)
                                                                     (Tropic.fork q11 14 (fun h => Tropic.Op.sub q11 q17 q13) (Tropic.fork q11 15 (fun h => q5) fun h => q24)))) }
                                                                   have q26 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q11 q25 2 q7 17 rfl rfl) _ _ (Tropic.spot_intro q11 q25 3 q19 17 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q19)
                                                                     (Tropic.Step.cmp_z _ _ _ _ q18)
                                                                   let q27 := Tropic.Mag.join q11 (Tropic.Mag.join q11 (Tropic.Mag.join q11 q22 q7) q15) q21
                                                                   have q28 := Tropic.Mag.ofUnit _ _ q27 _ (Tropic.Mag.negUnit _ _ _ q26)
                                                                   have q31 := Tropic.Mag.strong _ _ q27 _ _ _ (Tropic.spot_intro q11 q25 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q11 q25 2 q7 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                     (@And.left _ _ (@gaps_d q2))) q16
                                                                   have q32 := And.right (@And.left _ _ (@Tropic.Op.impApp _ _ (@Ticket.wide z s x i) a))
                                                                   let q34 := Tropic.Step.two q11
                                                                   have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q25 12 q23 17 rfl rfl) _ _ (Tropic.spot_intro q11 q25 5 x 17 rfl rfl) _ _
                                                                     (Tropic.spot_intro q11 q25 13 q17 17 rfl rfl) (Tropic.Op.subRow q11 q17 x)
                                                                   have q36 := Tropic.Lin.rzPlus _ _ _ q35 _ (@Tropic.Lin.rzNeg q11 q25 _ (@Tropic.Lin.radd q11 q25 _ _ (@Tropic.spot_intro q11 q25 14 _ 17 rfl rfl) q13 _
                                                                     (Tropic.spot_intro q11 q25 0 q13 17 rfl rfl) q17 _ (Tropic.spot_intro q11 q25 13 q17 17 rfl rfl) (@Tropic.Op.subRow q11 q17 q13)))
                                                                   have q39 := @Iff.mp _ (Tropic.Good q11 true true q23) (Tropic.Op.leSub q11 q17 x) (@And.left _ _ hy)
                                                                   have q40 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q11 q25 12 q23 17 rfl rfl) q39
                                                                   have q43 := fun (q41 : ¬Tropic.Good q11 true false (Tropic.Op.sub q11 q17 q13)) => @Iff.mp (1 < q17) _ (Tropic.Op.ltNot q11 q13 q17) (@And.left _ _ (@gaps_floorWide q2))
                                                                     (@Iff.mpr _ _ (@Tropic.Op.leSub q11 q17 q13) (@Tropic.Step.sign_cover q11 _ q41))
                                                                   have q44 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro q11 q25 14 _ 17 rfl rfl) (Classical.byContradiction q43)
                                                                   have q45 := Tropic.Lin.plus q11 q25 true q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))) q40 (Tropic.Pack.spot (Nat.pow 17 14)) q44
                                                                   have q47 := fun (q33 : ¬Tropic.Cmp q11 q34 q13 x) => have q37 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q25 5 x 17 rfl rfl) q33 :);
                                                                     have q38 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q36) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q37 :);
                                                                     (Tropic.Lin.finish q11 q25 true q13 true (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro q11 q25 0 q13 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 17 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 14)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 17 13)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12)))
                                                                        (Tropic.Pack.spot (Nat.pow 17 14)))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q45) 0 (@Tropic.checked q11 q25 _ 17 rfl rfl) (Tropic.Step.pos_one q11) :)
                                                                   have q48 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q47) q16
                                                                   have q49 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q11 q27 _ q15 (@Tropic.Mag.leftMark q11 q27 _ q21 (@Tropic.Mag.rootMark q11 q27)))
                                                                   have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q25 5 x 17 rfl rfl) _ _ (Tropic.spot_intro q11 q25 0 q13 17 rfl rfl) q32 q48 q49
                                                                   have q52 := Tropic.Lin.ofZero _ _ false q6 _ (@Tropic.Lin.rzPlus q11 q25 _ (@Tropic.Lin.radd q11 q25 q6 _ (Tropic.spot_intro q11 q25 4 q6 17 rfl rfl) q5 _
                                                                     (@Tropic.spot_intro q11 q25 15 q5 17 rfl rfl) x _ (Tropic.spot_intro q11 q25 5 x 17 rfl rfl) (@Tropic.Op.subRow q11 x q5)) _ (@Tropic.Lin.radd q11 q25 q20 _
                                                                     (Tropic.spot_intro q11 q25 6 q20 17 rfl rfl) x _ (Tropic.spot_intro q11 q25 5 x 17 rfl rfl) q5 _ (@Tropic.spot_intro q11 q25 15 q5 17 rfl rfl)
                                                                     (@Tropic.Op.subRow q11 q5 x)))
                                                                   have q62 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q25 6 q20 17 rfl rfl) _ _ (Tropic.spot_intro q11 q25 5 x 17 rfl rfl) _ _
                                                                     (Tropic.spot_intro q11 q25 15 q5 17 rfl rfl) (Tropic.Op.subRow q11 q5 x)
                                                                   have q63 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q11 q25 16 q24 17 rfl rfl) _ _ (Tropic.spot_intro q11 q25 15 q5 17 rfl rfl) _ _
                                                                     (Tropic.spot_intro q11 q25 13 q17 17 rfl rfl) (Tropic.Op.subRow q11 q17 q5)
                                                                   have q64 := Tropic.Lin.rzPlus _ _ _ q63 _ (@Tropic.Lin.rzNeg q11 q25 _ (@Tropic.Lin.radd q11 q25 _ _ (@Tropic.spot_intro q11 q25 14 _ 17 rfl rfl) q13 _
                                                                     (Tropic.spot_intro q11 q25 0 q13 17 rfl rfl) q17 _ (Tropic.spot_intro q11 q25 13 q17 17 rfl rfl) (@Tropic.Op.subRow q11 q17 q13)))
                                                                   have q65 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q62 _ q64)
                                                                   have q68 := fun (q66 : ¬Tropic.Good q11 true false q13) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q66)
                                                                   have q69 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q11 q25 0 q13 17 rfl rfl) (Classical.byContradiction q68)
                                                                   have q70 := Tropic.Lin.plus _ _ _ _ _ q65 (Tropic.Pack.spot (Nat.pow 17 0)) q69
                                                                   have q72 := @Iff.mp _ (Tropic.Good q11 true true q24) (Tropic.Op.leSub q11 q17 q5) (@And.left _ _ m)
                                                                   have q73 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro q11 q25 16 q24 17 rfl rfl) q72
                                                                   have q74 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q11 q25 14 _ 17 rfl rfl) (Classical.byContradiction q43)
                                                                   have q75 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16))) q73 (Tropic.Pack.spot (Nat.pow 17 14)) q74
                                                                   have q86 := Tropic.checked q11 q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))))
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2))
                                                                     (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                     (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                     (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 17 6)))))))) 17 rfl rfl
                                                                   have q88 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q25 7 q12 17 rfl rfl) _ _ (Tropic.spot_intro q11 q25 0 q13 17 rfl rfl) (And.left q9)
                                                                     (Tropic.Step.cmp_z _ _ _ _ q14) (@Tropic.Mag.rightMark q11 q27 _ q15 (@Tropic.Mag.leftMark q11 q27 _ q21 (@Tropic.Mag.rootMark q11 q27)))
                                                                   have q89 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q25 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q11 q25 7 q12 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                     (@And.right _ _ (@gaps_d q2))) q16 _ q88 (@Tropic.checked q11 q25 _ 17 rfl rfl)
                                                                   have q90 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q11 q25 0 q13 17 rfl rfl)
                                                                   have q91 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q25 9 _ 17 rfl rfl) (@Tropic.Mag.rightMark q11 q27 _ q21 (@Tropic.Mag.rootMark q11 q27))
                                                                   have q92 := @Iff.mp _ (¬Tropic.Cmp q11 q15 q21 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q9))
                                                                   have q93 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q11 q25 8 q21 17 rfl rfl) _ _ (@Tropic.spot_intro q11 q25 9 _ 17 rfl rfl) (Tropic.Step.cost_lb q11 q21)
                                                                     (Tropic.Step.cmp_z _ _ _ _ q92) (Tropic.Mag.twoMark q11 q27)
                                                                   have q94 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q90) _ (Tropic.Mag.plus _ _ _ _ q91 _ q93)
                                                                   have q95 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q25 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q11 q25 8 q21 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                     (@And.left _ _ (@And.right _ _ q9))) q16 _ q94 (@Tropic.checked q11 q25 _ 17 rfl rfl)
                                                                   have q97 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q11 q27 _ q15 (@Tropic.Mag.leftMark q11 q27 _ q21 (@Tropic.Mag.rootMark q11 q27)))
                                                                   have q98 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q11 q25 11 _ 17 rfl rfl) q97
                                                                   have q99 := @Iff.mp _ (¬Tropic.Cmp q11 q21 q22 q13) (@Iff.refl _) (@And.right _ _ (@And.right _ _ q9))
                                                                   have q100 := Tropic.Mag.weak _ _ _ q34 _ _ (Tropic.spot_intro q11 q25 10 q22 17 rfl rfl) _ _ (@Tropic.spot_intro q11 q25 11 _ 17 rfl rfl) (Tropic.Step.cost_lb q11 q22)
                                                                     (Tropic.Step.cmp_z _ _ _ _ q99) (Tropic.Mag.twoMark q11 q27)
                                                                   have q101 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q27 _ q90) _ (Tropic.Mag.plus _ _ _ _ q98 _ q100)
                                                                   have q102 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q25 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q11 q25 10 q22 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _)
                                                                     (@And.right _ _ (@And.right _ _ q9))) q16 _ q101 (@Tropic.checked q11 q25 _ 17 rfl rfl)
                                                                   have q104 := fun (q1 : ¬Scale.Mod q4 q8) => have q29 := (Tropic.Mag.plus _ _ _ _ q28 _ (@Tropic.Mag.ofUnit q11 q25 q27 _ (@Tropic.Mag.ofMul q11 q25 q6 _
                                                                     (@Tropic.spot_intro q11 q25 4 q6 17 rfl rfl) q19 _ (Tropic.spot_intro q11 q25 3 q19 17 rfl rfl) q8 _ (@Tropic.spot_intro q11 q25 1 q8 17 rfl rfl)
                                                                     (@Tropic.Op.divRow q11 q6 q7) (@Tropic.Step.cmp_z q11 q22 q8 q13 q1))) :); have q30 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q11 _ _ _ (@Tropic.Mag.ofOne q11 _ _
                                                                     (@Tropic.spot_intro q11 _ 0 q13 17 rfl rfl))) _ q29 :); have q57 := (fun (q55 : Tropic.Good q11 false false q6) => have q56 := (Tropic.Step.prod_left q11 q6 q19 q8
                                                                     (Tropic.Op.divRow q11 q6 q7) q55 :); (Tropic.Step.cmp_z q11 q22 q8 q13 q1 q56 :) :); have q59 := (fun (q51 : ¬Tropic.Cmp q11 q34 q6 q20) =>
                                                                     have q53 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q11 q25 6 q20 17 rfl rfl) q51 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ q52 (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 17 6))) q53 :); (Tropic.Lin.finish q11 q25 false q6 false (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro q11 q25 4 q6 17 rfl rfl)
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 15))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 17 15))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6)))) q54 0 (@Tropic.checked q11 q25 _ 17 rfl rfl) q57 :) :);
                                                                     have q60 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q25 4 q6 17 rfl rfl) _ _ (Tropic.spot_intro q11 q25 6 q20 17 rfl rfl) (Classical.byContradiction q59) q57
                                                                     (Tropic.Mag.twoMark q11 q27) :); have q80 := (fun (q77 : Tropic.Good q11 true false q20) => have q78 := (Tropic.Step.sign_zero _ _ q77 (@Iff.mp _ _
                                                                     (@Tropic.Op.leSub q11 q5 x) l) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q57 q78 :) :); have q82 := (fun (q61 : ¬Tropic.Cmp q11 q34 q20 x) =>
                                                                     have q71 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q11 q25 5 x 17 rfl rfl) q61 :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 17 5))) q71 _ q75 :); (Tropic.Lin.finish q11 q25 true q20 false (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro q11 q25 6 q20 17 rfl rfl)
                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5)))
                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 16)) (Tropic.Pack.spot
                                                                     (Nat.pow 17 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 14))
                                                                     (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))))))) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                     (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 16))) (Tropic.Pack.spot (Nat.pow 17 14)))))
                                                                     (Tropic.Lin.plus _ _ _ _ _ q70 _ q76) 0 (@Tropic.checked q11 q25 _ 17 rfl rfl) q80 :) :); have q83 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q59) q57 :);
                                                                     have q84 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q11 q25 6 q20 17 rfl rfl) _ _ (Tropic.spot_intro q11 q25 5 x 17 rfl rfl) (Classical.byContradiction q82) q83
                                                                     (Tropic.Mag.twoMark q11 q27) :); have q85 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q31 _ q50) _ (Tropic.Mag.plus _ _ _ _ q60 _ q84) :);
                                                                     have q87 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q11 q25 0 q13 17 rfl rfl) _ _ (Tropic.spot_intro q11 q25 1 q8 17 rfl rfl) q1 q16 _
                                                                     (Tropic.Mag.plus _ _ _ _ q30 _ q85) q86 :); have q96 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q87 q89) q95 :);
                                                                     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q96 q102) :)
                                                                   exact Classical.byContradiction q104))] at k
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := q2.toSettings
   let q4 := Scale.v q3.u
   let q5 := q3.G
   have q6 := Here.ticket hy hs
   let q7 := Scale.R.val (Ticket.rent q6)
   let q8 := peak z s
   have q9 := Here.ticket (here_peak z s) hs
   let q10 := Scale.R.val (Ticket.rent q9)
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Scale.v q3.h
   let q14 := Scale.v q5
   let q15 := Tropic.Step.one q12
   have q16 := @Iff.mp _ (¬Tropic.Cmp q12 q13 q14 q15) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q3))
   have q17 := Tropic.Step.cmp_link q12 (Scale.v q3.sharp) q14 q15 (@And.right _ _ (@Settings.on_sharp q3)) (Tropic.Step.cmp_z _ _ _ _ q16)
   let q18 := Scale.v q3.r
   let q19 := floorWide q2
   let q20 := Scale.v (Params.d q2)
   let q21 := Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q18 q13) q14) q19) q20
   have q22 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q21)
   have q23 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q22)
   let q24 := x - q8
   let q25 := q24 / q20
   let q26 := Tropic.Op.sub q12 q8 x
   let q27 := Scale.res q5 q25
   let q28 := q25 - Scale.R.val q27
   let q29 := q7 - q10
   let q30 := Scale.res q5 (q8 / q20)
   let q31 := max (Scale.R.val (Ticket.rent q6 - (q30 + q27)) - Scale.R.val (Ticket.rent q9 - q30)) 0
   have q32 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q33 := Tropic.Op.sub q12 x (q8 + 3 * q19)
   let q34 := slotCap q2
   let q35 := q10 - q7
   let q36 := max q35 0
   let q37 := Tropic.Step.zero q12
   let q38 : (Tropic.Basis q12) := { base := 27, env := Tropic.fork q12 18 (Tropic.fork q12 8 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => q15) fun h => q13) (Tropic.fork q12 2 (fun h => Tropic.Step.cost q12 q13)
                                       fun h => q14)) (Tropic.fork q12 5 (Tropic.fork q12 4 (fun h => Tropic.Step.cost q12 q14) fun h => q25) (Tropic.fork q12 6 (fun h => Tropic.Step.cost q12 q19) (Tropic.fork q12 7 (fun h => q19) fun h =>
                                       q20)))) (Tropic.fork q12 13 (Tropic.fork q12 10 (Tropic.fork q12 9 (fun h => Tropic.Op.inv q12 q20) fun h => q24) (Tropic.fork q12 11 (fun h => q26) (Tropic.fork q12 12 (fun h =>
                                       Tropic.Step.cost q12 q20) fun h => q3.bar))) (Tropic.fork q12 15 (Tropic.fork q12 14 (fun h => q28) fun h => q29) (Tropic.fork q12 16 (fun h => q10) (Tropic.fork q12 17 (fun h => q7) fun h =>
                                       Scale.R.val q30))))) (Tropic.fork q12 27 (Tropic.fork q12 22 (Tropic.fork q12 20 (Tropic.fork q12 19 (fun h => Scale.R.val q27) fun h => Scale.R.val q30 + Scale.R.val q27) (Tropic.fork q12 21 (fun h =>
     q7 - Scale.R.val (q30 + q27)) fun h => q10 - Scale.R.val q30)) (Tropic.fork q12 24 (Tropic.fork q12 23 (fun h => Scale.R.val (Ticket.rent q6 - (q30 + q27)) - Scale.R.val (Ticket.rent q9 - q30)) fun h => Tropic.Op.sub q12 q31
     (Scale.R.val (Ticket.rent q6 - (q30 + q27)) - Scale.R.val (Ticket.rent q9 - q30))) (Tropic.fork q12 25 (fun h => q31) (Tropic.fork q12 26 (fun h => x) fun h => q8)))) (Tropic.fork q12 32 (Tropic.fork q12 29 (Tropic.fork q12 28
     (fun h => 3 * q19) fun h => q8 + 3 * q19) (Tropic.fork q12 30 (fun h => q33) (Tropic.fork q12 31 (fun h => q34) fun h => Tropic.Step.cost q12 q34))) (Tropic.fork q12 34 (Tropic.fork q12 33 (fun h => q35) fun h =>
     Tropic.Op.sub q12 q36 q35) (Tropic.fork q12 35 (fun h => q36) (Tropic.fork q12 36 (fun h => Tropic.Op.sub q12 q36 q37) fun h => q37))))) }
   have q39 := Tropic.spot_intro q12 q38 2 (Tropic.Step.cost q12 q13) 27 rfl rfl
   have q40 := Tropic.Mag.marked _ _ _ _ _ q39 (Tropic.Mag.rightMark _ _ _ _ q23)
   have q41 := @Iff.mp _ (¬Tropic.Cmp q12 q18 q13 q15) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))
   let q42 := Tropic.Step.two q12
   have q43 := Tropic.Mag.weak q12 q38 q21 q42 q13 (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.spot_intro q12 q38 1 q13 27 rfl rfl) (Tropic.Step.cost q12 q13) (Tropic.Pack.spot (Nat.pow 27 2)) q39 (Tropic.Step.cost_lb q12 q13)
     (Tropic.Step.cmp_z _ _ _ _ q41) (Tropic.Mag.twoMark q12 q21)
   have q44 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 _ _ _ (@Tropic.Mag.ofOne q12 _ _ (@Tropic.spot_intro q12 _ 0 q15 27 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q40 _ q43)
   have q45 := Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q3))) q17 _ q44
     (@Tropic.checked q12 q38 _ 27 rfl rfl)
   have q46 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl)
   have q47 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q46) _ (@Tropic.Mag.plus q12 q38 q21 _ (@Tropic.Mag.marked q12 q38 q21 q14 _ (@Tropic.spot_intro q12 q38 4 _ 27 rfl rfl) (@Tropic.Mag.rightMark q12 q21 _ q14
     (Tropic.Mag.leftMark _ _ _ _ q22))) _ (@Tropic.Mag.weak q12 q38 q21 q42 q14 _ (Tropic.spot_intro q12 q38 3 q14 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 4 _ 27 rfl rfl) (@Tropic.Step.cost_lb q12 q14) (Tropic.Step.cmp_z _ _ _ _ q16)
     (Tropic.Mag.twoMark q12 q21)))
   have q48 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) _ _ (Tropic.spot_intro q12 q38 3 q14 27 rfl rfl) q16 q17 _ q47 (@Tropic.checked q12 q38 _ 27 rfl rfl)
   have q51 := Tropic.Mag.rootMark q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q13 q14) q4) q18)
   have q52 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q51)
   have q53 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q38 4 _ 27 rfl rfl) (Tropic.Mag.rightMark _ _ _ _ q52)
   have q54 := Tropic.Mag.plus _ _ _ _ q53 _ (@Tropic.Mag.weak q12 q38 _ q42 q14 _ (Tropic.spot_intro q12 q38 3 q14 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 4 _ 27 rfl rfl) (@Tropic.Step.cost_lb q12 q14) (Tropic.Step.cmp_z _ _ _ _ q16)
     (@Tropic.Mag.twoMark q12 _))
   have q55 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q38 _ _ q46) _ q54
   have q56 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) _ _ (Tropic.spot_intro q12 q38 3 q14 27 rfl rfl) q16 q17 _ q55 (@Tropic.checked q12 q38 _ 27 rfl rfl)
   have q58 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q38 _ (@Tropic.Lin.radd q12 q38 q29 _ (Tropic.spot_intro q12 q38 15 q29 27 rfl rfl) q10 _ (@Tropic.spot_intro q12 q38 16 q10 27 rfl rfl) q7 _
     (@Tropic.spot_intro q12 q38 17 q7 27 rfl rfl) (@Tropic.Op.subRow q12 q7 q10))) _ (@Tropic.Lin.rzPlus q12 q38 _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 18 _ 27 rfl rfl) _ _
     (@Tropic.spot_intro q12 q38 19 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 20 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 21 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 20 _ 27 rfl rfl) q7 _
     (@Tropic.spot_intro q12 q38 17 q7 27 rfl rfl) (@Tropic.Op.subRow q12 q7 _)))
   have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q38 _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 22 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 18 _ 27 rfl rfl) q10 _
     (@Tropic.spot_intro q12 q38 16 q10 27 rfl rfl) (@Tropic.Op.subRow q12 q10 _))) _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 23 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 22 _ 27 rfl rfl) _ _
     (@Tropic.spot_intro q12 q38 21 _ 27 rfl rfl) (@Tropic.Op.subRow q12 _ _))
   have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q38 _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 24 _ 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 23 _ 27 rfl rfl) q31 _
     (@Tropic.spot_intro q12 q38 25 q31 27 rfl rfl) (@Tropic.Op.subRow q12 q31 _))) _ (@Tropic.Lin.rzNeg q12 q38 _ (@Tropic.Lin.radd q12 q38 q28 _ (Tropic.spot_intro q12 q38 14 q28 27 rfl rfl) _ _
     (@Tropic.spot_intro q12 q38 19 _ 27 rfl rfl) q25 _ (Tropic.spot_intro q12 q38 5 q25 27 rfl rfl) (@Tropic.Op.subRow q12 q25 _)))
   have q61 := Tropic.Lin.rzPlus _ _ _ q58 _ (Tropic.Lin.rzPlus _ _ _ q59 _ q60)
   let q67 := Tropic.Mag.join q12 q18 q4
   have q68 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q12 q67)
   have q72 := @Iff.mp _ (¬Tropic.Cmp q12 q4 q3.bar q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q73 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
   have q74 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q12 q67)
   have q75 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q12 q38 13 _ 27 rfl rfl) _ _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) (And.left q73) (@Tropic.Step.cmp_z q12 q4 _ q15 q72) q74
   have q76 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 13 _ 27 rfl rfl) q72 q17 _ q75 (@Tropic.checked q12 q38 _ 27 rfl rfl)
   have q82 := @Iff.mp _ (¬Tropic.Cmp q12 q19 q20 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
   have q85 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q38 6 _ 27 rfl rfl) (@Tropic.Mag.leftMark q12 _ q19 q4 (@Tropic.Mag.leftMark q12 _ _ q34 (@Tropic.Mag.rootMark q12 _)))
   have q86 := @Iff.mp _ (¬Tropic.Cmp q12 q4 q19 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
   have q87 := Tropic.spot_intro q12 q38 6 (Tropic.Step.cost q12 q19) 27 rfl rfl
   let q88 := Tropic.Mag.join q12 (Tropic.Mag.join q12 q19 q4) q34
   have q89 := Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q12 q38 7 q19 27 rfl rfl) _ _ q87 (Tropic.Step.cost_lb q12 q19) (Tropic.Step.cmp_z _ _ _ _ q86) (Tropic.Mag.twoMark q12 q88)
   have q91 := @Iff.mp _ (¬Tropic.Cmp q12 q4 q20 q15) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
   have q92 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q38 8 q20 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 9 _ 27 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q91)
   have q93 := Tropic.Mag.ofUnit _ _ q88 _ (Tropic.Mag.negUnit _ _ _ q92)
   have q97 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q38 _ (@Tropic.Lin.radd q12 q38 q26 _ (Tropic.spot_intro q12 q38 11 q26 27 rfl rfl) x _ (@Tropic.spot_intro q12 q38 26 x 27 rfl rfl) q8 _
     (@Tropic.spot_intro q12 q38 27 q8 27 rfl rfl) (@Tropic.Op.subRow q12 q8 x))) _ (@Tropic.Lin.rzNeg q12 q38 _ (@Tropic.Lin.radd q12 q38 q24 _ (Tropic.spot_intro q12 q38 10 q24 27 rfl rfl) q8 _
     (@Tropic.spot_intro q12 q38 27 q8 27 rfl rfl) x _ (@Tropic.spot_intro q12 q38 26 x 27 rfl rfl) (@Tropic.Op.subRow q12 x q8)))
   have q107 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q38 11 q26 27 rfl rfl) _ _ (Tropic.spot_intro q12 q38 26 x 27 rfl rfl) _ _ (Tropic.spot_intro q12 q38 27 q8 27 rfl rfl) (Tropic.Op.subRow q12 q8 x)
   have q108 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q12 q38 _ _ (@Tropic.spot_intro q12 q38 28 _ 27 rfl rfl) q19 _ (Tropic.spot_intro q12 q38 7 q19 27 rfl rfl) 1 3 (@Tropic.Op.scaleMul q12 _ q19 _ 1 3 rfl (@Tropic.Op.castRow q12 3)))
   have q109 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q107 _ q108) _ (@Tropic.Lin.rzPlus q12 q38 _ (@Tropic.Lin.radd q12 q38 q8 _ (Tropic.spot_intro q12 q38 27 q8 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 28 _ 27 rfl rfl) _ _
     (@Tropic.spot_intro q12 q38 29 _ 27 rfl rfl) rfl) _ (@Tropic.Lin.radd q12 q38 q33 _ (@Tropic.spot_intro q12 q38 30 q33 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 29 _ 27 rfl rfl) x _ (Tropic.spot_intro q12 q38 26 x 27 rfl rfl)
     (@Tropic.Op.subRow q12 x _)))
   have q112 := @Iff.mp _ (Tropic.Good q12 true true q33) (@Tropic.Op.leSub q12 x _) u
   have q113 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro q12 q38 30 q33 27 rfl rfl) q112
   have q128 := @Iff.mp _ (¬Tropic.Cmp q12 q4 q34 q15) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
   have q129 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q38 32 _ 27 rfl rfl) (@Tropic.Mag.rightMark q12 q88 _ q34 (@Tropic.Mag.rootMark q12 q88))
   have q130 := Tropic.Mag.plus _ _ _ _ q129 _ (@Tropic.Mag.weak q12 q38 q88 q42 q34 _ (Tropic.spot_intro q12 q38 31 q34 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 32 _ 27 rfl rfl) (@Tropic.Step.cost_lb q12 q34)
     (@Tropic.Step.cmp_z q12 q4 q34 q15 q128) (Tropic.Mag.twoMark q12 q88))
   have q131 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q88 _ q46) _ q130
   have q132 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) _ _ (Tropic.spot_intro q12 q38 31 q34 27 rfl rfl) q128 q17 _ q131 (@Tropic.checked q12 q38 _ 27 rfl rfl)
   have q133 := @Iff.mp _ (¬Tropic.Cmp q12 q34 q19 q15) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
   have q134 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) _ _ (Tropic.spot_intro q12 q38 7 q19 27 rfl rfl) q133 q17 _ (@Tropic.Mag.plus q12 q38 q88 _ (Tropic.Mag.ofUnit _ _ q88 _ q46) _
     (Tropic.Mag.plus _ _ _ _ q85 _ q89)) (@Tropic.checked q12 q38 _ 27 rfl rfl)
   have q140 := Tropic.Lin.ofGood _ _ true q29 false _ _ (@Tropic.spot_intro q12 q38 24 _ 27 rfl rfl) (@Tropic.Op.maxX q12 _ q37)
   have q144 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q38 _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 34 _ 27 rfl rfl) q35 _ (@Tropic.spot_intro q12 q38 33 q35 27 rfl rfl) q36 _
     (@Tropic.spot_intro q12 q38 35 q36 27 rfl rfl) (@Tropic.Op.subRow q12 q36 q35))) _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 36 _ 27 rfl rfl) q37 _ (@Tropic.spot_intro q12 q38 37 q37 27 rfl rfl) q36 _
     (@Tropic.spot_intro q12 q38 35 q36 27 rfl rfl) (@Tropic.Op.subRow q12 q36 q37))
   have q145 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q38 _ (@Tropic.Lin.radd q12 q38 q29 _ (Tropic.spot_intro q12 q38 15 q29 27 rfl rfl) q10 _ (@Tropic.spot_intro q12 q38 16 q10 27 rfl rfl) q7 _
     (@Tropic.spot_intro q12 q38 17 q7 27 rfl rfl) (@Tropic.Op.subRow q12 q7 q10)) _ (@Tropic.Lin.radd q12 q38 q35 _ (@Tropic.spot_intro q12 q38 33 q35 27 rfl rfl) q7 _ (@Tropic.spot_intro q12 q38 17 q7 27 rfl rfl) q10 _
     (@Tropic.spot_intro q12 q38 16 q10 27 rfl rfl) (@Tropic.Op.subRow q12 q10 q7))) _ q144
   have q146 := Tropic.Step.of_zero _ _ true (@Eq.refl (Hy ℝ) q37)
   have q147 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (Tropic.spot_intro q12 q38 37 q37 27 rfl rfl) q146
   have q148 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q145) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 37))) q147
   have q150 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q38 15 q29 27 rfl rfl) _ _ (Tropic.spot_intro q12 q38 16 q10 27 rfl rfl) _ _ (Tropic.spot_intro q12 q38 17 q7 27 rfl rfl) (Tropic.Op.subRow q12 q7 q10)
   have q151 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q38 33 q35 27 rfl rfl) _ _ (Tropic.spot_intro q12 q38 17 q7 27 rfl rfl) _ _ (Tropic.spot_intro q12 q38 16 q10 27 rfl rfl) (Tropic.Op.subRow q12 q10 q7)
   have q152 := Tropic.Lin.rzPlus _ _ _ q151 _ (@Tropic.Lin.rzNeg q12 q38 _ (@Tropic.Lin.radd q12 q38 _ _ (@Tropic.spot_intro q12 q38 34 _ 27 rfl rfl) q35 _ (Tropic.spot_intro q12 q38 33 q35 27 rfl rfl) q36 _
     (@Tropic.spot_intro q12 q38 35 q36 27 rfl rfl) (@Tropic.Op.subRow q12 q36 q35)))
   have q153 := Tropic.Lin.ofZero _ _ false q29 _ (Tropic.Lin.rzPlus _ _ _ q150 _ q152)
   have q165 := Tropic.Lin.ofGood _ _ true q29 false _ _ (@Tropic.spot_intro q12 q38 34 _ 27 rfl rfl) (Tropic.Op.maxX q12 q35 q37)
   have q177 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q12 q38 _ _ q46) _ (@Tropic.Mag.plus q12 q38 _ _ (@Tropic.Mag.marked q12 q38 _ q13 _ q39 (@Tropic.Mag.leftMark q12 _ q13 q14 q52)) _ (@Tropic.Mag.weak q12 q38 _ q42 q13 _
     (Tropic.spot_intro q12 q38 1 q13 27 rfl rfl) _ _ q39 (Tropic.Step.cost_lb q12 q13) (Tropic.Step.cmp_z _ _ _ _ q41) (@Tropic.Mag.twoMark q12 _)))
   have q178 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) _ _ (Tropic.spot_intro q12 q38 1 q13 27 rfl rfl) q41 q17 _ q177 (@Tropic.checked q12 q38 _ 27 rfl rfl)
   have q183 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q46) 2
   have q184 := Tropic.Mag.marked _ _ _ _ _ q87 (@Tropic.Mag.rightMark q12 q21 _ q19 q22)
   have q185 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q183 _ q184) _ (@Tropic.Mag.plus q12 q38 q21 _ (@Tropic.Mag.weak q12 q38 q21 q42 q19 _ (Tropic.spot_intro q12 q38 7 q19 27 rfl rfl) _ _ q87 (Tropic.Step.cost_lb q12 q19)
     (Tropic.Step.cmp_z _ _ _ _ q86) (Tropic.Mag.twoMark q12 q21)) _ (@Tropic.Mag.strong q12 q38 q21 q19 q15 _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) q20 _ (Tropic.spot_intro q12 q38 8 q20 27 rfl rfl) q82 q17))
   have q186 := Tropic.Mag.ofUnit _ _ q21 _ (Tropic.Mag.negUnit _ _ _ q92)
   have q194 := Tropic.checked q12 q38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 26))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 27))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26))))))
     (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) 1))) 27 rfl rfl
   have q215 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q21 _ q46) _ (@Tropic.Mag.plus q12 q38 q21 _ (@Tropic.Mag.marked q12 q38 q21 q20 _ (@Tropic.spot_intro q12 q38 12 _ 27 rfl rfl) (@Tropic.Mag.rightMark q12 q21 _ q20
     (Tropic.Mag.rootMark q12 q21))) _ (@Tropic.Mag.weak q12 q38 q21 q42 q20 _ (Tropic.spot_intro q12 q38 8 q20 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 12 _ 27 rfl rfl) (@Tropic.Step.cost_lb q12 q20) (Tropic.Step.cmp_z _ _ _ _ q91)
     (Tropic.Mag.twoMark q12 q21)))
   have q216 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) _ _ (Tropic.spot_intro q12 q38 8 q20 27 rfl rfl) q82 q17 _ q215 (@Tropic.checked q12 q38 _ 27 rfl rfl)
   have q217 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 13 _ 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q17 _
     (@Tropic.Mag.weak q12 q38 q21 q18 _ _ (@Tropic.spot_intro q12 q38 13 _ 27 rfl rfl) q15 _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) (And.left q73) (@Tropic.Step.cmp_z q12 q4 _ q15 q72) (@Tropic.Mag.leftMark q12 q21 q18 q13 q23))
     (@Tropic.checked q12 q38 _ 27 rfl rfl)
   have q219 := fun (q1 : ¬AlmostEq q4 q7 q10) => have q64 := (fun (q63 : ¬Tropic.Cmp q12 q4 q15 q29) => q1 (@Iff.mpr _ _ (@Iff.refl _) q63) :); have q65 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q17 :);
     have q69 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) _ _ (Tropic.spot_intro q12 q38 15 q29 27 rfl rfl) (Classical.byContradiction q64) q17 q68 :); have q78 := (fun
     (q62 : Tropic.Promo q12 true q29 q31) => have q66 := (Tropic.Step.cmp_link _ q42 _ _ (Tropic.Step.promo_cmp _ _ _ _ q62) q65 :); have q70 := (Tropic.Mag.weak q12 q38 q67 q42 q29 (Tropic.Pack.spot (Nat.pow 27 15))
     (Tropic.spot_intro q12 q38 15 q29 27 rfl rfl) q31 (Tropic.Pack.spot (Nat.pow 27 25)) (Tropic.spot_intro q12 q38 25 q31 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q62) q65 (Tropic.Mag.twoMark q12 q67) :);
     have q71 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q38 25 q31 27 rfl rfl) _ _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) k) q66 _ (Tropic.Mag.plus _ _ _ _ q69 _ q70)
     (@Tropic.checked q12 q38 _ 27 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q71 q76) :) :); have q79 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q38 25 q31 27 rfl rfl) q78 :);
     have q80 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q61) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))) q79 :); have q83 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) _ _
     (Tropic.spot_intro q12 q38 15 q29 27 rfl rfl) (Classical.byContradiction q64) q17 (@Tropic.Mag.rightMark q12 _ q19 q4 (@Tropic.Mag.leftMark q12 _ _ q34 (@Tropic.Mag.rootMark q12 _))) :); have q84 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.times q12 q38 _ _ (@Tropic.Mag.ofUnit q12 q38 _ _ q46) 2) _ q83 :); have q90 := (Tropic.Mag.plus _ _ _ _ q84 _ (Tropic.Mag.plus _ _ _ _ q85 _ q89) :); have q136 := (fun (q81 : Tropic.Promo q12 true q29 q25) =>
     have q94 := (Tropic.Mag.ofUnit _ _ q88 _ (@Tropic.Mag.ofMul q12 q38 q24 _ (@Tropic.spot_intro q12 q38 10 q24 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 9 _ 27 rfl rfl) q25 _ (Tropic.spot_intro q12 q38 5 q25 27 rfl rfl)
     (@Tropic.Op.divRow q12 q24 q20) (@Tropic.Step.cmp_link q12 q42 q29 q25 (@Tropic.Step.promo_cmp q12 q29 q25 _ q81) q65)) :); have q95 := (Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q12 q38 15 q29 27 rfl rfl) _ _
     (Tropic.spot_intro q12 q38 5 q25 27 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q81) q65 (Tropic.Mag.twoMark q12 q88) :); have q102 := (fun (q100 : Tropic.Good q12 false false q24) => Tropic.Step.cmp_link _ q42 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q81) q65 (@Tropic.Step.prod_left q12 q24 _ q25 (@Tropic.Op.divRow q12 q24 q20) q100) :); have q104 := (fun (q96 : ¬Tropic.Cmp q12 q42 q24 q26) => have q98 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q12 q38 11 q26 27 rfl rfl) q96 :); have q99 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q24 _ q97) (Tropic.Pack.spot (Nat.pow 27 11)) q98 :); (Tropic.Lin.finish q12 q38 false q24 true (Tropic.Pack.spot
     (Nat.pow 27 10)) (Tropic.spot_intro q12 q38 10 q24 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 26)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 27))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 26)))))) (Tropic.Pack.spot (Nat.pow 27 11))) q99 0 (@Tropic.checked q12 q38 _ 27 rfl rfl) q102 :) :); have q105 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q38 10 q24 27 rfl rfl) _ _
     (Tropic.spot_intro q12 q38 11 q26 27 rfl rfl) (Classical.byContradiction q104) q102 (Tropic.Mag.twoMark q12 q88) :); have q119 := (fun (q116 : Tropic.Good q12 true false q26) => have q117 := (Tropic.Step.sign_zero _ _ q116 (@Iff.mp _ _
     (@Tropic.Op.leSub q12 q8 x) l) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) q102 q117 :) :); have q121 := (fun (q106 : ¬Tropic.Promo q12 true q26 q19) => have q110 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q12 q38 7 q19 27 rfl rfl) q106 :); have q111 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q110 3 :); have q114 := (Tropic.Lin.plus q12 q38 true q26 (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) 3) q111 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 30))) q113 :); have q115 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q109) _ q114 :);
     (Tropic.Lin.finish q12 q38 true q26 false (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.spot_intro q12 q38 11 q26 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 28)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 27)) (Tropic.Pack.spot (Nat.pow 27 28))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 30)) (Tropic.Pack.spot (Nat.pow 27 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26)))))) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 30))))) q115 0 (@Tropic.checked q12 q38 _ 27 rfl rfl) q119 :) :); have q122 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q121) :); have q123 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q104) q102 :); have q124 := (Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q12 q38 11 q26 27 rfl rfl) _ _
     (Tropic.spot_intro q12 q38 7 q19 27 rfl rfl) q122 q123 (Tropic.Mag.twoMark q12 q88) :); have q125 := (Tropic.Mag.plus _ _ _ _ q95 _ (Tropic.Mag.plus _ _ _ _ q105 _ q124) :); have q126 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q93 _ q94) _ q125 :); have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) _ _ (Tropic.spot_intro q12 q38 8 q20 27 rfl rfl) q82 q17 _ (Tropic.Mag.plus _ _ _ _ q90 _ q126)
     (@Tropic.checked q12 q38 _ 27 rfl rfl) :); have q135 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q127 q132) q134 :); (Tropic.Mag.finish _ _ q135 :) :); have q137 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q12 q38 5 q25 27 rfl rfl) q136 :); have q156 := (fun (q154 : Tropic.Cmp q12 q42 q29 q36) => have q155 := (Tropic.Mag.joinOut _ _ _ _ (@Tropic.Mag.forceOut q12 q38 q67 q18 q36 _
     (Tropic.spot_intro q12 q38 35 q36 27 rfl rfl) q15 _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@Ticket.rent_mono z s q8 x _ _ q9 q6 l)) (@Tropic.Step.cmp_link q12 q42 q29 q36 q154 q65) _
     (@Tropic.Mag.plus q12 q38 q67 _ q69 _ (@Tropic.Mag.weak q12 q38 q67 q42 q29 _ (Tropic.spot_intro q12 q38 15 q29 27 rfl rfl) q36 _ (Tropic.spot_intro q12 q38 35 q36 27 rfl rfl) q154 q65 (Tropic.Mag.twoMark q12 q67)))
     (@Tropic.checked q12 q38 _ 27 rfl rfl)) q76 :); (Tropic.Mag.finish _ _ q155 :) :); have q157 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q12 q38 35 q36 27 rfl rfl) q156 :); have q161 := (fun
     (q149 : ¬Tropic.Cmp q12 q42 q29 (Tropic.Op.sub q12 q36 q35)) => have q158 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (@Tropic.spot_intro q12 q38 34 _ 27 rfl rfl) q149 :); have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 35))) q157 (Tropic.Pack.spot (Nat.pow 27 34)) q158 :); (Tropic.Lin.finish q12 q38 false q29 false (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.spot_intro q12 q38 15 q29 27 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 33)) (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 34)) (Tropic.Pack.spot
     (Nat.pow 27 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 35))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 35))) (Tropic.Pack.spot (Nat.pow 27 34)))) (Tropic.Lin.plus _ _ _ _ _ q153 _ q159) 0
     (@Tropic.checked q12 q38 _ 27 rfl rfl) q65 :) :); have q162 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q161) q65 :); have q163 := (Tropic.Step.of_zero _ (Tropic.Op.sub q12 q36 q37) true
     (Tropic.Op.maxComp q12 q35 q37 q162) :); have q164 := (Tropic.Lin.ofGood _ _ _ q29 _ _ _ (@Tropic.spot_intro q12 q38 36 _ 27 rfl rfl) q163 :); have q166 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 34)) q165
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 36))) q164 :); have q168 := (fun (q143 : ¬Tropic.Good q12 true false q29) => Tropic.Lin.finish q12 q38 true q29 false (Tropic.Pack.spot (Nat.pow 27 15))
     (Tropic.spot_intro q12 q38 15 q29 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 16)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 33)) (Tropic.Pack.spot (Nat.pow 27 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 34)) (Tropic.Pack.spot (Nat.pow 27 33))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 35))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 27 36)) (Tropic.Pack.spot (Nat.pow 27 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 35)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 37)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 34)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 36))))) (Tropic.Lin.plus _ _ _ _ _ q148 _ q166) 0 (@Tropic.checked q12 q38 _ 27 rfl rfl) q143 :); have q171 := (fun (q142 : Tropic.Good q12 true true q29) => have q169 := (Tropic.Step.sign_zero _ _
     (Classical.byContradiction q168) q142 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q64) q17 q169 :) :); have q173 := (fun (q57 : ¬Tropic.Promo q12 false q29 q28) => have q138 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q12 q38 14 q28 27 rfl rfl) q57 :); have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q137 (Tropic.Pack.spot (Nat.pow 27 14)) q138 :); have q141 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 27 24)) q140 _ q139 :); (Tropic.Lin.finish q12 q38 true q29 true (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.spot_intro q12 q38 15 q29 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.Pack.spot (Nat.pow 27 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 21)) (Tropic.Pack.spot
     (Nat.pow 27 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 22)) (Tropic.Pack.spot (Nat.pow 27 18)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 23)) (Tropic.Pack.spot (Nat.pow 27 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 21)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 24)) (Tropic.Pack.spot (Nat.pow 27 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 25)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 27 24)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) (Tropic.Pack.spot (Nat.pow 27 14))))) (Tropic.Lin.plus _ _ _ _ _ q80 _ q141) 0 (@Tropic.checked q12 q38 _ 27 rfl rfl) q171 :) :);
     have q174 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q173) :); have q180 := (fun (q50 : ¬Tropic.Cmp q12 q14 q15 q28) => have q175 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q38 14 q28 27 rfl rfl) _ _
     (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) q50 (Tropic.Step.cmp_link _ q42 _ _ q174 q65) _ (@Tropic.Mag.plus q12 q38 _ _ (@Tropic.Mag.weak q12 q38 _ q4 q15 _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) q29 _
     (Tropic.spot_intro q12 q38 15 q29 27 rfl rfl) (Classical.byContradiction q64) q17 (@Tropic.Mag.rightMark q12 _ _ q4 (Tropic.Mag.leftMark _ _ _ _ q51))) _ (@Tropic.Mag.weak q12 q38 _ q42 q29 _
     (Tropic.spot_intro q12 q38 15 q29 27 rfl rfl) q28 _ (Tropic.spot_intro q12 q38 14 q28 27 rfl rfl) q174 q65 (@Tropic.Mag.twoMark q12 _))) (@Tropic.checked q12 q38 _ 27 rfl rfl) :); have q176 := (Tropic.Mag.joinOut _ _ _ _
     (Tropic.Mag.joinOut _ _ _ _ q56 q175) (@Tropic.Mag.forceOut q12 q38 _ q4 q15 _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 13 _ 27 rfl rfl) q72 q17 _ (@Tropic.Mag.weak q12 q38 _ q18 _ _
     (@Tropic.spot_intro q12 q38 13 _ 27 rfl rfl) q15 _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) (And.left q73) (@Tropic.Step.cmp_z q12 q4 _ q15 q72) (@Tropic.Mag.rightMark q12 _ _ q18 q51)) (@Tropic.checked q12 q38 _ 27 rfl rfl)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q176 q178) :) :); have q182 := (fun (q49 : Tropic.Cmp q12 q14 q25 q15) => @Iff.mp _ (¬Tropic.Cmp q12 q14 q15 q28) (@Iff.refl _) (@Tropic.Op.impApp _ _ (@Scale.res_approx q5 q25) q49)
     (Classical.byContradiction q180) :); have q187 := (Tropic.Mag.ofUnit _ _ q21 _ (@Tropic.Mag.ofMul q12 q38 q24 _ (Tropic.spot_intro q12 q38 10 q24 27 rfl rfl) _ _ (@Tropic.spot_intro q12 q38 9 _ 27 rfl rfl) q25 _
     (Tropic.spot_intro q12 q38 5 q25 27 rfl rfl) (@Tropic.Op.divRow q12 q24 q20) (@Tropic.Step.cmp_z q12 q14 q25 q15 q182)) :); have q191 := (fun (q189 : Tropic.Good q12 false false q24) => Tropic.Step.cmp_z _ _ _ _ q182
     (@Tropic.Step.prod_left q12 q24 _ q25 (@Tropic.Op.divRow q12 q24 q20) q189) :); have q196 := (fun (q188 : ¬Tropic.Cmp q12 q42 q24 q26) => have q192 := (Tropic.Lin.ofSmall _ _ false _ false _ _
     (Tropic.spot_intro q12 q38 11 q26 27 rfl rfl) q188 :); have q193 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q24 _ q97) (Tropic.Pack.spot (Nat.pow 27 11)) q192 :); (Tropic.Lin.finish q12 q38 false q24 true
     (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro q12 q38 10 q24 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot
     (Nat.pow 27 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 27))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 27))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 26)))))) (Tropic.Pack.spot (Nat.pow 27 11))) q193 0 q194 q191 :) :); have q197 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q38 10 q24 27 rfl rfl) _ _ (Tropic.spot_intro q12 q38 11 q26 27 rfl rfl)
     (Classical.byContradiction q196) q191 (Tropic.Mag.twoMark q12 q21) :); have q206 := (fun (q203 : Tropic.Good q12 true false q26) => have q204 := (Tropic.Step.sign_zero _ _ q203 (@Iff.mp _ _ (@Tropic.Op.leSub q12 q8 x) l) :);
     (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q196) q191 q204 :) :); have q208 := (fun (q198 : ¬Tropic.Promo q12 true q26 q19) => have q199 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q12 q38 7 q19 27 rfl rfl) q198 :); have q200 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q199 3 :); have q201 := (Tropic.Lin.plus _ _ _ _ _ q200 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 30))) q113 :); have q202 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q109) _ q201 :); (Tropic.Lin.finish q12 q38 true q26 false (Tropic.Pack.spot (Nat.pow 27 11))
     (Tropic.spot_intro q12 q38 11 q26 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 26))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 27 27)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 7)) 3))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 27)) (Tropic.Pack.spot (Nat.pow 27 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 30))
     (Tropic.Pack.spot (Nat.pow 27 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 26)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) 3) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 30))))) q202 0 (@Tropic.checked q12 q38 _ 27 rfl rfl) q206 :) :); have q209 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q208) :); have q210 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q196) q191 :); have q211 := (Tropic.Mag.weak _ _ _ q42 _ _ (Tropic.spot_intro q12 q38 11 q26 27 rfl rfl) _ _ (Tropic.spot_intro q12 q38 7 q19 27 rfl rfl) q209 q210 (Tropic.Mag.twoMark q12 q21) :);
     have q212 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q186 _ q187) _ (Tropic.Mag.plus _ _ _ _ q197 _ q211) :); have q213 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q38 0 q15 27 rfl rfl) _ _
     (Tropic.spot_intro q12 q38 5 q25 27 rfl rfl) q182 q17 _ (Tropic.Mag.plus _ _ _ _ q185 _ q212) (@Tropic.checked q12 q38 _ 27 rfl rfl) :); have q214 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q45 q48) q213 :);
     have q218 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q214 q216) q217 :); (Tropic.Mag.finish _ _ q218 :)
   exact Classical.byContradiction q219)

variable (z)

def offset (s : Slot) := z.step z.q (peak z s + z.floorWide)
def center (s : Slot) := z.fare z.q (offset z s)
def widen (s : Slot) (x : ℝˢ) := center z s + max (-z.floorWide) (min x z.floorWide)

theorem legal_offset : Legal (offset z) := by unfold offset; exact fun I => plot_fun fun J r x a => Transfer.Prog.plot_read ((_ : (_ : (_ : PUnit.{1}) × ℝ) × ℕ) × Nat.Primes) (fun ρ => ℕ) (fun ρ => ⌈ρ.1.1.2 * ↑ρ.1.2 / Real.log ↑↑ρ.2⌉₊)
                                                (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × ℝ) × ℕ) (fun ρ => Nat.Primes) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℕ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
  (legal_auto Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ)
  (legal_auto Transfer.Prog.empty J) (Plot.app (legal_peak z J) a)) (legal_auto (floorWide z.toParams) J)))) (legal_auto z.n J)) (legal_auto z.q J))
theorem legal_center : Legal (center z) := by unfold center; exact fun I => @plot_fun I (fun i => Slot) (fun i x => NSA.Obj.El (fixed ℝ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x =>
                                                instLawElInternalSpaceDyn (fixed ℝ)) (fun i s => fare z.toParams z.q ↑(offset z s)) fun J r x a => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 / ρ.2)
                                                (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (@legal_auto (NSA.Obj.El (fixed (Option Unit))) (internalSpace Dyn)
  (instLawElInternalSpaceDyn (fixed (Option Unit))) (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 * ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (@legal_auto (NSA.Obj.El (fixed (Option Unit))) (internalSpace Dyn) (instLawElInternalSpaceDyn (fixed (Option Unit))) (NSA.instAllLegalEl (fixed
  (Option Unit))) Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℝ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (@legal_auto (NSA.Obj.El (fixed (Option Unit))) (internalSpace Dyn)
  (instLawElInternalSpaceDyn (fixed (Option Unit))) (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty J) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ =>
  ℕ) (@legal_auto (NSA.Obj.El (fixed (Option Unit))) (internalSpace Dyn) (instLawElInternalSpaceDyn (fixed (Option Unit))) (NSA.instAllLegalEl (fixed (Option Unit))) Transfer.Prog.empty J) (@Plot.app J (fun i => Slot) (fun i x => NSA.Obj.El
  (fixed ℕ)) (internalSpace Dyn) (internalSpace Dyn) (fun i => instLawElInternalSpaceDyn (fixed Stamp)) (fun i x => instLawElInternalSpaceDyn (fixed ℕ)) (fun x => offset z) (legal_offset z J) (fun i => x i) a)))))) (@legal_auto (NSA.Obj.El
  (fixed ℝ)) (internalSpace Dyn) (instLawElInternalSpaceDyn (fixed ℝ)) (NSA.instAllLegalEl (fixed ℝ)) (HPrime.log z.q) J)))) (@legal_auto (NSA.Obj.El (fixed ℝ)) (internalSpace Dyn) (instLawElInternalSpaceDyn (fixed ℝ)) (NSA.instAllLegalEl
  (fixed ℝ)) (↑z.n) J))
theorem legal_widen : Legal (widen z) := by unfold widen; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a_1 => Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => ρ.1.2 + ρ.2)
                                              (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) (Plot.app (legal_center z J_1) (Plot.app
  (Plot.asLegal a J_1) (Plot.app (legal_ieval_const r J_1) (plot_id J_1))))) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => max ρ.1.2 ρ.2) (Transfer.Prog.plot_push ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ)
  (legal_auto (Transfer.Prog.push PUnit.{1} (fun ρ => ℝ) (fixed ℝ) Transfer.Prog.empty (-floorWide z.toParams)) J_1) (Transfer.Prog.plot_read ((_ : (_ : PUnit.{1}) × ℝ) × ℝ) (fun ρ => ℝ) (fun ρ => min ρ.1.2 ρ.2) (Transfer.Prog.plot_push
  ((_ : PUnit.{1}) × ℝ) (fun ρ => ℝ) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℝ) (legal_auto Transfer.Prog.empty J_1) a_1) (legal_auto (floorWide z.toParams) J_1))))))

set_option maxHeartbeats 4000000 in
theorem seat (s : Slot) : z.Seat (offset z s) := by unfold offset; (set_option backward.isDefEq.respectTransparency false in
                                                                    let q2 := z.toParams
                                                                    let q3 := q2.toSettings
                                                                    let q4 := q3.q
                                                                    let q5 := floorWide q2
                                                                    let q6 := peak z s + q5
                                                                    let q7 := step q2 q4 q6
                                                                    have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                    let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                                                                    let q10 := Tropic.Step.two q9
                                                                    let q11 := Tropic.Step.one q9
                                                                    have q12 := @Iff.mp _ (¬Tropic.Cmp q9 q10 (Scale.v q3.G) q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                                                    let q13 := Scale.v q3.sharp
                                                                    have q14 := Tropic.Step.cmp_link q9 q13 (Scale.v q3.G) q11 (@And.right _ _ (@And.right _ _ (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q12)
                                                                    let q16 : (Hy ℤ) := hnatCast q7
                                                                    let q17 : (Hy ℝ) := hintCast q16
                                                                    let q18 := Scale.v (Params.d q2)
                                                                    let q19 : (Hy ℝ) := hnatCast q3.n
                                                                    have q23 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                    let q24 := Tropic.Op.inv q9 2
                                                                    let q25 := HPrime.log q4
                                                                    have q26 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q9 q11 2) (Tropic.Op.oneRow q9)
                                                                    let q27 := Tropic.Op.inv q9 q19
                                                                    let q28 := q17 * q25
                                                                    let q29 := q28 / q19
                                                                    let q30 := Tropic.Op.sub q9 q5 (peak z s)
                                                                    let q31 := max q6 0
                                                                    let q32 := Tropic.Op.sub q9 q31 q6
                                                                    let q33 := q25 / q19
                                                                    let q34 := q31 + q33
                                                                    let q35 := Tropic.Op.sub q9 q5 q11
                                                                    let q36 : (Tropic.Basis q9) := { base := 39, env := Tropic.fork q9 14 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q11) (Tropic.fork q9 1 (fun h =>
                                                                                                       q17 / q19) fun h => q17)) (Tropic.fork q9 4 (Tropic.fork q9 3 (fun h => q27) fun h => q25) (Tropic.fork q9 5 (fun h => q28) fun h =>
                                                                                                       q29))) (Tropic.fork q9 10 (Tropic.fork q9 8 (Tropic.fork q9 7 (fun h => q24) fun h => 1 / 2) (Tropic.fork q9 9 (fun h => Tropic.Op.sub q9
                                                                                                       (1 / 2) q25) fun h => q30)) (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => peak z s) fun h => q5) (Tropic.fork q9 13 (fun h => q6)
                                                                                                       fun h => q32)))) (Tropic.fork q9 21 (Tropic.fork q9 17 (Tropic.fork q9 15 (fun h => q31) (Tropic.fork q9 16 (fun h => q33) fun h => q34))
                                                                      (Tropic.fork q9 19 (Tropic.fork q9 18 (fun h => Tropic.Op.sub q9 q29 q34) fun h => q35) (Tropic.fork q9 20 (fun h => Tropic.Op.sub q9 (peak z s) (q18 ^ 2)) fun h =>
                                                                      q18 ^ 2))) (Tropic.fork q9 25 (Tropic.fork q9 23 (Tropic.fork q9 22 (fun h => Tropic.Step.cost q9 q18) fun h => q18) (Tropic.fork q9 24 (fun h => Tropic.Op.sub q9 q31
                                                                      (Tropic.Step.zero q9)) fun h => Tropic.Step.zero q9)) (Tropic.fork q9 27 (Tropic.fork q9 26 (fun h => hnatCast q3.T ^ 4) fun h => q19) (Tropic.fork q9 28 (fun h =>
                                                                      hnatCast q3.T) fun h => Tropic.Step.cost q9 q5)))) }
                                                                    have q37 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q9 q36 8 (1 / 2) 39 rfl rfl) _ _ (Tropic.spot_intro q9 q36 7 q24 39 rfl rfl) _ _ q26
                                                                    have q38 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q9 q36 9 _ 39 rfl rfl) _ _ (Tropic.spot_intro q9 q36 4 q25 39 rfl rfl) _ _ (Tropic.spot_intro q9 q36 8
                                                                      (1 / 2) 39 rfl rfl) (Tropic.Op.subRow q9 (1 / 2) q25)
                                                                    have q39 := Tropic.Lin.ofZero _ _ true q24 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q38)
                                                                    have q41 := Tropic.spot_intro q9 q36 9 (Tropic.Op.sub q9 (1 / 2) q25) 39 rfl rfl
                                                                    have q42 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (1 / 2) q25)) (Tropic.Op.leSub q9 (1 / 2) q25) (@And.left _ _ (@HPrime.log_bounds q4))
                                                                    have q44 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q9 2)
                                                                    have q46 := fun (q22 : ¬Tropic.Promo q9 true q24 q25) => have q40 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q36 4 q25 39 rfl rfl) q22 :);
                                                                      have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9)))
                                                                      (Tropic.Lin.ofGood _ _ _ q24 _ _ _ q41 q42) :); (Tropic.Lin.finish q9 q36 true q24 true (Tropic.Pack.spot (Nat.pow 39 7)) (@Tropic.spot_intro q9 _ 7 q24 39 rfl rfl)
                                                                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 8)) 1)
                                                                                                                         (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 7)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                         (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                         (Nat.pow 39 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap
                                                                                                                         (Tropic.Pack.spot (Nat.pow 39 9))))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q43) 0 (@Tropic.checked q9 q36 _ 39 rfl rfl)
                                                                                                                         (Tropic.Op.scalePos _ _ _ _ q44) :)
                                                                    have q47 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q46)
                                                                    have q50 := fun (q48 : Tropic.Good q9 false false q24) => Tropic.Op.scalePos _ _ _ _ q44 (Tropic.Step.of_zero _ _ true q48)
                                                                    have q57 := @Iff.mp _ (¬Tropic.Cmp q9 q13 q19 (hnatCast q3.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q3))
                                                                    have q59 := fun (q56 : Tropic.Good q9 false false q27) => have q58 := (Iff.mp (Tropic.Step.inv_good q9 q19 q27 rfl false false) q56 :);
                                                                      (Tropic.Step.cmp_z _ _ _ _ q57 q58 :)
                                                                    have q63 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q36 7 q24 39 rfl rfl) _ _ (Tropic.spot_intro q9 q36 4 q25 39 rfl rfl) q47 q50 (Tropic.Mag.twoMark q9 q18)
                                                                    have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q36 _ (@Tropic.Lin.radd q9 q36 q30 _ (@Tropic.spot_intro q9 q36 10 q30 39 rfl rfl) _ _
                                                                      (@Tropic.spot_intro q9 q36 11 _ 39 rfl rfl) q5 _ (@Tropic.spot_intro q9 q36 12 q5 39 rfl rfl) (@Tropic.Op.subRow q9 q5 _))) _ (@Tropic.Lin.rzPlus q9 q36 _
                                                                      (@Tropic.Lin.radd q9 q36 _ _ (@Tropic.spot_intro q9 q36 11 _ 39 rfl rfl) q5 _ (@Tropic.spot_intro q9 q36 12 q5 39 rfl rfl) q6 _
                                                                      (@Tropic.spot_intro q9 q36 13 q6 39 rfl rfl) rfl) _ (@Tropic.Lin.radd q9 q36 q32 _ (@Tropic.spot_intro q9 q36 14 q32 39 rfl rfl) q6 _
                                                                      (@Tropic.spot_intro q9 q36 13 q6 39 rfl rfl) q31 _ (@Tropic.spot_intro q9 q36 15 q31 39 rfl rfl) (@Tropic.Op.subRow q9 q31 q6)))
                                                                    have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes q9 q36 _ (@Tropic.Lin.radd q9 q36 q35 _ (@Tropic.spot_intro q9 q36 19 q35 39 rfl rfl) q11 _
                                                                      (@Tropic.spot_intro q9 q36 0 q11 39 rfl rfl) q5 _ (@Tropic.spot_intro q9 q36 12 q5 39 rfl rfl) (@Tropic.Op.subRow q9 q5 q11)) 2) _ (@Tropic.Lin.rzTimes q9 q36 _
                                                                      (@Tropic.Lin.rscale q9 q36 q24 _ (Tropic.spot_intro q9 q36 7 q24 39 rfl rfl) q11 _ (@Tropic.spot_intro q9 q36 0 q11 39 rfl rfl) 2 1 q44) 2)
                                                                    have q67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q36 _ (@Tropic.Lin.radd q9 q36 q31 _ (@Tropic.spot_intro q9 q36 15 q31 39 rfl rfl) q33 _
                                                                      (@Tropic.spot_intro q9 q36 16 q33 39 rfl rfl) q34 _ (@Tropic.spot_intro q9 q36 17 q34 39 rfl rfl) rfl) _ (@Tropic.Lin.radd q9 q36 _ _
                                                                      (@Tropic.spot_intro q9 q36 18 _ 39 rfl rfl) q34 _ (@Tropic.spot_intro q9 q36 17 q34 39 rfl rfl) q29 _ (Tropic.spot_intro q9 q36 6 q29 39 rfl rfl)
                                                                      (@Tropic.Op.subRow q9 q29 q34))) _ q66
                                                                    have q68 := Tropic.Lin.ofZero _ _ true q29 _ (Tropic.Lin.rzPlus _ _ _ q65 _ q67)
                                                                    have q70 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q36 0 q11 39 rfl rfl)
                                                                    have q71 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q18 _ q70) 2
                                                                    have q72 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q36 22 _ 39 rfl rfl) (Tropic.Mag.rootMark q9 q18)
                                                                    have q73 := Tropic.Mag.plus _ _ _ _ q71 _ (Tropic.Mag.times _ _ _ _ q72 2)
                                                                    have q74 := @Iff.mp _ (¬Tropic.Cmp q9 q5 q18 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                                    have q75 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q36 23 q18 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 22 _ 39 rfl rfl) (Tropic.Step.cost_lb q9 q18)
                                                                      (Tropic.Step.cmp_z _ _ _ _ q74) (Tropic.Mag.twoMark q9 q18)
                                                                    have q80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q36 _ (@Tropic.Lin.radd q9 q36 q35 _ (@Tropic.spot_intro q9 q36 19 q35 39 rfl rfl) q11 _
                                                                      (Tropic.spot_intro q9 q36 0 q11 39 rfl rfl) q5 _ (@Tropic.spot_intro q9 q36 12 q5 39 rfl rfl) (@Tropic.Op.subRow q9 q5 q11))) _ (@Tropic.Lin.rzNeg q9 q36 _
                                                                      (@Tropic.Lin.rscale q9 q36 q24 _ (Tropic.spot_intro q9 q36 7 q24 39 rfl rfl) q11 _ (Tropic.spot_intro q9 q36 0 q11 39 rfl rfl) 2 1 q44))
                                                                    have q81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q36 _ (@Tropic.Lin.radd q9 q36 q30 _ (Tropic.spot_intro q9 q36 10 q30 39 rfl rfl) _ _
                                                                      (@Tropic.spot_intro q9 q36 11 _ 39 rfl rfl) q5 _ (@Tropic.spot_intro q9 q36 12 q5 39 rfl rfl) (@Tropic.Op.subRow q9 q5 _)) _ (@Tropic.Lin.radd q9 q36 _ _
                                                                      (@Tropic.spot_intro q9 q36 20 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 21 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 11 _ 39 rfl rfl)
                                                                      (@Tropic.Op.subRow q9 _ _))) _ q80
                                                                    have q84 := Tropic.spot_intro q9 q36 20 (Tropic.Op.sub q9 (peak z s) (q18 ^ 2)) 39 rfl rfl
                                                                    have q85 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (peak z s) (q18 ^ 2))) (@Tropic.Op.leSub q9 _ _) (@And.right _ _ (@here_peak z s))
                                                                    have q88 := fun (q86 : ¬Tropic.Good q9 true false q35) => @Iff.mp (1 < q5) _ (Tropic.Op.ltNot q9 q11 q5) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _
                                                                      (@Tropic.Op.leSub q9 q5 q11) (@Tropic.Step.sign_cover q9 q35 q86))
                                                                    have q89 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q9 q36 19 q35 39 rfl rfl) (Classical.byContradiction q88)
                                                                    have q92 := fun (q90 : ¬Tropic.Good q9 true false q24) => Tropic.Op.scalePos _ _ _ _ q44 (Tropic.Step.sign_cover _ _ q90)
                                                                    have q93 := Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro q9 q36 7 q24 39 rfl rfl) (Classical.byContradiction q92)
                                                                    have q94 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 7)) q93 2
                                                                    have q95 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 19)) q89 _ q94
                                                                    have q96 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 20))) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q84 q85) _ q95
                                                                    have q104 := Tropic.Lin.ofZero _ _ true q11 _ (@Tropic.Lin.rzPlus q9 q36 _ (@Tropic.Lin.rscale q9 q36 q24 _ (Tropic.spot_intro q9 q36 7 q24 39 rfl rfl) q11 _
                                                                      (Tropic.spot_intro q9 q36 0 q11 39 rfl rfl) 2 1 q44) _ (@Tropic.Lin.rzPlus q9 q36 _ (@Tropic.Lin.rzTimes q9 q36 _ q37 2) _ (@Tropic.Lin.rzTimes q9 q36 _ q38 2)))
                                                                    have q107 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) (@Tropic.Lin.ofGood q9 q36 _ q11 _ _ _ q41 q42) 2
                                                                    have q110 := fun (q103 : ¬Tropic.Cmp q9 q10 q11 q25) => have q105 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q36 4 q25 39 rfl rfl) q103 :);
                                                                      have q106 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))) q105 2 :); have q108 := (Tropic.Lin.plus _ _ _ _ _ q104 _
                                                                      (Tropic.Lin.plus _ _ _ _ _ q106 _ q107) :); (Tropic.Lin.finish q9 q36 true q11 true (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.spot_intro q9 q36 0 q11 39 rfl rfl)
                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 7)) 2)
                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 1))) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                                     (Tropic.Pack.spot (Nat.pow 39 7)) 1))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                     (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) 2)))
                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))) 2) (Tropic.Pack.times
                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) 2))) q108 0 (@Tropic.checked q9 q36 _ 39 rfl rfl)
                                                                                                                     (Tropic.Step.pos_one q9) :)
                                                                    have q111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q36 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q9 q36 4 q25 39 rfl rfl) (Classical.byContradiction q110) q14
                                                                      (Tropic.Mag.twoMark q9 q18)
                                                                    have q120 := Tropic.spot_intro q9 q36 11 (peak z s) 39 rfl rfl
                                                                    have q121 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q36 10 q30 39 rfl rfl) _ _ q120 _ _ (Tropic.spot_intro q9 q36 12 q5 39 rfl rfl) (Tropic.Op.subRow q9 q5
                                                                      (peak z s))
                                                                    have q122 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q36 _ (@Tropic.Lin.radd q9 q36 _ _ q120 q5 _ (Tropic.spot_intro q9 q36 12 q5 39 rfl rfl) q6 _
                                                                      (@Tropic.spot_intro q9 q36 13 q6 39 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q9 q36 _ (@Tropic.Lin.radd q9 q36 q32 _ (Tropic.spot_intro q9 q36 14 q32 39 rfl rfl) q6 _
                                                                      (@Tropic.spot_intro q9 q36 13 q6 39 rfl rfl) q31 _ (@Tropic.spot_intro q9 q36 15 q31 39 rfl rfl) (@Tropic.Op.subRow q9 q31 q6)))
                                                                    have q123 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q36 _ (@Tropic.Lin.radd q9 q36 q35 _ (Tropic.spot_intro q9 q36 19 q35 39 rfl rfl) q11 _
                                                                      (Tropic.spot_intro q9 q36 0 q11 39 rfl rfl) q5 _ (Tropic.spot_intro q9 q36 12 q5 39 rfl rfl) (@Tropic.Op.subRow q9 q5 q11))) 2
                                                                    have q124 := Tropic.Lin.rzPlus _ _ _ q123 _ (@Tropic.Lin.rzTimes q9 q36 _ (@Tropic.Lin.rzNeg q9 q36 _ (@Tropic.Lin.rscale q9 q36 q24 _
                                                                      (Tropic.spot_intro q9 q36 7 q24 39 rfl rfl) q11 _ (Tropic.spot_intro q9 q36 0 q11 39 rfl rfl) 2 1 q44)) 2)
                                                                    have q125 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q36 _ _ (@Tropic.spot_intro q9 q36 24 _ 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 25 _ 39 rfl rfl) q31 _
                                                                      (@Tropic.spot_intro q9 q36 15 q31 39 rfl rfl) (@Tropic.Op.subRow q9 q31 _)) _ q124
                                                                    have q126 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q121 _ q122) _ q125
                                                                    have q127 := Tropic.spot_intro q9 q36 25 (Tropic.Step.zero q9) 39 rfl rfl
                                                                    have q128 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q9)
                                                                    have q129 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ q127 (Tropic.Step.of_zero _ _ true q128)
                                                                    have q130 := @Iff.mp _ (Tropic.Good q9 true true q30) (Tropic.Op.leSub q9 q5 (peak z s)) (@And.left _ _ (@here_peak z s))
                                                                    have q131 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro q9 q36 10 q30 39 rfl rfl) q130
                                                                    have q132 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))) q129 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10))) q131
                                                                    have q133 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q32 _ q126) _ q132
                                                                    have q134 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro q9 q36 19 q35 39 rfl rfl) (Classical.byContradiction q88)
                                                                    have q135 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 19)) q134 2
                                                                    have q136 := Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro q9 q36 7 q24 39 rfl rfl) (Classical.byContradiction q92)
                                                                    have q137 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 7)) q136 4
                                                                    have q138 := Tropic.spot_intro q9 q36 24 (Tropic.Op.sub q9 q31 (Tropic.Step.zero q9)) 39 rfl rfl
                                                                    have q146 := fun (q119 : ¬Tropic.Good q9 false false q32) => have q139 := (Tropic.Op.maxComp q9 q6 (Tropic.Step.zero q9) q119 :); have q140 := (Tropic.Step.of_zero _
                                                                      (Tropic.Op.sub q9 q31 (Tropic.Step.zero q9)) true q139 :); have q141 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 24)))
                                                                      (Tropic.Lin.ofGood _ _ _ q32 _ _ _ q138 q140) _ (Tropic.Lin.plus _ _ _ _ _ q135 _ q137) :); have q144 := (fun (q142 : Tropic.Good q9 true true q32) =>
                                                                      have q143 := (Tropic.Step.sign_zero _ q32 (Tropic.Op.maxX q9 q6 (Tropic.Step.zero q9)) q142 :); (q119 q143 :) :);
                                                                      (Tropic.Lin.finish q9 q36 true q32 true (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.spot_intro q9 q36 14 q32 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap
                                                                         (Tropic.Pack.spot (Nat.pow 39 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot
                                                                         (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14))
                                                                         (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                         (Nat.pow 39 24)) (Tropic.Pack.spot (Nat.pow 39 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 19)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))))) 2)
                                                                         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                         (Nat.pow 39 0)) 1)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 10)))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 24))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 19)) 2) (Tropic.Pack.times
                                                                         (Tropic.Pack.spot (Nat.pow 39 7)) 4)))) (Tropic.Lin.plus _ _ _ _ _ q133 _ q141) 0 (@Tropic.checked q9 q36 _ 39 rfl rfl) q144 :)
                                                                    have q153 := @Iff.mp _ (¬Tropic.Cmp q9 q13 (hnatCast q3.T) q11) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q3))
                                                                    have q155 := fun (q152 : Tropic.Good q9 false false (hnatCast q3.T ^ 4)) => have q154 := (@Iff.mp (Tropic.Good q9 false false (hnatCast q3.T ^ 4))
                                                                      (Tropic.Good q9 false false (hnatCast q3.T)) (@Tropic.Step.pow_zero_link q9 _ _ 3 rfl) q152 :); (Tropic.Step.cmp_z _ _ _ _ q153 q154 :)
                                                                    have q156 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q70) 5
                                                                    have q157 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q9 q36 27 q19 39 rfl rfl) _ _ (Tropic.spot_intro q9 q36 3 q27 39 rfl rfl) rfl (@Tropic.Step.cmp_z q9 q13 q19 _ q57)
                                                                    have q158 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q157)
                                                                    have q161 := Tropic.Step.prod_nz q9 q25 q27 q33 (Tropic.Op.divRow q9 q25 q19) (Tropic.Step.cmp_link _ q10 _ _ q47 q50) q59
                                                                    have q162 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q36 4 q25 39 rfl rfl) _ _ (Tropic.spot_intro q9 q36 3 q27 39 rfl rfl) _ _
                                                                      (Tropic.spot_intro q9 q36 16 q33 39 rfl rfl) (Tropic.Op.divRow q9 q25 q19) q161
                                                                    have q164 := Tropic.Mag.ofUnit _ _ q13 _ q162
                                                                    have q165 := Tropic.Mag.ofUnit _ _ q13 _ (@Tropic.Mag.negUnit q9 q36 _ (@Tropic.Mag.ofPow q9 q36 _ _ (@Tropic.spot_intro q9 q36 28 _ 39 rfl rfl) _ _
                                                                      (@Tropic.spot_intro q9 q36 26 _ 39 rfl rfl) 4 rfl (@Tropic.Step.cmp_z q9 q13 _ q11 q153)))
                                                                    have q172 := @Iff.mp (fare q2 q4 q16 ≤ q34) (Tropic.Good q9 true true (Tropic.Op.sub q9 q29 q34)) (Tropic.Op.leSub q9 q29 q34) (@And.right _ _ (@And.right _ _
                                                                      (@fare_step_trigger q2 q4 q6)))
                                                                    have q173 := Tropic.Lin.ofGood _ _ _ q29 _ _ _ (@Tropic.spot_intro q9 q36 18 _ 39 rfl rfl) q172
                                                                    have q176 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q9 q18 q5) _ q70
                                                                    have q180 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v q3.u) q5 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                                    have q181 := Tropic.spot_intro q9 q36 29 (Tropic.Step.cost q9 q5) 39 rfl rfl
                                                                    have q182 := Tropic.Mag.twoMark q9 (Tropic.Mag.join q9 q18 q5)
                                                                    have q183 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q36 12 q5 39 rfl rfl) _ _ q181 (Tropic.Step.cost_lb q9 q5) (Tropic.Step.cmp_z _ _ _ _ q180) q182
                                                                    have q184 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q36 _ q5 _ (@Tropic.spot_intro q9 q36 29 _ 39 rfl rfl) (@Tropic.Mag.rightMark q9 _ q18 q5
                                                                      (@Tropic.Mag.rootMark q9 _))) _ q183
                                                                    have q186 := Tropic.Lin.ofZero _ _ true q35 _ (@Tropic.Lin.rzNeg q9 q36 _ (@Tropic.Lin.radd q9 q36 q35 _ (Tropic.spot_intro q9 q36 19 q35 39 rfl rfl) q11 _
                                                                      (Tropic.spot_intro q9 q36 0 q11 39 rfl rfl) q5 _ (Tropic.spot_intro q9 q36 12 q5 39 rfl rfl) (@Tropic.Op.subRow q9 q5 q11)))
                                                                    have q189 := fun (q187 : ¬Tropic.Good q9 true false q11) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q187)
                                                                    have q190 := Tropic.Lin.ofGood _ _ _ q35 _ _ _ (Tropic.spot_intro q9 q36 0 q11 39 rfl rfl) (Classical.byContradiction q189)
                                                                    have q195 := fun (q193 : Tropic.Good q9 true true q35) => @Iff.mp (1 < q5) _ (Tropic.Op.ltNot q9 q11 q5) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _
                                                                      (@Tropic.Op.leSub q9 q5 q11) q193)
                                                                    have q197 := fun (q185 : ¬Tropic.Promo q9 true q35 q5) => have q191 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q36 12 q5 39 rfl rfl) q185 :);
                                                                      have q192 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 0)) q190 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))) q191 :);
                                                                      (Tropic.Lin.finish q9 q36 true q35 true (Tropic.Pack.spot (Nat.pow 39 19)) (Tropic.spot_intro q9 q36 19 q35 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 19)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))))
                                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))))) (Tropic.Lin.plus _ _ _ _ _ q186 _ q192) 0
                                                                         (@Tropic.checked q9 q36 _ 39 rfl rfl) q195 :)
                                                                    have q198 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q197)
                                                                    have q202 := fun (q199 : Tropic.Good q9 false false q35) => have q200 := (@Iff.mpr _ (Tropic.Good q9 true true q35) (Tropic.Op.leSub q9 q5 q11)
                                                                      (Tropic.Step.of_zero _ _ true q199) :); (@Iff.mp (1 < q5) _ (Tropic.Op.ltNot q9 q11 q5) (And.left (gaps_floorWide q2)) q200 :)
                                                                    have q203 := Tropic.Mag.weak _ _ _ q10 _ _ (Tropic.spot_intro q9 q36 19 q35 39 rfl rfl) _ _ (Tropic.spot_intro q9 q36 12 q5 39 rfl rfl) q198 q202 q182
                                                                    have q204 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q36 _ q10 q11 _ (Tropic.spot_intro q9 q36 0 q11 39 rfl rfl) q25 _ (Tropic.spot_intro q9 q36 4 q25 39 rfl rfl)
                                                                      (Classical.byContradiction q110) q14 q182) _ q203
                                                                    have q208 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q9 q36 _ q18 _ (@Tropic.spot_intro q9 q36 22 _ 39 rfl rfl) (@Tropic.Mag.leftMark q9 _ q18 q5
                                                                      (@Tropic.Mag.rootMark q9 _))) _ (@Tropic.Mag.weak q9 q36 _ q10 q18 _ (Tropic.spot_intro q9 q36 23 q18 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 22 _ 39 rfl rfl)
                                                                      (Tropic.Step.cost_lb q9 q18) (Tropic.Step.cmp_z _ _ _ _ q74) q182)
                                                                    have q209 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q36 0 q11 39 rfl rfl) _ _ (Tropic.spot_intro q9 q36 23 q18 39 rfl rfl) q74 q14 _
                                                                      (Tropic.Mag.plus _ _ _ _ q176 _ q208) (@Tropic.checked q9 q36 _ 39 rfl rfl)
                                                                    have q221 := fun (q219 : ¬Tropic.Good q9 true false q25) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q46) (Tropic.Step.sign_cover _ _ q219)
                                                                    have q222 := Tropic.Step.prod_sign q9 q17 q25 q28 rfl false false (@And.left _ _ (@fare_step_trigger q2 q4 q6)) (Classical.byContradiction q221)
                                                                    have q225 := fun (q223 : ¬Tropic.Good q9 true false q27) => @Iff.mp (q19 > 0) (¬Tropic.Good q9 true true q19) (Tropic.Op.ltNot q9 (Tropic.Step.zero q9) q19) (@And.left _ _
                                                                      (@Settings.on_n q3)) (@Iff.mp _ _ (@Tropic.Step.inv_good q9 q19 q27 rfl _ _) (@Tropic.Step.sign_cover q9 q27 q223))
                                                                    have q226 := Tropic.Step.prod_sign q9 q28 q27 q29 (Tropic.Op.divRow q9 q28 q19) false false q222 (Classical.byContradiction q225)
                                                                    have q233 := Tropic.spot_intro q9 q36 1 (q17 / q19) 39 rfl rfl
                                                                    have q234 := Tropic.checked q9 q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 0))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2))
                                                                      (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 39 2)) (Tropic.Pack.spot (Nat.pow 39 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6))))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 7)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 6)))))))) 39 rfl rfl
                                                                    have q236 := fun (q1 : ¬Seat q2 q7) => have q21 := (fun (q15 : Tropic.Good q9 false false q17) => Tropic.Step.cmp_z q9 q18 (q17 / q19) q11 q1
                                                                      (@Tropic.Step.prod_left q9 q17 _ _ (@Tropic.Op.divRow q9 q17 _) q15) :); have q51 := (Tropic.Step.prod_nz q9 q17 q25 q28 rfl q21
                                                                      (Tropic.Step.cmp_link _ q10 _ _ q47 q50) :); have q52 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q36 2 q17 39 rfl rfl) _ _
                                                                      (Tropic.spot_intro q9 q36 4 q25 39 rfl rfl) _ _ (Tropic.spot_intro q9 q36 5 q28 39 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q28) q51 :);
                                                                      have q53 := (Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q52) :); have q54 := (Tropic.Mag.ofUnit _ _ q18 _ (@Tropic.Mag.ofMul q9 q36 q17 _
                                                                      (Tropic.spot_intro q9 q36 2 q17 39 rfl rfl) q27 _ (@Tropic.spot_intro q9 q36 3 q27 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 1 _ 39 rfl rfl)
                                                                      (@Tropic.Op.divRow q9 q17 q19) (@Tropic.Step.cmp_z q9 q18 _ q11 q1)) :); have q55 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 _ _ _ (@Tropic.Mag.ofOne q9 _ _
                                                                      (@Tropic.spot_intro q9 _ 0 q11 39 rfl rfl))) _ (Tropic.Mag.plus _ _ _ _ q54 _ q53) :); have q60 := (Tropic.Step.prod_nz _ q28 _ q29
                                                                      (Tropic.Op.divRow q9 q28 q19) q51 q59 :); have q61 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q36 5 q28 39 rfl rfl) _ _
                                                                      (Tropic.spot_intro q9 q36 3 q27 39 rfl rfl) _ _ (Tropic.spot_intro q9 q36 6 q29 39 rfl rfl) (Tropic.Op.divRow q9 q28 q19) q60 :); have q62 := (Tropic.Mag.ofUnit _ _ q18 _
                                                                      (Tropic.Mag.negUnit _ _ _ q61) :); have q76 := (Tropic.Mag.plus _ _ _ _ q54 _ (@Tropic.Mag.ofUnit q9 q36 q18 _ (@Tropic.Mag.ofPow q9 q36 q18 _
                                                                      (Tropic.spot_intro q9 q36 23 q18 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 21 _ 39 rfl rfl) 2 rfl (Tropic.Step.cmp_z _ _ _ _ q74))) :);
                                                                      have q77 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q75 2) _ q76 :); have q116 := (fun (q69 : Tropic.Cmp q9 q10 q29 q30) =>
                                                                      have q78 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q36 6 q29 39 rfl rfl) _ _ (Tropic.spot_intro q9 q36 10 q30 39 rfl rfl) q69 q60
                                                                      (Tropic.Mag.twoMark q9 q18) :); have q99 := (fun (q97 : Tropic.Good q9 true false q30) => have q98 := (Tropic.Step.sign_zero _ _ q97 (@Iff.mp _ _
                                                                      (@Tropic.Op.leSub q9 q5 _) (@And.left _ _ (@here_peak z s))) :); (Tropic.Step.cmp_link _ _ _ _ q69 q60 q98 :) :); have q101 := (fun (q79 : ¬Tropic.Cmp q9 q10 q30
                                                                      (q18 ^ 2)) => have q82 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q9 q36 21 _ 39 rfl rfl) q79 :); have q83 := (Tropic.Lin.plus _ _ _ _ _
                                                                      (Tropic.Lin.ofZero _ _ true q30 _ q81) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 21))) q82 :); (Tropic.Lin.finish q9 q36 true q30 false (Tropic.Pack.spot
                                                                      (Nat.pow 39 10)) (Tropic.spot_intro q9 q36 10 q30 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 39 20)) (Tropic.Pack.spot (Nat.pow 39 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 19)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))))
                                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 7)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 1))))))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 21)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 20))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                      (Nat.pow 39 19)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 7)) 2)))) (Tropic.Lin.plus _ _ _ _ _ q83 _ q96) 0 (@Tropic.checked q9 q36 _ 39 rfl rfl) q99 :) :);
                                                                      have q102 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q36 10 q30 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 21 _ 39 rfl rfl) (Classical.byContradiction q101)
                                                                      (Tropic.Step.cmp_link _ _ _ _ q69 q60) (Tropic.Mag.twoMark q9 q18) :); have q112 := (Tropic.Mag.plus _ _ _ _ q78 _ (Tropic.Mag.plus _ _ _ _ q102 _ q111) :);
                                                                      have q113 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q9 q36 q18 _ q53 _ q62) _ q112 :); have q114 := (Tropic.Mag.plus _ _ _ _
                                                                      (Tropic.Mag.plus _ _ _ _ q73 _ q77) _ q113 :); have q115 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q36 0 q11 39 rfl rfl) _ _
                                                                      (@Tropic.spot_intro q9 q36 1 _ 39 rfl rfl) q1 q14 _ q114 (@Tropic.checked q9 q36 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q115 :) :);
                                                                      have q117 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q9 q36 10 q30 39 rfl rfl) q116 :); have q148 := (fun (q118 : Tropic.Cmp q9 q10 q29 q32) =>
                                                                      Tropic.Step.cmp_link _ _ _ _ q118 q60 (Classical.byContradiction q146) :); have q149 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                      (Tropic.spot_intro q9 q36 14 q32 39 rfl rfl) q148 :); have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 10)) q117 (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 39 14))) q149 :); have q159 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q9 q36 q13 _ (@Tropic.Mag.ofMul q9 q36 q17 _
                                                                      (Tropic.spot_intro q9 q36 2 q17 39 rfl rfl) q27 _ (Tropic.spot_intro q9 q36 3 q27 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 1 _ 39 rfl rfl)
                                                                      (@Tropic.Op.divRow q9 q17 q19) (@Tropic.Step.cmp_z q9 q18 _ q11 q1))) _ (@Tropic.Mag.plus q9 q36 q13 _ (@Tropic.Mag.strong q9 q36 q13 q18 q11 _
                                                                      (Tropic.spot_intro q9 q36 0 q11 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 1 _ 39 rfl rfl) q1 q14) _ (@Tropic.Mag.ofUnit q9 q36 q13 _ (Tropic.Mag.negUnit _ _ _ q52))) :);
                                                                      have q160 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q156 _ q158) _ q159 :); have q163 := (Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q61) :);
                                                                      have q170 := (fun (q151 : Tropic.Cmp q9 q10 q29 q33) => have q166 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q36 6 q29 39 rfl rfl) _ _
                                                                      (Tropic.spot_intro q9 q36 16 q33 39 rfl rfl) q151 q60 (Tropic.Mag.twoMark q9 q13) :); have q167 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q36 q13 _
                                                                      (@Tropic.Mag.strong q9 q36 q13 q13 q11 _ (Tropic.spot_intro q9 q36 0 q11 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 28 _ 39 rfl rfl) q153 q14) 4) _ q166 :);
                                                                      have q168 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q163 _ q164) _ (Tropic.Mag.plus _ _ _ _ q165 _ q167) :); have q169 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                      (@Tropic.spot_intro q9 q36 26 _ 39 rfl rfl) _ _ (Tropic.spot_intro q9 q36 27 q19 39 rfl rfl) q57 q155 _ (Tropic.Mag.plus _ _ _ _ q160 _ q168)
                                                                      (@Tropic.checked q9 q36 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ q169 :) :); have q171 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                      (Tropic.spot_intro q9 q36 16 q33 39 rfl rfl) q170 :); have q174 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))) q171 (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 39 18))) q173 :); have q177 := (Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q9 q18 q5) _ (@Tropic.Mag.ofMul q9 q36 q17 _
                                                                      (Tropic.spot_intro q9 q36 2 q17 39 rfl rfl) q27 _ (Tropic.spot_intro q9 q36 3 q27 39 rfl rfl) _ _ (@Tropic.spot_intro q9 q36 1 _ 39 rfl rfl)
                                                                      (@Tropic.Op.divRow q9 q17 q19) (@Tropic.Step.cmp_z q9 q18 _ q11 q1)) :); have q178 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q176 2) _ q177 :);
                                                                      have q179 := (Tropic.Mag.plus _ _ _ _ q178 _ (@Tropic.Mag.plus q9 q36 _ _ (@Tropic.Mag.ofUnit q9 q36 _ _ (Tropic.Mag.negUnit _ _ _ q52)) _ (@Tropic.Mag.ofUnit q9 q36 _ _
                                                                      (Tropic.Mag.negUnit _ _ _ q61))) :); have q211 := (fun (q175 : Tropic.Cmp q9 q10 q29 q35) => have q205 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q9 q36 _ q10 q29 _
                                                                      (Tropic.spot_intro q9 q36 6 q29 39 rfl rfl) q35 _ (Tropic.spot_intro q9 q36 19 q35 39 rfl rfl) q175 q60 q182) _ q204 :); have q206 := (Tropic.Mag.plus _ _ _ _ q179 _
                                                                      (Tropic.Mag.plus _ _ _ _ q184 _ q205) :); have q207 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q36 0 q11 39 rfl rfl) _ _
                                                                      (@Tropic.spot_intro q9 q36 1 _ 39 rfl rfl) q1 q14 _ q206 (@Tropic.checked q9 q36 _ 39 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q207 q209) :) :);
                                                                      have q212 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q36 19 q35 39 rfl rfl) q211 :); have q213 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 39 19))) q212 2 :); have q228 := (fun (q218 : Tropic.Good q9 true true q29) => Tropic.Step.prod_nz _ q28 _ _
                                                                      (Tropic.Op.divRow q9 q28 q19) q51 q59 (Tropic.Step.sign_zero _ _ q226 q218) :); have q230 := (fun (q64 : ¬Tropic.Cmp q9 q10 q29 q24) =>
                                                                      have q214 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q36 7 q24 39 rfl rfl) q64 :); have q215 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                                                      (Tropic.Pack.spot (Nat.pow 39 7))) q214 4 :); have q216 := (Tropic.Lin.plus _ _ _ _ _ q174 _ (Tropic.Lin.plus _ _ _ _ _ q213 _ q215) :);
                                                                      have q217 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q68 _ q150) _ q216 :); (Tropic.Lin.finish q9 q36 true q29 true (Tropic.Pack.spot (Nat.pow 39 6))
                                                                      (Tropic.spot_intro q9 q36 6 q29 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.spot (Nat.pow 39 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 11)) (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15)))))) (Tropic.Pack.plus
                                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 39 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.spot (Nat.pow 39 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 39 6))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 19)) (Tropic.Pack.spot (Nat.pow 39 0)))
                                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 7)) 2) (Tropic.Pack.swap
                                                                      (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 39 0)) 1))) 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 10)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 39 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 18))))
                                                                      (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 19))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                      (Nat.pow 39 7))) 4)))) q217 0 (@Tropic.checked q9 q36 _ 39 rfl rfl) q228 :) :); have q231 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q36 6 q29 39 rfl rfl) _ _
                                                                      (Tropic.spot_intro q9 q36 7 q24 39 rfl rfl) (Classical.byContradiction q230) q60 (Tropic.Mag.twoMark q9 q18) :); have q232 := (Tropic.Mag.plus _ _ _ _ q62 _
                                                                      (Tropic.Mag.plus _ _ _ _ q63 _ q231) :); have q235 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q36 0 q11 39 rfl rfl) _ _ q233 q1 q14 _
                                                                      (Tropic.Mag.plus _ _ _ _ q55 _ q232) q234 :); (Tropic.Mag.finish _ _ q235 :)
                                                                    exact Classical.byContradiction q236)
theorem bounds (s : Slot) :
    peak z s + z.floorWide ≤ center z s ∧ center z s ≤ peak z s + 2*z.floorWide := by
  unfold center offset
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := floorWide q2
   let q4 := peak z s + q3
   let q5 := q2.toSettings
   let q6 := q5.q
   let q7 : (Hy ℤ) := hnatCast (step q2 q6 q4)
   let q8 := fare q2 q6 q7
   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q10 := peak z s + 2 * q3
   have q11 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q12 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q11 }
   let q13 := Tropic.Step.one q12
   let q14 := Tropic.Op.sub q12 q3 q13
   let q15 := max q4 0
   let q16 := Tropic.Step.zero q12
   let q17 := Tropic.Op.inv q12 2
   let q18 := HPrime.log q6
   let q19 : (Hy ℝ) := hnatCast q5.n
   let q20 := hintCast q7 * q18 / q19
   let q21 := q18 / q19
   let q22 := q15 + q21
   let q23 := Scale.v (Params.d q2)
   let q24 : (Tropic.Basis q12) := { base := 35, env := Tropic.fork q12 15 (Tropic.fork q12 7 (Tropic.fork q12 3 (Tropic.fork q12 1 (Tropic.fork q12 0 (fun h => peak z s) fun h => q3) (Tropic.fork q12 2 (fun h => q4) fun h =>
                                       Tropic.Op.sub q12 q3 (peak z s))) (Tropic.fork q12 5 (Tropic.fork q12 4 (fun h => q14) fun h => q13) (Tropic.fork q12 6 (fun h => Tropic.Op.sub q12 q15 q4) fun h => q15))) (Tropic.fork q12 11
                                       (Tropic.fork q12 9 (Tropic.fork q12 8 (fun h => Tropic.Op.sub q12 q15 q16) fun h => q16) (Tropic.fork q12 10 (fun h => q17) fun h => 2 * q3)) (Tropic.fork q12 13 (Tropic.fork q12 12 (fun h => q10)
                                       fun h => Tropic.Op.sub q12 q20 q10) (Tropic.fork q12 14 (fun h => q20) fun h => q21)))) (Tropic.fork q12 23 (Tropic.fork q12 19 (Tropic.fork q12 17 (Tropic.fork q12 16 (fun h => q22) fun h =>
     Tropic.Op.sub q12 q20 q22) (Tropic.fork q12 18 (fun h => hnatCast q5.T ^ 4) fun h => q19)) (Tropic.fork q12 21 (Tropic.fork q12 20 (fun h => Tropic.Op.inv q12 q19) fun h => q18) (Tropic.fork q12 22 (fun h => hnatCast q5.T) fun h =>
     Tropic.Step.cost q12 q3))) (Tropic.fork q12 27 (Tropic.fork q12 25 (Tropic.fork q12 24 (fun h => q23) fun h => Tropic.Step.cost q12 q23) (Tropic.fork q12 26 (fun h => q5.bar) fun h => Scale.v q5.h)) (Tropic.fork q12 29
     (Tropic.fork q12 28 (fun h => Tropic.Step.cost q12 (Scale.v q5.h)) fun h => Scale.v q5.G) (Tropic.fork q12 30 (fun h => 1 / 2) fun h => Tropic.Op.sub q12 (1 / 2) q18)))) }
   have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q24 4 q14 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 5 q13 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 1 q3 35 rfl rfl) (Tropic.Op.subRow q12 q3 q13)
   have q26 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) 2
   have q27 := Tropic.spot_intro q12 q24 0 (peak z s) 35 rfl rfl
   have q28 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q12 q24 3 _ 35 rfl rfl) _ _ q27 _ _ (Tropic.spot_intro q12 q24 1 q3 35 rfl rfl) (Tropic.Op.subRow q12 q3 (peak z s))
   have q29 := Tropic.Lin.radd _ _ _ _ q27 _ _ (Tropic.spot_intro q12 q24 1 q3 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 2 q4 35 rfl rfl) rfl
   have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q29) _ (Tropic.Lin.rzPlus _ _ _ q28 _ q26)
   have q31 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q12 2)
   have q32 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q24 10 q17 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 5 q13 35 rfl rfl) _ _ q31
   have q33 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q32) 2
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q12 q24 _ _ (@Tropic.spot_intro q12 q24 8 _ 35 rfl rfl) q16 _ (@Tropic.spot_intro q12 q24 9 q16 35 rfl rfl) q15 _ (@Tropic.spot_intro q12 q24 7 q15 35 rfl rfl)
     (@Tropic.Op.subRow q12 q15 q16)) _ q33
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q24 _ (@Tropic.Lin.radd q12 q24 _ _ (@Tropic.spot_intro q12 q24 6 _ 35 rfl rfl) q4 _ (Tropic.spot_intro q12 q24 2 q4 35 rfl rfl) q15 _
     (@Tropic.spot_intro q12 q24 7 q15 35 rfl rfl) (@Tropic.Op.subRow q12 q15 q4))) _ q34
   have q36 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q35)
   have q37 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q16)
   have q38 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q12 q24 9 q16 35 rfl rfl) q37
   have q39 := Tropic.spot_intro q12 q24 3 (Tropic.Op.sub q12 q3 (peak z s)) 35 rfl rfl
   have q40 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 q3 (peak z s))) (Tropic.Op.leSub q12 q3 (peak z s)) (@And.left _ _ (@here_peak z s))
   have q41 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 9))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q39 q40)
   have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q12 q24 _ (@Tropic.Lin.radd q12 q24 _ _ q27 _ _ (@Tropic.spot_intro q12 q24 11 _ 35 rfl rfl) q10 _ (@Tropic.spot_intro q12 q24 12 q10 35 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q12 q24 _
     (@Tropic.Lin.radd q12 q24 _ _ (@Tropic.spot_intro q12 q24 13 _ 35 rfl rfl) q10 _ (@Tropic.spot_intro q12 q24 12 q10 35 rfl rfl) q20 _ (@Tropic.spot_intro q12 q24 14 q20 35 rfl rfl) (@Tropic.Op.subRow q12 q20 q10)))
   have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q24 _ q29 _ (@Tropic.Lin.rscale q12 q24 _ _ (@Tropic.spot_intro q12 q24 11 _ 35 rfl rfl) q3 _ (Tropic.spot_intro q12 q24 1 q3 35 rfl rfl) 1 2
     (@Tropic.Op.scaleMul q12 _ q3 _ 1 2 rfl (Tropic.Op.castRow q12 2)))) _ q43
   have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q12 q24 7 q15 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 15 q21 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 16 q22 35 rfl rfl) rfl
   have q46 := Tropic.Lin.rzPlus _ _ _ q45 _ (@Tropic.Lin.rzPlus q12 q24 _ (@Tropic.Lin.radd q12 q24 _ _ (@Tropic.spot_intro q12 q24 17 _ 35 rfl rfl) q22 _ (Tropic.spot_intro q12 q24 16 q22 35 rfl rfl) q20 _
     (@Tropic.spot_intro q12 q24 14 q20 35 rfl rfl) (@Tropic.Op.subRow q12 q20 q22)) _ (Tropic.Lin.rzNeg _ _ _ q32))
   have q47 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q12 q24 _ (Tropic.Lin.rzNeg _ _ _ q25) _ (@Tropic.Lin.radd q12 q24 _ _ (@Tropic.spot_intro q12 q24 6 _ 35 rfl rfl) q4 _ (Tropic.spot_intro q12 q24 2 q4 35 rfl rfl) q15 _
     (@Tropic.spot_intro q12 q24 7 q15 35 rfl rfl) (@Tropic.Op.subRow q12 q15 q4))) _ q46
   have q48 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q47)
   have q50 := And.left (@And.right _ _ (@fare_step_trigger q2 q6 q4))
   have q54 := Tropic.spot_intro q12 q24 6 (Tropic.Op.sub q12 q15 q4) 35 rfl rfl
   let q58 := Tropic.Step.two q12
   let q60 := Scale.v q5.sharp
   have q61 := @Iff.mp _ (¬Tropic.Cmp q12 q60 (hnatCast q5.T) q13) (@Iff.refl _) (@And.left _ _ (@Settings.bounds q5))
   have q63 := fun (q59 : Tropic.Good q12 false false (hnatCast q5.T ^ 4)) => have q62 := (@Iff.mp (Tropic.Good q12 false false (hnatCast q5.T ^ 4)) (Tropic.Good q12 false false (hnatCast q5.T))
     (@Tropic.Step.pow_zero_link q12 _ _ 3 rfl) q59 :); (Tropic.Step.cmp_z _ _ _ _ q61 q62 :)
   have q64 := @Iff.mp _ (¬Tropic.Cmp q12 q60 q19 (hnatCast q5.T ^ 4)) (@Iff.refl _) (@And.right _ _ (@Settings.bounds q5))
   have q65 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q12 q24 19 q19 35 rfl rfl) _ _ (@Tropic.spot_intro q12 q24 20 _ 35 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q64)
   let q66 := Scale.v q5.u
   let q67 := Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 (Tropic.Mag.join q12 q60 q66) q3) q23) (Scale.v q5.r)) (Scale.v q5.h)
   have q68 := Tropic.Mag.ofUnit _ _ q67 _ (Tropic.Mag.negUnit _ _ _ q65)
   have q69 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q24 _ _ (@Tropic.Mag.ofUnit q12 q24 _ _ (@Tropic.Mag.ofOne q12 q24 _ (Tropic.spot_intro q12 q24 5 q13 35 rfl rfl))) 4) _ q68
   have q70 := @Iff.mp _ (¬Tropic.Cmp q12 q66 q3 q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
   have q71 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q5.h) (Scale.v q5.G) q13) (@Iff.refl _) (@And.left _ _ (@Settings.on_h q5))
   have q72 := Tropic.Step.cmp_link q12 q60 (Scale.v q5.G) q13 (@And.right _ _ (@And.right _ _ (@Settings.on_G q5))) (Tropic.Step.cmp_z _ _ _ _ q71)
   have q73 := Tropic.Mag.strong _ _ q67 _ _ _ (Tropic.spot_intro q12 q24 5 q13 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 1 q3 35 rfl rfl) q70 q72
   have q75 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q12 q13 2) (Tropic.Op.oneRow q12)
   have q76 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q12 q24 30 (1 / 2) 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 10 q17 35 rfl rfl) _ _ q75
   have q77 := Tropic.Lin.rzPlus _ _ _ q76 _ (@Tropic.Lin.radd q12 q24 _ _ (@Tropic.spot_intro q12 q24 31 _ 35 rfl rfl) q18 _ (Tropic.spot_intro q12 q24 21 q18 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 30 (1 / 2) 35 rfl rfl)
     (@Tropic.Op.subRow q12 _ q18))
   have q79 := Tropic.spot_intro q12 q24 31 (Tropic.Op.sub q12 (1 / 2) q18) 35 rfl rfl
   have q80 := @Iff.mp _ (Tropic.Good q12 true true (Tropic.Op.sub q12 (1 / 2) q18)) (Tropic.Op.leSub q12 (1 / 2) q18) (@And.left _ _ (@HPrime.log_bounds q6))
   have q84 := fun (q74 : ¬Tropic.Promo q12 true q17 q18) => have q78 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q12 q24 21 q18 35 rfl rfl) q74 :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 35 21))) q78 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q79 q80) :); have q82 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q77) _ q81 :);
     (Tropic.Lin.finish q12 q24 true q17 true (Tropic.Pack.spot (Nat.pow 35 10)) (Tropic.spot_intro q12 q24 10 q17 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 30)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 10)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 31)) (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 35 30))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 31))))) q82 0 (@Tropic.checked q12 q24 _ 35 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q31) :)
   have q85 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q84)
   have q88 := fun (q86 : Tropic.Good q12 false false q17) => Tropic.Op.scalePos _ _ _ _ q31 (Tropic.Step.of_zero _ _ true q86)
   have q91 := fun (q89 : Tropic.Good q12 false false (Tropic.Op.inv q12 q19)) => Tropic.Step.cmp_z _ _ _ _ q64 (@Iff.mp _ _ (@Tropic.Step.inv_good q12 q19 _ rfl _ _) q89)
   have q92 := Tropic.Step.prod_nz q12 q18 (Tropic.Op.inv q12 q19) q21 (Tropic.Op.divRow q12 q18 q19) (Tropic.Step.cmp_link _ q58 _ _ q85 q88) q91
   have q93 := Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q12 q24 21 q18 35 rfl rfl) _ _ (@Tropic.spot_intro q12 q24 20 _ 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 15 q21 35 rfl rfl) (Tropic.Op.divRow q12 q18 q19) q92
   have q94 := Tropic.Mag.plus _ _ _ _ q73 _ (Tropic.Mag.ofUnit _ _ q67 _ q93)
   have q95 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q12 q67 _ _ (@Tropic.Mag.leftMark q12 q67 _ _ (@Tropic.Mag.rootMark q12 q67)))
   have q96 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q95)
   have q97 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q24 21 q18 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 5 q13 35 rfl rfl) (Settings.q_log q5) (Tropic.Step.cmp_link _ q58 _ _ q85 q88) q96
   have q98 := Tropic.Mag.ofUnit _ _ q67 _ (@Tropic.Mag.negUnit q12 q24 _ (@Tropic.Mag.ofPow q12 q24 _ _ (@Tropic.spot_intro q12 q24 22 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q12 q24 18 _ 35 rfl rfl) 4 rfl
     (@Tropic.Step.cmp_z q12 q60 _ q13 q61)))
   have q102 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q24 21 q18 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 5 q13 35 rfl rfl) (Settings.q_log q5) (Tropic.Step.cmp_link _ q58 _ _ q85 q88) (Tropic.Mag.rootMark q12 q66)
   have q105 := fun (q101 : Tropic.Cmp q12 q58 q3 q17) => have q103 := (Tropic.Mag.plus _ _ _ _ q102 _ (@Tropic.Mag.plus q12 q24 q66 _ (@Tropic.Mag.weak q12 q24 q66 q58 q17 _ (Tropic.spot_intro q12 q24 10 q17 35 rfl rfl) q18 _
     (Tropic.spot_intro q12 q24 21 q18 35 rfl rfl) q85 q88 (@Tropic.Mag.twoMark q12 q66)) _ (@Tropic.Mag.weak q12 q24 q66 q58 q3 _ (Tropic.spot_intro q12 q24 1 q3 35 rfl rfl) q17 _ (Tropic.spot_intro q12 q24 10 q17 35 rfl rfl) q101
     (@Tropic.Step.cmp_z q12 q66 q3 q13 q70) (@Tropic.Mag.twoMark q12 q66))) :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q24 5 q13 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 1 q3 35 rfl rfl) q70 q72 _ q103
     (@Tropic.checked q12 q24 _ 35 rfl rfl) :); (Tropic.Mag.finish _ _ q104 :)
   have q106 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q24 10 q17 35 rfl rfl) q105
   have q107 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 10)) q106 2
   have q111 := fun (q99 : ¬Tropic.Cmp q12 q58 q3 q14) => have q100 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q12 q24 4 q14 35 rfl rfl) q99 :); have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 35 4)) q100 _ q107 :); have q109 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q12 q24 _ q3 _ (@Tropic.Lin.rzPlus q12 q24 _ (Tropic.Lin.rzNeg _ _ _ q25) _ (Tropic.Lin.rzNeg _ _ _ q32))) _ q108 :);
     (Tropic.Lin.finish q12 q24 false q3 false (Tropic.Pack.spot (Nat.pow 35 1)) (Tropic.spot_intro q12 q24 1 q3 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 10)) 2) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 5)) 1))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 10)) 2))) q109 0 (@Tropic.checked q12 q24 _ 35 rfl rfl)
        (Tropic.Step.cmp_z _ _ _ _ q70) :)
   have q112 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q24 1 q3 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 4 q14 35 rfl rfl) (Classical.byContradiction q111) (Tropic.Step.cmp_z _ _ _ _ q70) (Tropic.Mag.twoMark q12 q67)
   have q116 := fun (q113 : Tropic.Good q12 false false q14) => have q114 := (@Iff.mpr _ (Tropic.Good q12 true true q14) (Tropic.Op.leSub q12 q3 q13) (Tropic.Step.of_zero _ _ true q113) :);
     (@Iff.mp (1 < q3) _ (Tropic.Op.ltNot q12 q13 q3) (And.left (gaps_floorWide q2)) q114 :)
   have q122 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q12 q24 5 q13 35 rfl rfl)
   have q123 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q67 _ q122) _ (@Tropic.Mag.plus q12 q24 q67 _ (@Tropic.Mag.marked q12 q24 q67 q3 _ (@Tropic.spot_intro q12 q24 23 _ 35 rfl rfl) (@Tropic.Mag.rightMark q12 q67 _ q3 q95)) _
     (@Tropic.Mag.weak q12 q24 q67 q58 q3 _ (Tropic.spot_intro q12 q24 1 q3 35 rfl rfl) _ _ (@Tropic.spot_intro q12 q24 23 _ 35 rfl rfl) (@Tropic.Step.cost_lb q12 q3) (Tropic.Step.cmp_z _ _ _ _ q70) (Tropic.Mag.twoMark q12 q67)))
   have q124 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q24 5 q13 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 1 q3 35 rfl rfl) q70 q72 _ q123 (@Tropic.checked q12 q24 _ 35 rfl rfl)
   have q125 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q12 q67 _ _ (@Tropic.Mag.leftMark q12 q67 _ _ (@Tropic.Mag.rootMark q12 q67)))
   have q126 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q12 q24 25 _ 35 rfl rfl) q125
   have q127 := @Iff.mp _ (¬Tropic.Cmp q12 q66 q23 q13) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
   have q128 := Tropic.Mag.weak _ _ _ q58 _ _ (Tropic.spot_intro q12 q24 24 q23 35 rfl rfl) _ _ (@Tropic.spot_intro q12 q24 25 _ 35 rfl rfl) (Tropic.Step.cost_lb q12 q23) (Tropic.Step.cmp_z _ _ _ _ q127) (Tropic.Mag.twoMark q12 q67)
   have q129 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q67 _ q122) _ (Tropic.Mag.plus _ _ _ _ q126 _ q128)
   have q130 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q24 5 q13 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 24 q23 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@And.right _ _ (gaps_floorWide q2)))) q72 _ q129
     (@Tropic.checked q12 q24 _ 35 rfl rfl)
   have q132 := @Iff.mp _ (¬Tropic.Cmp q12 q66 q5.bar q13) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q5)))
   have q133 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q12 q24 26 _ 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 5 q13 35 rfl rfl) (@And.right _ _ (@Settings.on_r q5)) (Tropic.Step.cmp_z _ _ _ _ q132)
     (@Tropic.Mag.rightMark q12 q67 _ _ (@Tropic.Mag.leftMark q12 q67 _ _ (@Tropic.Mag.rootMark q12 q67)))
   have q134 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q24 5 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q12 q24 26 _ 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@gaps_d q2))) q72 _ q133
     (@Tropic.checked q12 q24 _ 35 rfl rfl)
   have q135 := @Iff.mp _ (¬Tropic.Cmp q12 (Scale.v q5.r) (Scale.v q5.h) q13) (@Iff.refl _) (@And.right _ _ (@Settings.on_h q5))
   have q136 := Tropic.Mag.weak _ _ _ q58 _ _ (@Tropic.spot_intro q12 q24 27 _ 35 rfl rfl) _ _ (@Tropic.spot_intro q12 q24 28 _ 35 rfl rfl) (@Tropic.Step.cost_lb q12 _) (Tropic.Step.cmp_z _ _ _ _ q135) (Tropic.Mag.twoMark q12 q67)
   have q137 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q12 q24 q67 _ _ (@Tropic.spot_intro q12 q24 28 _ 35 rfl rfl) (@Tropic.Mag.rightMark q12 q67 _ _ (@Tropic.Mag.rootMark q12 q67))) _ q136
   have q138 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q67 _ q122) _ q137
   have q139 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q24 5 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q12 q24 27 _ 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.on_h q5))) q72 _ q138
     (@Tropic.checked q12 q24 _ 35 rfl rfl)
   have q141 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q95)
   have q142 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q12 q24 29 _ 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 5 q13 35 rfl rfl) (@And.right _ _ (@And.right _ _ (@Settings.on_G q5))) (Tropic.Step.cmp_z _ _ _ _ q71) q141
   have q143 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q12 q24 5 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q12 q24 29 _ 35 rfl rfl) q71 q72 _ q142 (@Tropic.checked q12 q24 _ 35 rfl rfl)
   have q145 := fun (q57 : Tropic.Cmp q12 q58 q14 q21) => have q117 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q12 q24 4 q14 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 15 q21 35 rfl rfl) q57 q116 (Tropic.Mag.twoMark q12 q67) :);
     have q118 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q12 q24 q67 _ (@Tropic.Mag.strong q12 q24 q67 q60 q13 _ (Tropic.spot_intro q12 q24 5 q13 35 rfl rfl) _ _ (@Tropic.spot_intro q12 q24 22 _ 35 rfl rfl) q61 q72) 4) _
     (Tropic.Mag.plus _ _ _ _ q112 _ q117) :); have q119 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q97 _ q98) _ q118 :); have q120 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q69 _ q94) _ q119 :);
     have q121 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q12 q24 18 _ 35 rfl rfl) _ _ (Tropic.spot_intro q12 q24 19 q19 35 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Settings.bounds q5))) q63 _ q120
     (@Tropic.checked q12 q24 _ 35 rfl rfl) :); have q131 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q121 q124) q130 :); have q140 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q131 q134) q139 :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q140 q143) :)
   have q146 := Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q12 q24 15 q21 35 rfl rfl) q145
   have q147 := @Iff.mp (q8 ≤ q22) (Tropic.Good q12 true true (Tropic.Op.sub q12 q20 q22)) (Tropic.Op.leSub q12 q20 q22) (@And.right _ _ (@And.right _ _ (@fare_step_trigger q2 q6 q4)))
   have q148 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q12 q24 17 _ 35 rfl rfl) q147
   have q151 := fun (q149 : ¬Tropic.Good q12 true false q17) => Tropic.Op.scalePos _ _ _ _ q31 (Tropic.Step.sign_cover _ _ q149)
   have q152 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q12 q24 10 q17 35 rfl rfl) (Classical.byContradiction q151)
   have q153 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 10)) q152 2
   have q154 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) q148 _ q153
   have q155 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) q146 _ q154
   have q159 := fun (q157 : Tropic.Good q12 true true q14) => @Iff.mp (1 < q3) _ (Tropic.Op.ltNot q12 q13 q3) (And.left (gaps_floorWide q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q12 q3 q13) q157)
   have q164 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 10)) q152 4
   have q166 := Tropic.Lin.ofGood _ _ true q14 false _ _ q54 (Tropic.Op.maxX q12 q4 q16)
   have q170 := fun (q1 : ¬(q4 ≤ q8 ∧ q8 ≤ q10)) => have q52 := (fun (q49 : ¬Tropic.Good q12 true false (Tropic.Op.sub q12 q20 q10)) => have q51 := (@Iff.mpr (q8 ≤ q10) (Tropic.Good q12 true true (Tropic.Op.sub q12 q20 q10))
     (Tropic.Op.leSub q12 q20 q10) (@Tropic.Step.sign_cover q12 _ q49) :); (q1 (And.intro q50 q51) :) :); have q53 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q12 q24 13 _ 35 rfl rfl) (Classical.byContradiction q52) :);
     have q161 := (fun (q42 : Tropic.Good q12 false false (Tropic.Op.sub q12 q15 q4)) => have q55 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q54 (Tropic.Step.of_zero _ _ true q42) :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 35 13)) q53 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))) q55 :); have q156 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q48 _ q56) _ q155 :); (Tropic.Lin.finish q12 q24 true q14 true (Tropic.Pack.spot
     (Nat.pow 35 4)) (Tropic.spot_intro q12 q24 4 q14 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0))
     (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 35 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 12)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13)) (Tropic.Pack.spot (Nat.pow 35 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 7)) (Tropic.Pack.spot (Nat.pow 35 15)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 17)) (Tropic.Pack.spot (Nat.pow 35 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 14))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 10)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 5)) 1)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 13))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 17))) (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 35 10)) 2)))) q156 0 (@Tropic.checked q12 q24 _ 35 rfl rfl) q159 :) :); have q162 := (Tropic.Step.of_zero _ (Tropic.Op.sub q12 q15 q16) true (Tropic.Op.maxComp q12 q4 q16 q161) :);
     have q163 := (Tropic.Lin.ofGood _ _ _ q14 _ _ _ (@Tropic.spot_intro q12 q24 8 _ 35 rfl rfl) q162 :); have q165 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) q163 _ q164 :);
     have q167 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 35 6)) q166 _ q165 :); have q168 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q36 _ q41) _ q167 :);
     (Tropic.Lin.finish q12 q24 true q14 true (Tropic.Pack.spot (Nat.pow 35 4)) (@Tropic.spot_intro _ _ 4 _ 35 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 0)) (Tropic.Pack.spot (Nat.pow 35 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 3))
        (Tropic.Pack.spot (Nat.pow 35 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 4)) (Tropic.Pack.spot (Nat.pow 35 5)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 1))))) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.spot (Nat.pow 35 2))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 35 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 8)) (Tropic.Pack.spot (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 7)))) (Tropic.Pack.times
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 10)) 2) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 35 5)) 1)))) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 35 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 3))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 35 6)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 35 8))) (Tropic.Pack.times (Tropic.Pack.spot
        (Nat.pow 35 10)) 4)))) q168 1 (@Tropic.checked q12 q24 _ 35 rfl rfl) q159 :)
   exact Classical.byContradiction q170)

theorem window (s : Slot) (x : ℝˢ) :
    peak z s ≤ widen z s x ∧ widen z s x ≤ peak z s + 3*z.floorWide := by
  unfold widen; (set_option backward.isDefEq.respectTransparency false in
                 let q2 := floorWide z.toParams
                 let q3 := -q2
                 let q4 := max q3 (min x q2)
                 let q5 := center z s + q4
                 have q6 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                 let q7 := peak z s + 3 * q2
                 have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                 let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
                 let q10 := Tropic.Op.sub q9 q4 q3
                 let q11 := Tropic.Op.sub q9 (peak z s) q5
                 let q12 := Tropic.Op.sub q9 q5 q7
                 have q13 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                 let q14 := Tropic.Step.one q9
                 let q15 := Tropic.Op.sub q9 q2 q14
                 let q16 : (Tropic.Basis q9) := { base := 43, env := Tropic.fork q9 10 (Tropic.fork q9 4 (Tropic.fork q9 1 (Tropic.fork q9 0 (fun h => q3) fun h => q2) (Tropic.fork q9 2 (fun h => Tropic.Step.zero q9) (Tropic.fork q9 3
                                                    (fun h => q10) fun h => q4))) (Tropic.fork q9 7 (Tropic.fork q9 5 (fun h => center z s) (Tropic.fork q9 6 (fun h => q5) fun h => q11)) (Tropic.fork q9 8 (fun h => peak z s)
                                                    (Tropic.fork q9 9 (fun h => peak z s + q2) fun h => Tropic.Op.sub q9 (peak z s + q2) (center z s))))) (Tropic.fork q9 15 (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => 3 * q2) fun h =>
                   q7) (Tropic.fork q9 13 (fun h => q12) (Tropic.fork q9 14 (fun h => 2 * q2) fun h => peak z s + 2 * q2))) (Tropic.fork q9 18 (Tropic.fork q9 16 (fun h => Tropic.Op.sub q9 (center z s) (peak z s + 2 * q2))
                   (Tropic.fork q9 17 (fun h => q15) fun h => q14)) (Tropic.fork q9 19 (fun h => Tropic.Op.sub q9 q2 (min x q2)) (Tropic.fork q9 20 (fun h => min x q2) fun h => Tropic.Op.sub q9 q4 (min x q2))))) }
                 have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q16 3 q10 43 rfl rfl) _ _ (Tropic.spot_intro q9 q16 0 q3 43 rfl rfl) _ _ (Tropic.spot_intro q9 q16 4 q4 43 rfl rfl) (Tropic.Op.subRow q9 q4 q3)
                 have q18 := Tropic.spot_intro q9 q16 5 (center z s) 43 rfl rfl
                 have q19 := Tropic.Lin.radd _ _ _ _ q18 _ _ (Tropic.spot_intro q9 q16 4 q4 43 rfl rfl) _ _ (Tropic.spot_intro q9 q16 6 q5 43 rfl rfl) rfl
                 have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ (Tropic.Lin.rzNeg _ _ _ q19)
                 have q21 := Tropic.spot_intro q9 q16 2 (Tropic.Step.zero q9) 43 rfl rfl
                 have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q16 0 q3 43 rfl rfl) _ _ (Tropic.spot_intro q9 q16 1 q2 43 rfl rfl) _ _ q21 (Tropic.Op.negRow q9 q2)
                 have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 8 _ 43 rfl rfl) q2 _ (Tropic.spot_intro q9 q16 1 q2 43 rfl rfl) _ _
                   (@Tropic.spot_intro q9 q16 9 _ 43 rfl rfl) rfl)) _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 10 _ 43 rfl rfl) _ _ q18 _ _ (@Tropic.spot_intro q9 q16 9 _ 43 rfl rfl) (@Tropic.Op.subRow q9 _ _))
                 have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 q11 _ (@Tropic.spot_intro q9 q16 7 q11 43 rfl rfl) q5 _ (Tropic.spot_intro q9 q16 6 q5 43 rfl rfl) _ _
                   (@Tropic.spot_intro q9 q16 8 _ 43 rfl rfl) (@Tropic.Op.subRow q9 _ q5))) _ q23
                 have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q20) _ q24
                 have q26 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q9)
                 have q27 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ q21 (Tropic.Step.of_zero _ _ false q26)
                 have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q25) (Tropic.Pack.spot (Nat.pow 43 2)) q27
                 have q29 := Tropic.Lin.ofGood _ _ true q11 false _ _ (Tropic.spot_intro q9 q16 3 q10 43 rfl rfl) (@Tropic.Op.maxX q9 q3 _)
                 have q30 := Tropic.spot_intro q9 q16 10 (Tropic.Op.sub q9 (peak z s + q2) (center z s)) 43 rfl rfl
                 have q31 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (peak z s + q2) (center z s))) (@Tropic.Op.leSub q9 _ _) (@And.left _ _ (@bounds z s))
                 have q32 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 3)) q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q30 q31)
                 have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale q9 q16 _ _ (@Tropic.spot_intro q9 q16 11 _ 43 rfl rfl) q2 _ (Tropic.spot_intro q9 q16 1 q2 43 rfl rfl) 1 3 (@Tropic.Op.scaleMul q9 _ q2 _ 1 3 rfl
                   (@Tropic.Op.castRow q9 3))) _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 8 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 11 _ 43 rfl rfl) q7 _
                   (@Tropic.spot_intro q9 q16 12 q7 43 rfl rfl) rfl))
                 have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q9 q16 _ (@Tropic.Lin.rzNeg q9 q16 _ q22) _ q17) _ (Tropic.Lin.rzPlus _ _ _ q19 _ q35)
                 have q37 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q9 q16 _ _ (@Tropic.spot_intro q9 q16 14 _ 43 rfl rfl) q2 _ (Tropic.spot_intro q9 q16 1 q2 43 rfl rfl) 1 2 (@Tropic.Op.scaleMul q9 _ q2 _ 1 2 rfl
                   (@Tropic.Op.castRow q9 2)))
                 have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 q12 _ (@Tropic.spot_intro q9 q16 13 q12 43 rfl rfl) q7 _ (@Tropic.spot_intro q9 q16 12 q7 43 rfl rfl) q5 _
                   (Tropic.spot_intro q9 q16 6 q5 43 rfl rfl) (@Tropic.Op.subRow q9 q5 q7))) _ q37
                 have q39 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 q15 _ (Tropic.spot_intro q9 q16 17 q15 43 rfl rfl) q14 _ (@Tropic.spot_intro q9 q16 18 q14 43 rfl rfl) q2 _
                   (Tropic.spot_intro q9 q16 1 q2 43 rfl rfl) (@Tropic.Op.subRow q9 q2 q14))) 2
                 have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 16 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 15 _ 43 rfl rfl) _ _ q18 (@Tropic.Op.subRow q9 _ _)) _ q39
                 have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 8 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 14 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 15 _ 43 rfl rfl) rfl) _ q40
                 have q42 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q41)
                 have q43 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ q21 (Tropic.Step.of_zero _ _ true q26)
                 have q46 := fun (q44 : ¬Tropic.Good q9 true false q14) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q44)
                 have q47 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q9 q16 18 q14 43 rfl rfl) (Classical.byContradiction q46)
                 have q48 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 18)) q47 2
                 have q49 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) q43 _ q48
                 have q50 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q42) _ q49
                 have q55 := fun (q52 : Tropic.Good q9 false false q15) => have q53 := (@Iff.mpr _ (Tropic.Good q9 true true q15) (Tropic.Op.leSub q9 q2 q14) (Tropic.Step.of_zero _ _ true q52) :);
                   (@Iff.mp (1 < q2) _ (Tropic.Op.ltNot q9 q14 q2) (And.left (gaps_floorWide z.toParams)) q53 :)
                 have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 19 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 20 _ 43 rfl rfl) q2 _
                   (Tropic.spot_intro q9 q16 1 q2 43 rfl rfl) (@Tropic.Op.subRow q9 q2 _))) _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 21 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 20 _ 43 rfl rfl) q4 _
                   (Tropic.spot_intro q9 q16 4 q4 43 rfl rfl) (@Tropic.Op.subRow q9 q4 _))
                 have q60 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.rscale q9 q16 _ _ (@Tropic.spot_intro q9 q16 11 _ 43 rfl rfl) q2 _ (Tropic.spot_intro q9 q16 1 q2 43 rfl rfl) 1 3 (@Tropic.Op.scaleMul q9 _ q2 _ 1 3 rfl
                   (@Tropic.Op.castRow q9 3)))
                 have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 8 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 11 _ 43 rfl rfl) q7 _
                   (@Tropic.spot_intro q9 q16 12 q7 43 rfl rfl) rfl)) _ (@Tropic.Lin.rzNeg q9 q16 _ (@Tropic.Lin.radd q9 q16 q12 _ (Tropic.spot_intro q9 q16 13 q12 43 rfl rfl) q7 _ (@Tropic.spot_intro q9 q16 12 q7 43 rfl rfl) q5 _
                   (Tropic.spot_intro q9 q16 6 q5 43 rfl rfl) (@Tropic.Op.subRow q9 q5 q7)))
                 have q62 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.rzPlus q9 q16 _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 8 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 14 _ 43 rfl rfl) _ _
                   (@Tropic.spot_intro q9 q16 15 _ 43 rfl rfl) rfl) _ (@Tropic.Lin.radd q9 q16 _ _ (@Tropic.spot_intro q9 q16 16 _ 43 rfl rfl) _ _ (@Tropic.spot_intro q9 q16 15 _ 43 rfl rfl) _ _ q18 (@Tropic.Op.subRow q9 _ _)))
                 have q63 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q59 _ q60) _ (Tropic.Lin.rzPlus _ _ _ q61 _ q62)
                 have q64 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q9 q16 19 _ 43 rfl rfl) (Tropic.Op.minY q9 x q2)
                 have q65 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q63) (Tropic.Pack.spot (Nat.pow 43 19)) q64
                 have q66 := Tropic.spot_intro q9 q16 16 (Tropic.Op.sub q9 (center z s) (peak z s + 2 * q2)) 43 rfl rfl
                 have q67 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (center z s) (peak z s + 2 * q2))) (@Tropic.Op.leSub q9 _ _) (@And.right _ _ (@bounds z s))
                 have q68 := Tropic.spot_intro q9 q16 21 (Tropic.Op.sub q9 q4 (min x q2)) 43 rfl rfl
                 have q78 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ q21 (Tropic.Step.of_zero _ _ false q26)
                 have q79 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q16 _ q10 _ q25) (Tropic.Pack.spot (Nat.pow 43 2)) q78
                 have q93 := fun (q91 : Tropic.Good q9 true true q15) => @Iff.mp (1 < q2) _ (Tropic.Op.ltNot q9 q14 q2) (And.left (gaps_floorWide z.toParams)) (@Iff.mpr _ _ (Tropic.Op.leSub q9 q2 q14) q91)
                 have q101 := fun (q1 : ¬(peak z s ≤ q5 ∧ q5 ≤ q7)) => have q84 := (fun (q56 : ¬Tropic.Good q9 false false q10) => have q69 := (Tropic.Step.of_zero _ _ true (@Tropic.Op.maxComp q9 q3 _ q56) :);
                   have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 21))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q68 q69) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16)))
                   (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q66 q67) :); have q72 := (fun (q58 : ¬Tropic.Good q9 true true q12) => Tropic.Lin.finish q9 q16 true q12 true (Tropic.Pack.spot (Nat.pow 43 13))
                   (Tropic.spot_intro q9 q16 13 q12 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 43 19)) (Tropic.Pack.spot (Nat.pow 43 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 21)) (Tropic.Pack.spot (Nat.pow 43 20)))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 43 6)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 1)) 3))))) (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12))))) (Tropic.Pack.swap (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                   (Tropic.Pack.spot (Nat.pow 43 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot
                   (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.spot (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                   (Nat.pow 43 5)))))))) (Tropic.Pack.spot (Nat.pow 43 19))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16)))))
                   (Tropic.Lin.plus _ _ _ _ _ q65 _ q70) 0 (@Tropic.checked q9 q16 _ 43 rfl rfl) q58 :); have q73 := (@Iff.mpr _ (Tropic.Good q9 true true q12) (Tropic.Op.leSub q9 q5 q7) (Classical.byContradiction q72) :); have q75 := (fun
                   (q57 : ¬Tropic.Good q9 true false q11) => have q74 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q9 _ q5) (@Tropic.Step.sign_cover q9 q11 q57)) q73 :); (q1 q74 :) :); have q76 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
                   (Tropic.spot_intro q9 q16 7 q11 43 rfl rfl) (Classical.byContradiction q75) :); have q77 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 7)) q76 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10)))
                   (@Tropic.Lin.ofGood q9 q16 _ q10 _ _ _ q30 q31) :); have q82 := (fun (q80 : Tropic.Good q9 true true q10) => have q81 := (Tropic.Step.sign_zero _ _ (@Tropic.Op.maxX q9 q3 _) q80 :); (q56 q81 :) :);
                   (Tropic.Lin.finish q9 q16 true q10 true (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.spot_intro q9 q16 3 q10 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5))
                   (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot
                   (Nat.pow 43 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 1)))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9)))))))
                   (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Lin.plus _ _ _ _ _ q79 _ q77) 0
                   (@Tropic.checked q9 q16 _ 43 rfl rfl) q82 :) :); have q86 := (fun (q51 : Tropic.Cmp q9 (Tropic.Step.two q9) q15 q10) => Tropic.Step.cmp_link _ _ _ _ q51 q55 (Classical.byContradiction q84) :);
                   have q87 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q16 3 q10 43 rfl rfl) q86 :); have q95 := (fun (q34 : ¬Tropic.Promo q9 false q15 q12) => have q88 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                   (Tropic.spot_intro q9 q16 13 q12 43 rfl rfl) q34 :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 13)) q88 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16)))
                   (@Tropic.Lin.ofGood q9 q16 _ q15 _ _ _ q66 q67) :); have q90 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))) q87 _ q89 :); (Tropic.Lin.finish q9 q16 true q15 true (Tropic.Pack.spot
                   (Nat.pow 43 17)) (Tropic.spot_intro q9 q16 17 q15 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.spot
                   (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap
                   (Tropic.Pack.spot (Nat.pow 43 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 1)) 3)))
                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 12)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))) (Tropic.Pack.swap (Tropic.Pack.plus
                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 1)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                   (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 16)) (Tropic.Pack.spot
                   (Nat.pow 43 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 17)) (Tropic.Pack.spot (Nat.pow 43 18)))
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))))) 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 18)) 2))) (Tropic.Pack.plus
                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 16)))))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q90) 1
                   (@Tropic.checked q9 q16 _ 43 rfl rfl) q93 :) :); have q96 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q95) :); have q97 := (@Iff.mpr _ (Tropic.Good q9 true true q12) (Tropic.Op.leSub q9 q5 q7)
                   (Tropic.Step.sign_cover _ _ q96) :); have q99 := (fun (q33 : Tropic.Good q9 true true q11) => have q98 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub q9 _ q5) q33) q97 :); (q1 q98 :) :);
                   (Tropic.Lin.finish q9 q16 true q11 true (Tropic.Pack.spot (Nat.pow 43 7)) (@Tropic.spot_intro _ _ 7 _ 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                      (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                      (Nat.pow 43 3)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot
                      (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 6)))
                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.swap
                      (Tropic.Pack.spot (Nat.pow 43 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9))))))) (Tropic.Pack.spot
                      (Nat.pow 43 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Lin.plus _ _ _ _ _ q28 _ q32) 0 (@Tropic.checked q9 q16 _ 43 rfl rfl) q99 :)
                 exact Classical.byContradiction q101)

theorem wide (s : Slot) (x : ℝˢ) : z.Wide (widen z s x) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toParams
   let q3 := widen z s x
   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
   let q6 := floorWide q2
   let q7 := Tropic.Op.sub q5 q6 q3
   let q8 := peak z s
   let q9 := Tropic.Op.sub q5 q8 q3
   let q10 := Tropic.Op.sub q5 q6 q8
   let q11 := Tropic.Step.one q5
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q13 := Tropic.Op.sub q5 q3 (q8 + 3 * q6)
   let q14 := Params.d q2
   let q15 := Scale.v q14
   let q16 := q15 ^ 2
   let q17 := Tropic.Op.sub q5 q8 q16
   let q18 : (Tropic.Basis q5) := { base := 19, env := Tropic.fork q5 7 (Tropic.fork q5 3 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => q6) fun h => q9)) (Tropic.fork q5 5 (Tropic.fork q5 4
                                      (fun h => q8) fun h => q10) (Tropic.fork q5 6 (fun h => Tropic.Op.sub q5 q6 q11) fun h => q11))) (Tropic.fork q5 11 (Tropic.fork q5 9 (Tropic.fork q5 8 (fun h => 3 * q6) fun h => q8 + 3 * q6)
     (Tropic.fork q5 10 (fun h => q13) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 13 (Tropic.fork q5 12 (fun h => q15) fun h => Tropic.Step.cost q5 q15) (Tropic.fork q5 14 (fun h => q17) fun h => q16))) }
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q18 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q3 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 q6 19 rfl rfl) (Tropic.Op.subRow q5 q6 q3)
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q18 3 q9 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q3 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 4 q8 19 rfl rfl) (Tropic.Op.subRow q5 q8 q3)
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q18 5 q10 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 4 q8 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 2 q6 19 rfl rfl) (Tropic.Op.subRow q5 q6 q8)
   have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
   have q23 := @Iff.mp _ (Tropic.Good q5 true true q9) (Tropic.Op.leSub q5 q8 q3) (@And.left _ _ (@window z s x))
   have q24 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q18 3 q9 19 rfl rfl) q23
   have q25 := @Iff.mp _ (Tropic.Good q5 true true q10) (Tropic.Op.leSub q5 q6 q8) (@And.left _ _ (@here_peak z s))
   have q26 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q18 5 q10 19 rfl rfl) q25
   have q27 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q26
   have q28 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q22) _ q27
   have q32 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg q5 q18 _ (@Tropic.Lin.radd q5 q18 _ _ (@Tropic.spot_intro q5 q18 6 _ 19 rfl rfl) q11 _ (Tropic.spot_intro q5 q18 7 q11 19 rfl rfl) q6 _
     (Tropic.spot_intro q5 q18 2 q6 19 rfl rfl) (@Tropic.Op.subRow q5 q6 q11)))
   have q33 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q32)
   have q36 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q18 3 q9 19 rfl rfl) q23
   have q37 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q5 q18 5 q10 19 rfl rfl) q25
   have q40 := fun (q38 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 q6 q11)) => @Iff.mp (1 < q6) _ (Tropic.Op.ltNot q5 q11 q6) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q6 q11)
     (@Tropic.Step.sign_cover q5 _ q38))
   have q41 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q5 q18 6 _ 19 rfl rfl) (Classical.byContradiction q40)
   have q42 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) q37 (Tropic.Pack.spot (Nat.pow 19 6)) q41
   have q43 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q36 _ q42
   have q45 := fun (q31 : ¬Tropic.Promo q5 true q11 q3) => have q34 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q18 1 q3 19 rfl rfl) q31 :); have q35 := (Tropic.Lin.plus _ _ _ _ _ q33 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 1))) q34 :); (Tropic.Lin.finish q5 q18 true q11 true (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.spot_intro q5 q18 7 q11 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
                                 (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 19 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Lin.plus _ _ _ _ _ q35 _ q43) 0 (@Tropic.checked q5 q18 _ 19 rfl rfl)
                                 (Tropic.Step.pos_one q5) :)
   have q47 := fun (q30 : ¬Tropic.Good q5 true false q3) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q45) (Tropic.Step.sign_cover _ _ q30)
   let q49 := Tropic.Step.two q5
   let q50 := q2.toSettings
   let q51 := Scale.v q50.G
   have q52 := @Iff.mp _ (¬Tropic.Cmp q5 q49 q51 q11) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
   have q53 := Tropic.Step.cmp_link q5 (Scale.v q50.sharp) q51 q11 (@And.right _ _ (@Settings.on_sharp _)) (Tropic.Step.cmp_z _ _ _ _ q52)
   have q54 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q18 7 q11 19 rfl rfl)
   have q55 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q5 q18 13 _ 19 rfl rfl) (Tropic.Mag.rootMark q5 q15)
   have q56 := Tropic.Mag.ofUnit _ _ q15 _ q54
   have q57 := Tropic.Mag.times _ _ _ _ q55 2
   have q58 := @Iff.mp _ (¬Tropic.Cmp q5 q6 q15 q11) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_floorWide q2)))
   have q59 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q5 q18 12 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 13 _ 19 rfl rfl) (Tropic.Step.cost_lb q5 q15) (Tropic.Step.cmp_z _ _ _ _ q58) (Tropic.Mag.twoMark q5 q15)
   have q61 := Tropic.Lin.ofZero _ _ true q3 _ (@Tropic.Lin.rzPlus q5 q18 _ (@Tropic.Lin.rzNeg q5 q18 _ q20) _ (@Tropic.Lin.radd q5 q18 q17 _ (@Tropic.spot_intro q5 q18 14 q17 19 rfl rfl) q16 _
     (Tropic.spot_intro q5 q18 15 q16 19 rfl rfl) q8 _ (Tropic.spot_intro q5 q18 4 q8 19 rfl rfl) (@Tropic.Op.subRow q5 q8 q16)))
   have q63 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q18 _ _ q54) _ (@Tropic.Mag.marked q5 q18 _ q6 _ (@Tropic.spot_intro q5 q18 11 _ 19 rfl rfl) (@Tropic.Mag.rightMark q5 _ q15 q6 (@Tropic.Mag.rootMark q5 _)))
   have q64 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q50.u) q6 q11) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
   have q65 := Tropic.spot_intro q5 q18 11 (Tropic.Step.cost q5 q6) 19 rfl rfl
   have q66 := Tropic.Mag.twoMark q5 (Tropic.Mag.join q5 q15 q6)
   have q67 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q5 q18 2 q6 19 rfl rfl) _ _ q65 (Tropic.Step.cost_lb q5 q6) (Tropic.Step.cmp_z _ _ _ _ q64) q66
   have q69 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale q5 q18 _ _ (@Tropic.spot_intro q5 q18 8 _ 19 rfl rfl) q6 _ (Tropic.spot_intro q5 q18 2 q6 19 rfl rfl) 1 3 (@Tropic.Op.scaleMul q5 _ q6 _ 1 3 rfl (@Tropic.Op.castRow q5 3)))
   have q70 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q69) _ (@Tropic.Lin.rzPlus q5 q18 _ (@Tropic.Lin.radd q5 q18 q8 _ (Tropic.spot_intro q5 q18 4 q8 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 8 _ 19 rfl rfl) _ _
     (@Tropic.spot_intro q5 q18 9 _ 19 rfl rfl) rfl) _ (@Tropic.Lin.radd q5 q18 q13 _ (@Tropic.spot_intro q5 q18 10 q13 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 9 _ 19 rfl rfl) q3 _ (Tropic.spot_intro q5 q18 1 q3 19 rfl rfl)
     (@Tropic.Op.subRow q5 q3 _)))
   have q73 := @Iff.mp _ (Tropic.Good q5 true true q13) (@Tropic.Op.leSub q5 q3 _) (@And.right _ _ (@window z s x))
   have q74 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro q5 q18 10 q13 19 rfl rfl) q73
   have q78 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q45)
   have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q5 q18 _ q15 _ (@Tropic.spot_intro q5 q18 13 _ 19 rfl rfl) (@Tropic.Mag.leftMark q5 _ q15 q6 (@Tropic.Mag.rootMark q5 _))) _ (@Tropic.Mag.weak q5 q18 _ q49 q15 _
     (Tropic.spot_intro q5 q18 12 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q5 q18 13 _ 19 rfl rfl) (Tropic.Step.cost_lb q5 q15) (Tropic.Step.cmp_z _ _ _ _ q58) q66)
   have q90 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 q18 _ _ q54) _ q89
   have q91 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 7 q11 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 12 q15 19 rfl rfl) q58 q53 _ q90 (@Tropic.checked q5 q18 _ 19 rfl rfl)
   have q97 := @Iff.mp _ (Tropic.Good q5 true true q17) (Tropic.Op.leSub q5 q8 q16) (@And.right _ _ (@here_peak z s))
   have q98 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro q5 q18 14 q17 19 rfl rfl) q97
   have q100 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q45)
   have q108 := fun (q48 : ¬Tropic.Cmp q5 q15 q3 q11) => have q93 := (fun (q62 : Tropic.Cmp q5 q49 q3 q9) => have q80 := (fun (q77 : Tropic.Good q5 true false q9) => Tropic.Step.cmp_link _ _ _ _ q62 (Tropic.Step.cmp_link _ q49 _ _ q78 q53)
     (Tropic.Step.sign_zero _ _ q77 q23) :); have q82 := (fun (q68 : ¬Tropic.Promo q5 true q9 q6) => have q71 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q18 2 q6 19 rfl rfl) q68 :); have q72 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) q71 3 :); have q75 := (Tropic.Lin.plus _ _ _ _ _ q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))) q74 :); have q76 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q9 _ q70) _ q75 :); (Tropic.Lin.finish q5 q18 true q9 false (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro q5 q18 3 q9 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 19 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 2)) 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 10))))) q76 0 (@Tropic.checked q5 q18 _ 19 rfl rfl) q80 :) :); have q83 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q82) :); have q84 := (Tropic.Step.cmp_link _ _ _ _ q62 (Tropic.Step.cmp_link _ q49 _ _ q78 q53) :); have q85 := (Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q5 q18 3 q9 19 rfl rfl) _ _
     (Tropic.spot_intro q5 q18 2 q6 19 rfl rfl) q83 q84 q66 :); have q86 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q5 q18 _ q49 q3 _ (Tropic.spot_intro q5 q18 1 q3 19 rfl rfl) q9 _ (Tropic.spot_intro q5 q18 3 q9 19 rfl rfl) q62
     (@Tropic.Step.cmp_link q5 q49 q11 q3 (@Tropic.Step.promo_cmp q5 q11 q3 _ (Classical.byContradiction q45)) q53) q66) _ q85 :); have q87 := (Tropic.Mag.plus _ _ _ _ q63 _ (Tropic.Mag.plus _ _ _ _ q67 _ q86) :);
     have q88 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q18 7 q11 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q3 19 rfl rfl) q48 q53 _ q87 (@Tropic.checked q5 q18 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q88 q91) :) :); have q94 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q5 q18 3 q9 19 rfl rfl) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ _ q61 (Tropic.Pack.spot (Nat.pow 19 3)) q94 :);
     have q102 := (fun (q60 : ¬Tropic.Cmp q5 q49 q3 q16) => have q96 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q18 15 q16 19 rfl rfl) q60 :); have q99 := (Tropic.Lin.plus q5 q18 true q3 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 19 15))) q96 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))) q98 :); (Tropic.Lin.finish q5 q18 true q3 true (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.spot_intro q5 q18 1 q3 19 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 14)) (Tropic.Pack.spot (Nat.pow 19 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 14))))) (Tropic.Lin.plus _ _ _ _ _ q95 _ q99) 0 (@Tropic.checked q5 q18 _ 19 rfl rfl) q100 :) :); have q103 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q5 q18 1 q3 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 15 q16 19 rfl rfl) (Classical.byContradiction q102) (Tropic.Step.cmp_link _ q49 _ _ q78 q53) (Tropic.Mag.twoMark q5 q15) :); have q104 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.ofUnit q5 q18 q15 _ (@Tropic.Mag.ofPow q5 q18 q15 _ (Tropic.spot_intro q5 q18 12 q15 19 rfl rfl) q16 _ (@Tropic.spot_intro q5 q18 15 q16 19 rfl rfl) 2 rfl (Tropic.Step.cmp_z _ _ _ _ q58))) _ q103 :);
     have q105 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q59 2) _ q104 :); have q106 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q56 _ q57) _ q105 :); have q107 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q5 q18 7 q11 19 rfl rfl) _ _ (Tropic.spot_intro q5 q18 1 q3 19 rfl rfl) q48 q53 _ q106 (@Tropic.checked q5 q18 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ q107 :)
   have q109 := @And.intro (0 ≤ q3) (Scale.Mod q14 q3) (Classical.byContradiction q47) (Classical.byContradiction q108)
   have q113 := fun (q1 : ¬Wide q2 q3) => have q111 := (fun (q29 : Tropic.Good q5 true true q7) => have q110 := (@And.intro (Width q2 q3) _ q109 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q6 q3) q29) :); (q1 q110 :) :);
     (Tropic.Lin.finish q5 q18 true q7 true (Tropic.Pack.spot (Nat.pow 19 0)) (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) q28 0 (@Tropic.checked q5 q18 _ 19 rfl rfl) q111 :)
   exact Classical.byContradiction q113)

theorem widen_at (s : Slot) {x} (hx : z.u.Mod x) :
    widen z s x = z.fare z.q (offset z s) + x := by
  unfold widen center
  rw [min_eq_left (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := z.toParams
                       let q3 := floorWide q2
                       have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                       let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                       let q6 := q2.toSettings
                       let q7 := Tropic.Step.one q5
                       have q8 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q6.u) q3 q7) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                       let q9 := Tropic.Step.two q5
                       have q10 := @Iff.mp _ (¬Tropic.Cmp q5 q9 (Scale.v q6.G) q7) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q6))
                       have q11 := Tropic.Step.cmp_link q5 (Scale.v q6.sharp) (Scale.v q6.G) q7 (@And.right _ _ (@Settings.on_sharp q6)) (Tropic.Step.cmp_z _ _ _ _ q10)
                       let q13 := Tropic.Op.sub q5 q3 q7
                       let q14 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q7) fun h => q3) (Tropic.fork q5 2 (fun h => x) (Tropic.fork q5 3 (fun h => q13) fun h => Tropic.Op.sub q5 x q3)) }
                       have q15 := Tropic.spot_intro q5 q14 4 (Tropic.Op.sub q5 x q3) 11 rfl rfl
                       have q16 := Tropic.Lin.radd _ _ _ _ q15 _ _ (Tropic.spot_intro q5 q14 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 x 11 rfl rfl) (Tropic.Op.subRow q5 x q3)
                       have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q14 3 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 1 q3 11 rfl rfl) (Tropic.Op.subRow q5 q3 q7)
                       have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ (Tropic.Lin.rzNeg _ _ _ q17)
                       have q27 := fun (q25 : ¬Tropic.Good q5 true false q13) => @Iff.mp (1 < q3) _ (Tropic.Op.ltNot q5 q7 q3) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q3 q7)
                         (@Tropic.Step.sign_cover q5 q13 q25))
                       have q28 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro q5 q14 3 q13 11 rfl rfl) (Classical.byContradiction q27)
                       have q37 := fun (q35 : Tropic.Cmp q5 q9 q3 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q14 _ _ q7 _ (Tropic.spot_intro q5 q14 0 q7 11 rfl rfl) q3 _ (Tropic.spot_intro q5 q14 1 q3 11 rfl rfl) q8 q11 _
                         (@Tropic.Mag.weak q5 q14 _ q9 q3 _ (Tropic.spot_intro q5 q14 1 q3 11 rfl rfl) q7 _ (Tropic.spot_intro q5 q14 0 q7 11 rfl rfl) q35 (@Tropic.Step.cmp_z q5 _ q3 q7 q8) (@Tropic.Mag.twoMark q5 _))
                         (@Tropic.checked q5 q14 _ 11 rfl rfl))
                       have q38 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q14 0 q7 11 rfl rfl) q37
                       have q43 := fun (q34 : ¬Tropic.Cmp q5 q9 q3 q13) => have q39 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q14 3 q13 11 rfl rfl) q34 :); have q40 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 11 0))) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))) q39 :); have q41 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q14 _ q3 _ q17) _ q40 :);
                         (Tropic.Lin.finish q5 q14 false q3 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q5 q14 1 q3 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                            (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 11 3))))) q41 0 (@Tropic.checked q5 q14 _ 11 rfl rfl) (@Tropic.Step.cmp_z q5 _ q3 q7 q8) :)
                       have q44 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 1 q3 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 3 q13 11 rfl rfl) (Classical.byContradiction q43) (Tropic.Step.cmp_z _ _ _ _ q8) (Tropic.Mag.twoMark q5
                         (Scale.v q6.u))
                       have q48 := fun (q46 : ¬Tropic.Good q5 true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q46)
                       have q49 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q5 q14 0 q7 11 rfl rfl) (Classical.byContradiction q48)
                       have q50 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q14 _ q13 _ q18) (Tropic.Pack.spot (Nat.pow 11 0)) q49
                       have q55 := fun (q53 : Tropic.Good q5 true true q13) => @Iff.mp (1 < q3) _ (Tropic.Op.ltNot q5 q7 q3) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _ (@Tropic.Op.leSub q5 q3 q7) q53)
                       have q61 := fun (q58 : Tropic.Good q5 false false q13) => have q59 := (@Iff.mpr _ (Tropic.Good q5 true true q13) (Tropic.Op.leSub q5 q3 q7) (Tropic.Step.of_zero _ _ true q58) :);
                         (@Iff.mp (1 < q3) _ (Tropic.Op.ltNot q5 q7 q3) (And.left (gaps_floorWide q2)) q59 :)
                       have q65 := fun (q1 : ¬x ≤ q3) => have q23 := (fun (q21 : ¬Tropic.Good q5 true false (Tropic.Op.sub q5 x q3)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q5 x q3) (@Tropic.Step.sign_cover q5 _ q21)) :);
                         have q24 := (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q15 (Classical.byContradiction q23) :); have q29 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 11 4)) q24 (Tropic.Pack.spot (Nat.pow 11 3)) q28 :);
                         have q31 := (fun (q12 : ¬Tropic.Promo q5 true q7 x) => have q19 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q5 q14 2 x 11 rfl rfl) q12 :); have q20 := (Tropic.Lin.plus _ _ _ _ _
                         (Tropic.Lin.ofZero _ _ true q7 _ q18) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q19 :); (Tropic.Lin.finish q5 q14 true q7 true (Tropic.Pack.spot (Nat.pow 11 0)) (@Tropic.spot_intro q5 _ 0 q7 11 rfl rfl)
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Lin.plus _ _ _ _ _ q20 _ q29) 0 (@Tropic.checked q5 q14 _ 11 rfl rfl)
                         (Tropic.Step.pos_one q5) :) :); have q32 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q31) :); have q33 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 2 x 11 rfl rfl) _ _
                         (Tropic.spot_intro q5 q14 0 q7 11 rfl rfl) hx (Tropic.Step.cmp_link _ q9 _ _ q32 q11) (Tropic.Mag.rootMark q5 (Scale.v q6.u)) :); have q57 := (fun (q45 : ¬Tropic.Cmp q5 q9 q13 x) =>
                         have q51 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q14 2 x 11 rfl rfl) q45 :); have q52 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q51 (Tropic.Pack.spot
                         (Nat.pow 11 4)) (@Tropic.Lin.ofGood q5 q14 _ q13 _ _ _ q15 (Classical.byContradiction q23)) :); (Tropic.Lin.finish q5 q14 true q13 true (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q14 3 q13 11 rfl rfl)
                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 11 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) (Tropic.Pack.spot
                         (Nat.pow 11 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.spot (Nat.pow 11 4)))) (Tropic.Lin.plus _ _ _ _ _ q50 _ q52) 0 (@Tropic.checked q5 q14 _ 11 rfl rfl) q55 :) :);
                         have q62 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q14 3 q13 11 rfl rfl) _ _ (Tropic.spot_intro q5 q14 2 x 11 rfl rfl) (Classical.byContradiction q57) q61 (Tropic.Mag.twoMark q5 (Scale.v q6.u)) :);
                         have q63 := (Tropic.Mag.plus _ _ _ _ q33 _ (Tropic.Mag.plus _ _ _ _ q44 _ q62) :); have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) _ _
                         (@Tropic.spot_intro _ _ 1 q3 11 rfl rfl) q8 q11 _ q63 (@Tropic.checked q5 q14 _ 11 rfl rfl) :); (Tropic.Mag.finish _ _ q64 :)
                       exact Classical.byContradiction q65)), max_eq_right (by (set_option backward.isDefEq.respectTransparency false in
                                                                                let q2 := z.toParams
                                                                                let q3 := floorWide q2
                                                                                let q4 := -q3
                                                                                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                                                                                let q7 := q2.toSettings
                                                                                let q8 := Tropic.Step.one q6
                                                                                have q9 := @Iff.mp _ (¬Tropic.Cmp q6 (Scale.v q7.u) q3 q8) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                                                let q10 := Tropic.Step.two q6
                                                                                have q11 := @Iff.mp _ (¬Tropic.Cmp q6 q10 (Scale.v q7.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q7))
                                                                                have q12 := Tropic.Step.cmp_link q6 (Scale.v q7.sharp) (Scale.v q7.G) q8 (@And.right _ _ (@Settings.on_sharp q7)) (Tropic.Step.cmp_z _ _ _ _ q11)
                                                                                let q14 := Tropic.Op.sub q6 q3 q8
                                                                                let q15 : (Tropic.Basis q6) := { base := 15, env := Tropic.fork q6 2 (Tropic.fork q6 0 (fun h => q8) (Tropic.fork q6 1 (fun h => q3) fun h => x))
                                                                                                                   (Tropic.fork q6 4 (Tropic.fork q6 3 (fun h => q14) fun h => q4) (Tropic.fork q6 5 (fun h => Tropic.Step.zero q6) fun h =>
                                                                                  Tropic.Op.sub q6 q4 x)) }
                                                                                have q16 := Tropic.spot_intro q6 q15 6 (Tropic.Op.sub q6 q4 x) 15 rfl rfl
                                                                                have q17 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q6 q15 2 x 15 rfl rfl) _ _ (Tropic.spot_intro q6 q15 4 q4 15 rfl rfl) (Tropic.Op.subRow q6 q4 x)
                                                                                have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q15 3 q14 15 rfl rfl) _ _ (Tropic.spot_intro q6 q15 0 q8 15 rfl rfl) _ _
                                                                                  (Tropic.spot_intro q6 q15 1 q3 15 rfl rfl) (Tropic.Op.subRow q6 q3 q8)
                                                                                have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ (Tropic.Lin.rzNeg _ _ _ q18)
                                                                                have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q6 _ _ (@Tropic.Lin.radd q6 _ q4 _ (@Tropic.spot_intro q6 _ 4 q4 15 rfl rfl) q3 _
                                                                                  (@Tropic.spot_intro q6 _ 1 q3 15 rfl rfl) _ _ (@Tropic.spot_intro q6 _ 5 _ 15 rfl rfl) (@Tropic.Op.negRow q6 q3))) _ q19
                                                                                have q21 := Tropic.spot_intro q6 q15 5 (Tropic.Step.zero q6) 15 rfl rfl
                                                                                have q22 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q6)
                                                                                have q23 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ q21 (Tropic.Step.of_zero _ _ true q22)
                                                                                have q24 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q23
                                                                                have q32 := fun (q30 : ¬Tropic.Good q6 true false q14) => @Iff.mp (1 < q3) _ (Tropic.Op.ltNot q6 q8 q3) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _
                                                                                  (@Tropic.Op.leSub q6 q3 q8) (@Tropic.Step.sign_cover q6 q14 q30))
                                                                                have q33 := Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro q6 q15 3 q14 15 rfl rfl) (Classical.byContradiction q32)
                                                                                have q43 := fun (q41 : Tropic.Cmp q6 q10 q3 q8) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q6 q15 _ _ q8 _ (Tropic.spot_intro q6 q15 0 q8 15 rfl rfl) q3 _
                                                                                  (Tropic.spot_intro q6 q15 1 q3 15 rfl rfl) q9 q12 _ (@Tropic.Mag.weak q6 q15 _ q10 q3 _ (Tropic.spot_intro q6 q15 1 q3 15 rfl rfl) q8 _
                                                                                  (Tropic.spot_intro q6 q15 0 q8 15 rfl rfl) q41 (@Tropic.Step.cmp_z q6 _ q3 q8 q9) (@Tropic.Mag.twoMark q6 _)) (@Tropic.checked q6 q15 _ 15 rfl rfl))
                                                                                have q44 := Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q15 0 q8 15 rfl rfl) q43
                                                                                have q49 := fun (q40 : ¬Tropic.Cmp q6 q10 q3 q14) => have q45 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q15 3 q14 15 rfl rfl) q40 :);
                                                                                  have q46 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) q45 :);
                                                                                  have q47 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q15 _ q3 _ q18) _ q46 :);
                                                                                  (Tropic.Lin.finish q6 q15 false q3 true (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.spot_intro q6 q15 1 q3 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))
                                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))))) q47 0
                                                                                     (@Tropic.checked q6 q15 _ 15 rfl rfl) (@Tropic.Step.cmp_z q6 _ q3 q8 q9) :)
                                                                                have q50 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 1 q3 15 rfl rfl) _ _ (Tropic.spot_intro q6 q15 3 q14 15 rfl rfl)
                                                                                  (Classical.byContradiction q49) (Tropic.Step.cmp_z _ _ _ _ q9) (Tropic.Mag.twoMark q6 (Scale.v q7.u))
                                                                                have q54 := fun (q52 : ¬Tropic.Good q6 true false q8) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q52)
                                                                                have q55 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q6 q15 0 q8 15 rfl rfl) (Classical.byContradiction q54)
                                                                                have q59 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q21 (Tropic.Step.of_zero _ _ true q22)
                                                                                have q60 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q6 q15 _ q14 _ q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q59
                                                                                have q63 := fun (q61 : Tropic.Good q6 true true q14) => @Iff.mp (1 < q3) _ (Tropic.Op.ltNot q6 q8 q3) (@And.left _ _ (@gaps_floorWide q2)) (@Iff.mpr _ _
                                                                                  (@Tropic.Op.leSub q6 q3 q8) q61)
                                                                                have q69 := fun (q66 : Tropic.Good q6 false false q14) => have q67 := (@Iff.mpr _ (Tropic.Good q6 true true q14) (Tropic.Op.leSub q6 q3 q8)
                                                                                  (Tropic.Step.of_zero _ _ true q66) :); (@Iff.mp (1 < q3) _ (Tropic.Op.ltNot q6 q8 q3) (And.left (gaps_floorWide q2)) q67 :)
                                                                                have q73 := fun (q1 : ¬q4 ≤ x) => have q28 := (fun (q26 : ¬Tropic.Good q6 true false (Tropic.Op.sub q6 q4 x)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q6 q4 x)
                                                                                  (@Tropic.Step.sign_cover q6 _ q26)) :); have q29 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q16 (Classical.byContradiction q28) :);
                                                                                  have q34 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 6)) q29 (Tropic.Pack.spot (Nat.pow 15 3)) q33 :); have q37 := (fun
                                                                                  (q13 : ¬Tropic.Promo q6 false q8 x) => have q25 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q6 q15 2 x 15 rfl rfl) q13 :);
                                                                                  have q35 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 2)) q25 _ q34 :); (Tropic.Lin.finish q6 q15 true q8 true (Tropic.Pack.spot (Nat.pow 15 0))
                                                                                  (@Tropic.spot_intro q6 _ 0 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus
                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                  (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0)))
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                  (Nat.pow 15 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 3))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q35) 0
                                                                                  (@Tropic.checked q6 q15 _ 15 rfl rfl) (Tropic.Step.pos_one q6) :) :); have q38 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q37) :);
                                                                                  have q39 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 2 x 15 rfl rfl) _ _ (Tropic.spot_intro q6 q15 0 q8 15 rfl rfl) hx
                                                                                  (Tropic.Step.cmp_link _ q10 _ _ q38 q12) (Tropic.Mag.rootMark q6 (Scale.v q7.u)) :); have q65 := (fun (q51 : ¬Tropic.Cmp q6 q10 q14 x) =>
                                                                                  have q56 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q6 q15 2 x 15 rfl rfl) q51 :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                                  (Nat.pow 15 2)) q56 (Tropic.Pack.spot (Nat.pow 15 6)) (@Tropic.Lin.ofGood q6 q15 _ q14 _ _ _ q16 (Classical.byContradiction q28)) :);
                                                                                  have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 0)) q55 _ q57 :); (Tropic.Lin.finish q6 q15 true q14 true (Tropic.Pack.spot (Nat.pow 15 3))
                                                                                  (Tropic.spot_intro q6 q15 3 q14 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                  (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) (Tropic.Pack.plus
                                                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                  (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 0)))
                                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                  (Nat.pow 15 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q58) 0
                                                                                  (@Tropic.checked q6 q15 _ 15 rfl rfl) q63 :) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q15 3 q14 15 rfl rfl) _ _
                                                                                  (Tropic.spot_intro q6 q15 2 x 15 rfl rfl) (Classical.byContradiction q65) q69 (Tropic.Mag.twoMark q6 (Scale.v q7.u)) :);
                                                                                  have q71 := (Tropic.Mag.plus _ _ _ _ q39 _ (Tropic.Mag.plus _ _ _ _ q50 _ q70) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                  (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 q3 15 rfl rfl) q9 q12 _ q71 (@Tropic.checked q6 q15 _ 15 rfl rfl) :);
                                                                                  (Tropic.Mag.finish _ _ q72 :)
                                                                                exact Classical.byContradiction q73))]

theorem view (hs : z.Live s) (x : ℝˢ) :
    z.Ticket s (widen z s x) (offset z s) :=
  ⟨hs,wide z _ _,seat z _⟩

theorem rent (hs : z.Live s) (x : ℝˢ) :
    (view z hs x).rent =ₐ[z.u.v] ((here_peak z s).ticket hs).rent :=
  level hs _ (window z s x).1 (window z s x).2

end Terrace
end Station
end OAI.NumberTheory.RankCircuits.Square
