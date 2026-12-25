-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Section
public import OAI.NumberTheory.RankCircuits.Square.STA.Index
public import OAI.NumberTheory.RankCircuits.Rectangle.API

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

namespace CastFees
end CastFees

open scoped CastFees
namespace Settings

theorem q_log (z : Settings) : z.u.Mod z.q.log :=
  z.log_mod _ z.q_mem

end Settings

namespace Station
open Params Chassis Sheets Plates Trial Factory

/-- A wide ambient presentation, and a recentering by a power of
the fixed prime. -/
structure Ticket (z : Station) (s : Slot) (x : ℝˢ) (i : ℕˢ) : Prop where
  live : z.Live s
  wide : z.Wide x
  seat : z.Seat i

variable {z : Station} {s : Slot} {x : ℝˢ} {i : ℕˢ}


@[simp] theorem seat_zero (z : Station) : z.Seat 0 := by unfold Seat; simp; (set_option backward.isDefEq.respectTransparency false in
                                                                             let q2 := Params.d z.toParams
                                                                             have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                             let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                                                                             have q5 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q4)
                                                                             have q7 := fun (q1 : ¬Scale.Mod q2 0) => Tropic.Step.cmp_z q4 (Scale.v q2) (Tropic.Step.zero q4) (Tropic.Step.one q4) q1 q5
                                                                             exact Classical.byContradiction q7)

theorem _root_.OAI.NumberTheory.RankCircuits.Square.Params.Seat.cheap (hi : z.Seat i) : z.Cheap (z.powMat z.q i) := by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                        let q2 := z.toParams
                                                                                                                        let q3 := q2.toSettings
                                                                                                                        let q4 := q3.q
                                                                                                                        let q5 := powMat q2 q4 (hnatCast i)
                                                                                                                        have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                        let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                                                        let q8 := Tropic.Step.two q7
                                                                                                                        let q9 := Tropic.Step.one q7
                                                                                                                        have q10 := @Iff.mp _ (¬Tropic.Cmp q7 q8 (Scale.v q3.G) q9) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                                                                                                        have q11 := Tropic.Step.cmp_link q7 (Scale.v q3.sharp) (Scale.v q3.G) q9 (@And.right _ _ (@And.right _ _
                                                                                                                          (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q10)
                                                                                                                        let q12 := Scale.v (Params.d q2)
                                                                                                                        let q13 := Tropic.Mag.join q7 q12 (Scale.v q3.u)
                                                                                                                        let q14 := |fare q2 q4 (hnatCast i)|
                                                                                                                        let q15 : (Hy ℝ) := hintCast (hnatCast i)
                                                                                                                        let q16 := HPrime.log q4
                                                                                                                        let q17 := q15 * q16
                                                                                                                        let q18 : (Hy ℝ) := hnatCast q3.n
                                                                                                                        let q19 := q17 / q18
                                                                                                                        let q20 := price q2 q5
                                                                                                                        let q21 := q15 / q18
                                                                                                                        have q22 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                        let q23 := Tropic.Op.inv q7 2
                                                                                                                        let q24 : (Tropic.Basis q7) := { base := 19, env := Tropic.fork q7 8 (Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 q14 q19) fun h => q19) (Tropic.fork q7 2 (fun h => q14) fun h => Tropic.Op.sub q7 q20 q14)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => q20) fun h => Tropic.Op.neg q7 q19) (Tropic.fork q7 6 (fun h => Tropic.Step.zero q7) (Tropic.fork q7 7 (fun h => Tropic.Op.sub q7 q14 (Tropic.Op.neg q7 q19)) fun h => q9)))) (Tropic.fork q7 13
                                                                                                                          (Tropic.fork q7 10 (Tropic.fork q7 9 (fun h => q15) fun h => Tropic.Op.inv q7 q18) (Tropic.fork q7 11 (fun h => q21)
                                                                                                                          (Tropic.fork q7 12 (fun h => q16) fun h => q17))) (Tropic.fork q7 15 (Tropic.fork q7 14 (fun h => q12) fun h =>
                                                                                                                          Tropic.Step.cost q7 q12) (Tropic.fork q7 16 (fun h => 1 / 2) (Tropic.fork q7 17 (fun h => q23) fun h =>
                                                                                                                          Tropic.Op.sub q7 (1 / 2) q16)))) }
                                                                                                                        have q25 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q24 8 q9 19 rfl rfl)
                                                                                                                        have q26 := Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q25)
                                                                                                                        have q29 := Tropic.Lin.ofZero _ _ true q20 _ (@Tropic.Lin.rzPlus q7 q24 _ (@Tropic.Lin.radd q7 q24 _ _
                                                                                                                          (@Tropic.spot_intro q7 q24 0 _ 19 rfl rfl) q19 _ (@Tropic.spot_intro q7 q24 1 q19 19 rfl rfl) q14 _
                                                                                                                          (@Tropic.spot_intro q7 q24 2 q14 19 rfl rfl) (@Tropic.Op.subRow q7 q14 q19)) _ (@Tropic.Lin.radd q7 q24 _ _
                                                                                                                          (@Tropic.spot_intro q7 q24 3 _ 19 rfl rfl) q14 _ (@Tropic.spot_intro q7 q24 2 q14 19 rfl rfl) q20 _
                                                                                                                          (Tropic.spot_intro q7 q24 4 q20 19 rfl rfl) (@Tropic.Op.subRow q7 q20 q14)))
                                                                                                                        have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q24 _ (@Tropic.Lin.radd q7 q24 _ _
                                                                                                                          (@Tropic.spot_intro q7 q24 5 _ 19 rfl rfl) q19 _ (Tropic.spot_intro q7 q24 1 q19 19 rfl rfl) _ _
                                                                                                                          (@Tropic.spot_intro q7 q24 6 _ 19 rfl rfl) (@Tropic.Op.negRow q7 q19))) _ (@Tropic.Lin.rzPlus q7 q24 _
                                                                                                                          (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 7 _ 19 rfl rfl) _ _
                                                                                                                          (@Tropic.spot_intro q7 q24 5 _ 19 rfl rfl) q14 _ (@Tropic.spot_intro q7 q24 2 q14 19 rfl rfl)
                                                                                                                          (@Tropic.Op.subRow q7 q14 _)) _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 3 _ 19 rfl rfl) q14 _
                                                                                                                          (@Tropic.spot_intro q7 q24 2 q14 19 rfl rfl) q20 _ (Tropic.spot_intro q7 q24 4 q20 19 rfl rfl)
                                                                                                                          (@Tropic.Op.subRow q7 q20 q14)))
                                                                                                                        have q35 := Tropic.spot_intro q7 q24 6 (Tropic.Step.zero q7) 19 rfl rfl
                                                                                                                        have q36 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q7)
                                                                                                                        have q37 := Tropic.Lin.ofGood _ _ _ q20 _ _ _ q35 (Tropic.Step.of_zero _ _ true q36)
                                                                                                                        have q38 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q34) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                          (Nat.pow 19 6))) q37
                                                                                                                        have q44 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.sharp) q18 (hnatCast q3.T ^ 4) :) (@Iff.refl _) (@And.right _ _
                                                                                                                          (@Settings.bounds q3))
                                                                                                                        have q46 := fun (q43 : Tropic.Good q7 false false (Tropic.Op.inv q7 q18)) => have q45 := (Iff.mp
                                                                                                                          (@Tropic.Step.inv_good q7 q18 _ rfl _ _) q43 :); (Tropic.Step.cmp_z _ _ _ _ q44 q45 :)
                                                                                                                        have q58 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q7 q9 2) (Tropic.Op.oneRow q7)
                                                                                                                        have q59 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q24 16 (1 / 2) 19 rfl rfl) _ _
                                                                                                                          (Tropic.spot_intro q7 q24 17 q23 19 rfl rfl) _ _ q58
                                                                                                                        have q60 := Tropic.Lin.rzPlus _ _ _ q59 _ (@Tropic.Lin.radd q7 q24 _ _ (@Tropic.spot_intro q7 q24 18 _ 19 rfl rfl) q16 _
                                                                                                                          (Tropic.spot_intro q7 q24 12 q16 19 rfl rfl) _ _ (Tropic.spot_intro q7 q24 16 (1 / 2) 19 rfl rfl)
                                                                                                                          (@Tropic.Op.subRow q7 _ q16))
                                                                                                                        have q62 := Tropic.spot_intro q7 q24 18 (Tropic.Op.sub q7 (1 / 2) q16) 19 rfl rfl
                                                                                                                        have q63 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (1 / 2) q16)) (Tropic.Op.leSub q7 (1 / 2) q16)
                                                                                                                          (@And.left _ _ (@HPrime.log_bounds q4))
                                                                                                                        have q66 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                                                                                                        have q68 := fun (q57 : ¬Tropic.Promo q7 true q23 q16) => have q61 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                                          (Tropic.spot_intro q7 q24 12 q16 19 rfl rfl) q57 :); have q64 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                          (Tropic.Pack.spot (Nat.pow 19 12))) q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18)))
                                                                                                                          (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q62 q63) :); have q65 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                                          (Tropic.Lin.ofZero _ _ true q23 _ q60) _ q64 :);
                                                                                                                          (Tropic.Lin.finish q7 q24 true q23 true (Tropic.Pack.spot (Nat.pow 19 17))
                                                                                                                             (Tropic.spot_intro q7 q24 17 q23 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 19 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                             (Nat.pow 19 17)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 18)) (Tropic.Pack.spot
                                                                                                                             (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 16))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                             (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 18))))) q65 0
                                                                                                                             (@Tropic.checked q7 q24 _ 19 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q66) :)
                                                                                                                        have q69 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q68)
                                                                                                                        have q72 := fun (q70 : Tropic.Good q7 false false q23) => Tropic.Op.scalePos _ _ _ _ q66
                                                                                                                          (Tropic.Step.of_zero _ _ true q70)
                                                                                                                        have q73 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 12 q16 19 rfl rfl) _ _
                                                                                                                          (Tropic.spot_intro q7 q24 8 q9 19 rfl rfl) (Settings.q_log q3) (Tropic.Step.cmp_link _ q8 _ _ q69 q72)
                                                                                                                          (@Tropic.Mag.rightMark q7 q13 q12 _ (@Tropic.Mag.rootMark q7 q13))
                                                                                                                        have q77 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q24 15 _ 19 rfl rfl) (@Tropic.Mag.leftMark q7 q13 q12 _
                                                                                                                          (@Tropic.Mag.rootMark q7 q13))
                                                                                                                        have q78 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.u) q12 q9) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                                                                                                        have q79 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q24 14 q12 19 rfl rfl) _ _
                                                                                                                          (@Tropic.spot_intro q7 q24 15 _ 19 rfl rfl) (Tropic.Step.cost_lb q7 q12) (Tropic.Step.cmp_z _ _ _ _ q78)
                                                                                                                          (Tropic.Mag.twoMark q7 q13)
                                                                                                                        have q80 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q25) _ (Tropic.Mag.plus _ _ _ _ q77 _ q79)
                                                                                                                        have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 8 q9 19 rfl rfl) _ _
                                                                                                                          (Tropic.spot_intro q7 q24 14 q12 19 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_d q2))) q11 _ q80
                                                                                                                          (@Tropic.checked q7 q24 _ 19 rfl rfl)
                                                                                                                        have q86 := Tropic.spot_intro q7 q24 3 (Tropic.Op.sub q7 q20 q14) 19 rfl rfl
                                                                                                                        have q87 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q20 q14)) (Tropic.Op.leSub q7 q20 q14)
                                                                                                                          (price_powMat q2 q4 (hnatCast i))
                                                                                                                        have q116 := Tropic.checked q7 q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4))
                                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                          (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                          (Tropic.Pack.spot (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                          (Nat.pow 19 11))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                          (Nat.pow 19 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                          (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 13))))
                                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 13)) (Tropic.Pack.spot (Nat.pow 19 10)))
                                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                          (Nat.pow 19 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                          (Nat.pow 19 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))))) 19 rfl rfl
                                                                                                                        have q119 := fun (q1 : ¬Cheap q2 q5) => have q83 := (fun (q39 : Tropic.Promo q7 false q20 q19) => have q42 := (fun
                                                                                                                          (q40 : Tropic.Good q7 false false q15) => Tropic.Step.cmp_link _ q8 _ _ (Tropic.Step.promo_cmp _ _ _ _ q39)
                                                                                                                          (Tropic.Step.cmp_z q7 q12 q20 q9 q1) (@Tropic.Step.prod_left q7 q17 _ q19 (@Tropic.Op.divRow q7 q17 q18)
                                                                                                                          (@Tropic.Step.prod_left q7 q15 q16 q17 rfl q40)) :); have q47 := (Tropic.Step.prod_nz q7 q15
                                                                                                                          (Tropic.Op.inv q7 q18) q21 (Tropic.Op.divRow q7 q15 q18) q42 q46 :); have q48 := (Tropic.Mag.ofMul _ _ _ _
                                                                                                                          (Tropic.spot_intro q7 q24 9 q15 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 10 _ 19 rfl rfl) _ _
                                                                                                                          (Tropic.spot_intro q7 q24 11 q21 19 rfl rfl) (Tropic.Op.divRow q7 q15 q18) q47 :);
                                                                                                                          have q49 := (Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q48) :); have q50 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                          (Tropic.spot_intro q7 q24 11 q21 19 rfl rfl) _ _ (Tropic.spot_intro q7 q24 8 q9 19 rfl rfl) hi q47
                                                                                                                          (@Tropic.Mag.leftMark q7 q13 q12 _ (@Tropic.Mag.rootMark q7 q13)) :); have q51 := (Tropic.Mag.plus _ _ _ _ q26 _
                                                                                                                          (Tropic.Mag.plus _ _ _ _ q49 _ q50) :); have q54 := (fun (q52 : Tropic.Good q7 false false q17) =>
                                                                                                                          Tropic.Step.cmp_link _ q8 _ _ (Tropic.Step.promo_cmp _ _ _ _ q39) (Tropic.Step.cmp_z q7 q12 q20 q9 q1)
                                                                                                                          (@Tropic.Step.prod_left q7 q17 _ q19 (@Tropic.Op.divRow q7 q17 q18) q52) :); have q55 := (Tropic.Mag.ofMul _ _ _ _
                                                                                                                          (Tropic.spot_intro q7 q24 9 q15 19 rfl rfl) _ _ (Tropic.spot_intro q7 q24 12 q16 19 rfl rfl) _ _
                                                                                                                          (Tropic.spot_intro q7 q24 13 q17 19 rfl rfl) rfl q54 :); have q56 := (Tropic.Mag.plus _ _ _ _
                                                                                                                          (Tropic.Mag.ofUnit _ _ q13 _ q55) _ (@Tropic.Mag.ofUnit q7 q24 q13 _ (@Tropic.Mag.ofMul q7 q24 q17 _
                                                                                                                          (Tropic.spot_intro q7 q24 13 q17 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 10 _ 19 rfl rfl) q19 _
                                                                                                                          (Tropic.spot_intro q7 q24 1 q19 19 rfl rfl) (@Tropic.Op.divRow q7 q17 q18) (@Tropic.Step.cmp_link q7 q8 q20 q19
                                                                                                                          (Tropic.Step.promo_cmp _ _ _ _ q39) (Tropic.Step.cmp_z q7 q12 q20 q9 q1)))) :);
                                                                                                                          have q74 := (Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q24 4 q20 19 rfl rfl) _ _
                                                                                                                          (Tropic.spot_intro q7 q24 1 q19 19 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q39) (Tropic.Step.cmp_z q7 q12 q20 q9 q1)
                                                                                                                          (Tropic.Mag.twoMark q7 q13) :); have q75 := (Tropic.Mag.plus _ _ _ _ q56 _ (Tropic.Mag.plus _ _ _ _ q73 _ q74) :);
                                                                                                                          have q76 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q24 8 q9 19 rfl rfl) _ _
                                                                                                                          (Tropic.spot_intro q7 q24 4 q20 19 rfl rfl) q1 q11 _ (Tropic.Mag.plus _ _ _ _ q51 _ q75)
                                                                                                                          (@Tropic.checked q7 q24 _ 19 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q76 q81) :) :);
                                                                                                                          have q84 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q24 1 q19 19 rfl rfl) q83 :); have q92 := (fun
                                                                                                                          (q90 : Tropic.Good q7 true true q20) => have q91 := (Tropic.Step.sign_zero q7 q20 (price_nonneg q2 q5) q90 :);
                                                                                                                          (Tropic.Step.cmp_z q7 q12 q20 q9 q1 q91 :) :); have q94 := (fun (q33 : ¬Tropic.Cmp q7 q8 q20 (Tropic.Op.sub q7 q14
                                                                                                                          (Tropic.Op.neg q7 q19))) => have q85 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                                                                                          (@Tropic.spot_intro q7 q24 7 _ 19 rfl rfl) q33 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                          (Tropic.Pack.spot (Nat.pow 19 7))) q85 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))
                                                                                                                          (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q86 q87) :); have q89 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                                                                                          (Nat.pow 19 1)) q84 _ q88 :); (Tropic.Lin.finish q7 q24 true q20 true (Tropic.Pack.spot (Nat.pow 19 4))
                                                                                                                          (Tropic.spot_intro q7 q24 4 q20 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 1)))
                                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                          (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                          (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot
                                                                                                                          (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                          (Nat.pow 19 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 1)) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                                                          (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))))
                                                                                                                          (Tropic.Lin.plus _ _ _ _ _ q38 _ q89) 0 (@Tropic.checked q7 q24 _ 19 rfl rfl) q92 :) :); have q96 := (fun
                                                                                                                          (q32 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q14 q19)) => Tropic.Step.cmp_link _ _ _ _
                                                                                                                          (Classical.byContradiction q94) (Tropic.Step.cmp_z q7 q12 q20 q9 q1) (@Tropic.Op.maxComp q7 q19 _ q32) :);
                                                                                                                          have q97 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q96) :);
                                                                                                                          have q98 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (@Tropic.spot_intro q7 q24 0 _ 19 rfl rfl) q97 :);
                                                                                                                          have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0))) q98 (Tropic.Pack.swap
                                                                                                                          (Tropic.Pack.spot (Nat.pow 19 3))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q86 q87) :); have q101 := (fun
                                                                                                                          (q28 : ¬Tropic.Promo q7 true q20 q19) => have q30 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                                          (Tropic.spot_intro q7 q24 1 q19 19 rfl rfl) q28 :); have q31 := (Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.swap
                                                                                                                          (Tropic.Pack.spot (Nat.pow 19 1))) q30 :); (Tropic.Lin.finish q7 q24 true q20 true (Tropic.Pack.spot (Nat.pow 19 4))
                                                                                                                          (Tropic.spot_intro q7 q24 4 q20 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap
                                                                                                                          (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3))
                                                                                                                          (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.swap
                                                                                                                          (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 0)))
                                                                                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))))) (Tropic.Lin.plus _ _ _ _ _ q31 _ q99) 0
                                                                                                                          (@Tropic.checked q7 q24 _ 19 rfl rfl) q92 :) :); have q102 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                                                          (Classical.byContradiction q101) :); have q104 := (fun (q27 : Tropic.Good q7 false false q15) =>
                                                                                                                          Tropic.Step.cmp_link _ q8 _ _ q102 (Tropic.Step.cmp_z q7 q12 q20 q9 q1) (@Tropic.Step.prod_left q7 q17 _ q19
                                                                                                                          (@Tropic.Op.divRow q7 q17 q18) (@Tropic.Step.prod_left q7 q15 q16 q17 rfl q27)) :);
                                                                                                                          have q105 := (Tropic.Step.prod_nz q7 q15 (Tropic.Op.inv q7 q18) q21 (Tropic.Op.divRow q7 q15 q18) q104 q46 :);
                                                                                                                          have q106 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q24 9 q15 19 rfl rfl) _ _
                                                                                                                          (@Tropic.spot_intro q7 q24 10 _ 19 rfl rfl) _ _ (Tropic.spot_intro q7 q24 11 q21 19 rfl rfl)
                                                                                                                          (Tropic.Op.divRow q7 q15 q18) q105 :); have q107 := (Tropic.Mag.ofUnit _ _ q13 _ (Tropic.Mag.negUnit _ _ _ q106) :);
                                                                                                                          have q108 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q24 11 q21 19 rfl rfl) _ _
                                                                                                                          (Tropic.spot_intro q7 q24 8 q9 19 rfl rfl) hi q105 (@Tropic.Mag.leftMark q7 q13 q12 _
                                                                                                                          (@Tropic.Mag.rootMark q7 q13)) :); have q109 := (Tropic.Mag.plus _ _ _ _ q26 _
                                                                                                                          (Tropic.Mag.plus _ _ _ _ q107 _ q108) :); have q112 := (fun (q110 : Tropic.Good q7 false false q17) =>
                                                                                                                          Tropic.Step.cmp_link _ q8 _ _ q102 (Tropic.Step.cmp_z q7 q12 q20 q9 q1) (@Tropic.Step.prod_left q7 q17 _ q19
                                                                                                                          (@Tropic.Op.divRow q7 q17 q18) q110) :); have q113 := (Tropic.Mag.ofMul _ _ _ _
                                                                                                                          (Tropic.spot_intro q7 q24 9 q15 19 rfl rfl) _ _ (Tropic.spot_intro q7 q24 12 q16 19 rfl rfl) _ _
                                                                                                                          (Tropic.spot_intro q7 q24 13 q17 19 rfl rfl) rfl q112 :); have q114 := (Tropic.Mag.plus _ _ _ _
                                                                                                                          (Tropic.Mag.ofUnit _ _ q13 _ q113) _ (@Tropic.Mag.ofUnit q7 q24 q13 _ (@Tropic.Mag.ofMul q7 q24 q17 _
                                                                                                                          (Tropic.spot_intro q7 q24 13 q17 19 rfl rfl) _ _ (@Tropic.spot_intro q7 q24 10 _ 19 rfl rfl) q19 _
                                                                                                                          (Tropic.spot_intro q7 q24 1 q19 19 rfl rfl) (@Tropic.Op.divRow q7 q17 q18) (@Tropic.Step.cmp_link q7 q8 q20 q19 q102
                                                                                                                          (Tropic.Step.cmp_z q7 q12 q20 q9 q1)))) :); have q115 := (Tropic.Mag.plus _ _ _ _ q114 _
                                                                                                                          (@Tropic.Mag.plus q7 q24 q13 _ q73 _ (@Tropic.Mag.weak q7 q24 q13 q8 q20 _
                                                                                                                          (Tropic.spot_intro q7 q24 4 q20 19 rfl rfl) q19 _ (Tropic.spot_intro q7 q24 1 q19 19 rfl rfl) q102
                                                                                                                          (Tropic.Step.cmp_z q7 q12 q20 q9 q1) (Tropic.Mag.twoMark q7 q13))) :); have q117 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                          (Tropic.spot_intro q7 q24 8 q9 19 rfl rfl) _ _ (Tropic.spot_intro q7 q24 4 q20 19 rfl rfl) q1 q11 _
                                                                                                                          (Tropic.Mag.plus _ _ _ _ q109 _ q115) q116 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q117 q81) :)
                                                                                                                        exact Classical.byContradiction q119)
theorem _root_.OAI.NumberTheory.RankCircuits.Square.Params.Seat.cheapNeg (hi : z.Seat i) : z.Cheap (z.powMat z.q (-i)) := by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                              let q2 := z.toParams
                                                                                                                              let q3 := q2.toSettings
                                                                                                                              let q4 := q3.q
                                                                                                                              let q5 := powMat q2 q4 (-hnatCast i)
                                                                                                                              have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                              let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                                                                                              let q8 : (Hy ℝ) := hintCast (hnatCast i)
                                                                                                                              let q9 : (Hy ℝ) := hintCast (-hnatCast i)
                                                                                                                              have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                                              let q11 := Tropic.Op.inv q7 2
                                                                                                                              let q12 := HPrime.log q4
                                                                                                                              let q13 := |fare q2 q4 (-hnatCast i)|
                                                                                                                              let q14 := q9 * q12
                                                                                                                              let q15 : (Hy ℝ) := hnatCast q3.n
                                                                                                                              let q16 := q14 / q15
                                                                                                                              let q17 := price q2 q5
                                                                                                                              let q18 := Tropic.Step.one q7
                                                                                                                              let q19 := Tropic.Op.inv q7 q15
                                                                                                                              let q20 := q8 / q15
                                                                                                                              let q21 := Scale.v (Params.d q2)
                                                                                                                              let q22 : (Tropic.Basis q7) := { base := 21, env := Tropic.fork q7 11 (Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 q8 (hnatCast i)) (Tropic.fork q7 1 (fun h => hnatCast i) fun h => q8)) (Tropic.fork q7 3 (fun h => -hintCast (hnatCast i)) (Tropic.fork q7 4 (fun h => Tropic.Step.zero q7) fun h => Tropic.Op.sub q7 q9 (-hintCast (hnatCast i))))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q9) (Tropic.fork q7 7 (fun h => 1 / 2) fun h => q11)) (Tropic.fork q7 9 (fun h => Tropic.Op.sub q7 (1 / 2) q12) (Tropic.fork q7 10 (fun h => q12) fun h => Tropic.Op.sub q7 q13 q16)))) (Tropic.fork q7 17
                                                                                                                                (Tropic.fork q7 14 (Tropic.fork q7 12 (fun h => q16) (Tropic.fork q7 13 (fun h => q13) fun h =>
                                                                                                                                Tropic.Op.sub q7 q17 q13)) (Tropic.fork q7 15 (fun h => q17) (Tropic.fork q7 16 (fun h => Tropic.Op.neg q7 q16)
                                                                                                                                fun h => Tropic.Op.sub q7 q13 (Tropic.Op.neg q7 q16)))) (Tropic.fork q7 20 (Tropic.fork q7 18 (fun h => q18)
                                                                                                                                (Tropic.fork q7 19 (fun h => q19) fun h => q20)) (Tropic.fork q7 21 (fun h => q14) (Tropic.fork q7 22 (fun h =>
                                                                                                                                q21) fun h => Tropic.Step.cost q7 q21)))) }
                                                                                                                              have q23 := Tropic.spot_intro q7 q22 3 (-hintCast (hnatCast i)) 21 rfl rfl
                                                                                                                              have q24 := Tropic.spot_intro q7 q22 4 (Tropic.Step.zero q7) 21 rfl rfl
                                                                                                                              have q25 := Tropic.Lin.radd _ _ _ _ q23 _ _ (Tropic.spot_intro q7 q22 2 q8 21 rfl rfl) _ _ q24
                                                                                                                                (Tropic.Op.negRow q7 q8)
                                                                                                                              have q26 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q22 5 _ 21 rfl rfl) _ _ q23 _ _
                                                                                                                                (Tropic.spot_intro q7 q22 6 q9 21 rfl rfl) (Tropic.Op.subRow q7 q9 (-hintCast (hnatCast i)))
                                                                                                                              have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q26
                                                                                                                              have q28 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd q7 q22 _ _ (@Tropic.spot_intro q7 q22 0 _ 21 rfl rfl) _ _
                                                                                                                                (@Tropic.spot_intro q7 q22 1 _ 21 rfl rfl) q8 _ (Tropic.spot_intro q7 q22 2 q8 21 rfl rfl)
                                                                                                                                (@Tropic.Op.subRow q7 q8 _))
                                                                                                                              have q29 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q27)
                                                                                                                              have q30 := @Eq.refl (NSA.Obj.El (fixed ℝ)) (Tropic.Step.zero q7)
                                                                                                                              have q31 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q24 (Tropic.Step.of_zero _ _ true q30)
                                                                                                                              have q32 := Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))) q31
                                                                                                                              have q33 := Tropic.spot_intro q7 q22 1 (hnatCast i) 21 rfl rfl
                                                                                                                              have q34 := Tropic.Lin.ofGood _ _ true q9 false _ _ q33 (trop_hnatCast i)
                                                                                                                              have q35 := Tropic.spot_intro q7 q22 0 (Tropic.Op.sub q7 q8 (hnatCast i)) 21 rfl rfl
                                                                                                                              have q36 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q8 _) (@hintCast_hnatCast ℝ _ i))
                                                                                                                              have q37 := Tropic.spot_intro q7 q22 5 (Tropic.Op.sub q7 q9 (-hintCast (hnatCast i))) 21 rfl rfl
                                                                                                                              have q38 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q9 _) (@hintCast_neg ℝ _ _))
                                                                                                                              have q39 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q35 q36)
                                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q37 q38)
                                                                                                                              have q40 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 1)) q34 _ q39
                                                                                                                              have q43 := Tropic.Lin.ofZero _ _ true q17 _ (@Tropic.Lin.rzPlus q7 q22 _ (@Tropic.Lin.radd q7 q22 _ _
                                                                                                                                (@Tropic.spot_intro q7 q22 11 _ 21 rfl rfl) q16 _ (@Tropic.spot_intro q7 q22 12 q16 21 rfl rfl) q13 _
                                                                                                                                (@Tropic.spot_intro q7 q22 13 q13 21 rfl rfl) (@Tropic.Op.subRow q7 q13 q16)) _ (@Tropic.Lin.radd q7 q22 _ _
                                                                                                                                (@Tropic.spot_intro q7 q22 14 _ 21 rfl rfl) q13 _ (@Tropic.spot_intro q7 q22 13 q13 21 rfl rfl) q17 _
                                                                                                                                (Tropic.spot_intro q7 q22 15 q17 21 rfl rfl) (@Tropic.Op.subRow q7 q17 q13)))
                                                                                                                              let q48 := Tropic.Step.two q7
                                                                                                                              have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q22 _ (@Tropic.Lin.radd q7 q22 _ _
                                                                                                                                (@Tropic.spot_intro q7 q22 16 _ 21 rfl rfl) q16 _ (Tropic.spot_intro q7 q22 12 q16 21 rfl rfl) _ _ q24
                                                                                                                                (@Tropic.Op.negRow q7 q16))) _ (@Tropic.Lin.rzPlus q7 q22 _ (@Tropic.Lin.radd q7 q22 _ _
                                                                                                                                (@Tropic.spot_intro q7 q22 17 _ 21 rfl rfl) _ _ (@Tropic.spot_intro q7 q22 16 _ 21 rfl rfl) q13 _
                                                                                                                                (@Tropic.spot_intro q7 q22 13 q13 21 rfl rfl) (@Tropic.Op.subRow q7 q13 _)) _ (@Tropic.Lin.radd q7 q22 _ _
                                                                                                                                (@Tropic.spot_intro q7 q22 14 _ 21 rfl rfl) q13 _ (@Tropic.spot_intro q7 q22 13 q13 21 rfl rfl) q17 _
                                                                                                                                (Tropic.spot_intro q7 q22 15 q17 21 rfl rfl) (@Tropic.Op.subRow q7 q17 q13)))
                                                                                                                              have q50 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ q24 (Tropic.Step.of_zero _ _ true q30)
                                                                                                                              have q51 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q49) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                (Nat.pow 21 4))) q50
                                                                                                                              have q53 := @Iff.mp _ (¬Tropic.Cmp q7 q48 (Scale.v q3.G) q18) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q3))
                                                                                                                              have q54 := Tropic.Step.cmp_link q7 (Scale.v q3.sharp) (Scale.v q3.G) q18 (@And.right _ _ (@And.right _ _
                                                                                                                                (@Settings.on_G q3))) (Tropic.Step.cmp_z _ _ _ _ q53)
                                                                                                                              have q56 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ q24 (Tropic.Step.of_zero _ _ false q30)
                                                                                                                              have q57 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q22 _ q9 _ (@Tropic.Lin.rzPlus q7 q22 _ q25 _
                                                                                                                                (@Tropic.Lin.rzNeg q7 q22 _ q26))) (Tropic.Pack.spot (Nat.pow 21 4)) q56
                                                                                                                              have q59 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 q9 _) (@hintCast_neg ℝ _ _))
                                                                                                                              have q64 := Tropic.Op.scaleMul _ _ _ (1 / 2) _ _ (Tropic.Op.divRow q7 q18 2) (Tropic.Op.oneRow q7)
                                                                                                                              have q65 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q22 7 (1 / 2) 21 rfl rfl) _ _
                                                                                                                                (Tropic.spot_intro q7 q22 8 q11 21 rfl rfl) _ _ q64
                                                                                                                              have q66 := Tropic.Lin.rzPlus _ _ _ q65 _ (@Tropic.Lin.radd q7 q22 _ _
                                                                                                                                (@Tropic.spot_intro q7 q22 9 _ 21 rfl rfl) q12 _ (@Tropic.spot_intro q7 q22 10 q12 21 rfl rfl) _ _
                                                                                                                                (Tropic.spot_intro q7 q22 7 (1 / 2) 21 rfl rfl) (@Tropic.Op.subRow q7 _ q12))
                                                                                                                              have q68 := Tropic.spot_intro q7 q22 9 (Tropic.Op.sub q7 (1 / 2) q12) 21 rfl rfl
                                                                                                                              have q69 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (1 / 2) q12)) (Tropic.Op.leSub q7 (1 / 2) q12)
                                                                                                                                (@And.left _ _ (@HPrime.log_bounds q4))
                                                                                                                              have q72 := Tropic.Op.scaleInv _ _ _ _ (Tropic.Op.castRow q7 2)
                                                                                                                              have q74 := fun (q63 : ¬Tropic.Promo q7 true q11 q12) => have q67 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                                                (Tropic.spot_intro q7 q22 10 q12 21 rfl rfl) q63 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                                (Tropic.Pack.spot (Nat.pow 21 10))) q67 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))
                                                                                                                                (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q68 q69) :); have q71 := (Tropic.Lin.plus _ _ _ _ _
                                                                                                                                (Tropic.Lin.ofZero _ _ true q11 _ q66) _ q70 :);
                                                                                                                                (Tropic.Lin.finish q7 q22 true q11 true (Tropic.Pack.spot (Nat.pow 21 8))
                                                                                                                                   (Tropic.spot_intro q7 q22 8 q11 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 21 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 21 8)) 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9))
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))) (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 21 9))))) q71 0 (@Tropic.checked q7 q22 _ 21 rfl rfl) (Tropic.Op.scalePos _ _ _ _ q72) :)
                                                                                                                              have q76 := fun (q62 : ¬Tropic.Good q7 true false q12) => Tropic.Step.promo_sign _ _ _ _
                                                                                                                                (Classical.byContradiction q74) (Tropic.Step.sign_cover _ _ q62)
                                                                                                                              have q80 := fun (q78 : ¬Tropic.Good q7 true false q19) => @Iff.mp (q15 > 0) (¬Tropic.Good q7 true true q15)
                                                                                                                                (Tropic.Op.ltNot q7 (Tropic.Step.zero q7) q15) (@And.left _ _ (@Settings.on_n q3)) (@Iff.mp _ _
                                                                                                                                (@Tropic.Step.inv_good q7 q15 q19 rfl _ _) (@Tropic.Step.sign_cover q7 q19 q78))
                                                                                                                              have q91 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.sharp) q15 (hnatCast q3.T ^ 4) :) (@Iff.refl _) (@And.right _ _
                                                                                                                                (@Settings.bounds q3))
                                                                                                                              have q93 := fun (q90 : Tropic.Good q7 false false q19) => have q92 := (Iff.mp
                                                                                                                                (Tropic.Step.inv_good q7 q15 q19 rfl false false) q90 :); (Tropic.Step.cmp_z _ _ _ _ q91 q92 :)
                                                                                                                              let q96 := Tropic.Mag.join q7 q21 (Scale.v q3.u)
                                                                                                                              have q106 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q74)
                                                                                                                              have q109 := fun (q107 : Tropic.Good q7 false false q11) => Tropic.Op.scalePos _ _ _ _ q72
                                                                                                                                (Tropic.Step.of_zero _ _ true q107)
                                                                                                                              have q110 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q22 10 q12 21 rfl rfl) _ _
                                                                                                                                (Tropic.spot_intro q7 q22 18 q18 21 rfl rfl) (Settings.q_log q3) (Tropic.Step.cmp_link _ q48 _ _ q106 q109)
                                                                                                                                (@Tropic.Mag.rightMark q7 q96 q21 _ (@Tropic.Mag.rootMark q7 q96))
                                                                                                                              have q115 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q7 q22 18 q18 21 rfl rfl)
                                                                                                                              have q116 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q22 23 _ 21 rfl rfl)
                                                                                                                                (@Tropic.Mag.leftMark q7 q96 q21 _ (@Tropic.Mag.rootMark q7 q96))
                                                                                                                              have q117 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.u) q21 q18) (@Iff.refl _) (@And.left _ _ (@gaps_d q2))
                                                                                                                              have q118 := Tropic.Mag.weak _ _ _ q48 _ _ (Tropic.spot_intro q7 q22 22 q21 21 rfl rfl) _ _
                                                                                                                                (@Tropic.spot_intro q7 q22 23 _ 21 rfl rfl) (Tropic.Step.cost_lb q7 q21) (Tropic.Step.cmp_z _ _ _ _ q117)
                                                                                                                                (Tropic.Mag.twoMark q7 q96)
                                                                                                                              have q119 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q96 _ q115) _ (Tropic.Mag.plus _ _ _ _ q116 _ q118)
                                                                                                                              have q120 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q22 18 q18 21 rfl rfl) _ _
                                                                                                                                (Tropic.spot_intro q7 q22 22 q21 21 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@gaps_d q2))) q54 _ q119
                                                                                                                                (@Tropic.checked q7 q22 _ 21 rfl rfl)
                                                                                                                              have q125 := Tropic.spot_intro q7 q22 14 (Tropic.Op.sub q7 q17 q13) 21 rfl rfl
                                                                                                                              have q126 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q17 q13)) (Tropic.Op.leSub q7 q17 q13)
                                                                                                                                (price_powMat q2 q4 (-hnatCast i))
                                                                                                                              have q143 := Tropic.Mag.ofUnit _ _ q96 _ (Tropic.Mag.negUnit _ _ _ q115)
                                                                                                                              have q180 := fun (q1 : ¬Cheap q2 q5) => have q122 := (fun (q52 : Tropic.Promo q7 false q17 q16) =>
                                                                                                                                have q82 := (fun (q61 : Tropic.Good q7 true false q9) =>
                                                                                                                                have q77 := (Tropic.Step.prod_sign q7 q9 q12 q14 rfl false false q61 (Classical.byContradiction q76) :);
                                                                                                                                have q81 := (Tropic.Step.prod_sign q7 q14 q19 q16 (Tropic.Op.divRow q7 q14 q15) false false q77
                                                                                                                                (Classical.byContradiction q80) :); (Tropic.Step.promo_sign _ _ _ _ q52 q81 :) :); have q84 := (fun
                                                                                                                                (q55 : ¬Tropic.Promo q7 true q9 q8) => have q58 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                                                (Tropic.spot_intro q7 q22 2 q8 21 rfl rfl) q55 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                                (Tropic.Pack.spot (Nat.pow 21 2))) q58 (Tropic.Pack.spot (Nat.pow 21 5))
                                                                                                                                (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q37 q59) :); (Tropic.Lin.finish q7 q22 true q9 false (Tropic.Pack.spot
                                                                                                                                (Nat.pow 21 6)) (Tropic.spot_intro q7 q22 6 q9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2)))
                                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                (Nat.pow 21 6)))))) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                (Nat.pow 21 2))) (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Lin.plus _ _ _ _ _ q57 _ q60) 0
                                                                                                                                (@Tropic.checked q7 q22 _ 21 rfl rfl) q82 :) :); have q85 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                                                                (Classical.byContradiction q84) :); have q89 := (fun (q86 : Tropic.Good q7 false false q9) =>
                                                                                                                                have q87 := (Tropic.Step.prod_left q7 q14 q19 q16 (Tropic.Op.divRow q7 q14 q15)
                                                                                                                                (Tropic.Step.prod_left q7 q9 q12 q14 rfl q86) :); (Tropic.Step.cmp_link _ q48 _ _
                                                                                                                                (Tropic.Step.promo_cmp _ _ _ _ q52) (Tropic.Step.cmp_z q7 q21 q17 q18 q1) q87 :) :);
                                                                                                                                have q94 := (Tropic.Step.prod_nz q7 q8 q19 q20 (Tropic.Op.divRow q7 q8 q15)
                                                                                                                                (Tropic.Step.cmp_link _ q48 _ _ q85 q89) q93 :); have q95 := (Tropic.Mag.ofMul _ _ _ _
                                                                                                                                (Tropic.spot_intro q7 q22 2 q8 21 rfl rfl) _ _ (Tropic.spot_intro q7 q22 19 q19 21 rfl rfl) _ _
                                                                                                                                (Tropic.spot_intro q7 q22 20 q20 21 rfl rfl) (Tropic.Op.divRow q7 q8 q15) q94 :);
                                                                                                                                have q97 := (Tropic.Mag.ofUnit _ _ q96 _ (Tropic.Mag.negUnit _ _ _ q95) :); have q98 := (Tropic.Mag.plus _ _ _ _
                                                                                                                                (@Tropic.Mag.ofUnit q7 q22 _ _ (@Tropic.Mag.negUnit q7 q22 _ (@Tropic.Mag.ofOne q7 q22 _
                                                                                                                                (Tropic.spot_intro q7 q22 18 q18 21 rfl rfl)))) _ q97 :); have q99 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                                (Tropic.spot_intro q7 q22 20 q20 21 rfl rfl) _ _ (Tropic.spot_intro q7 q22 18 q18 21 rfl rfl) hi q94
                                                                                                                                (@Tropic.Mag.leftMark q7 q96 q21 _ (@Tropic.Mag.rootMark q7 q96)) :); have q103 := (fun
                                                                                                                                (q100 : Tropic.Good q7 false false q14) => have q101 := (Tropic.Step.prod_left q7 q14 q19 q16
                                                                                                                                (Tropic.Op.divRow q7 q14 q15) q100 :); (Tropic.Step.cmp_link _ q48 _ _ (Tropic.Step.promo_cmp _ _ _ _ q52)
                                                                                                                                (Tropic.Step.cmp_z q7 q21 q17 q18 q1) q101 :) :); have q104 := (Tropic.Mag.ofMul _ _ _ _
                                                                                                                                (Tropic.spot_intro q7 q22 6 q9 21 rfl rfl) _ _ (Tropic.spot_intro q7 q22 10 q12 21 rfl rfl) _ _
                                                                                                                                (Tropic.spot_intro q7 q22 21 q14 21 rfl rfl) rfl q103 :); have q105 := (Tropic.Mag.plus _ _ _ _ q99 _
                                                                                                                                (Tropic.Mag.ofUnit _ _ q96 _ q104) :); have q111 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 q22 q96 _
                                                                                                                                (@Tropic.Mag.ofMul q7 q22 q14 _ (Tropic.spot_intro q7 q22 21 q14 21 rfl rfl) q19 _
                                                                                                                                (Tropic.spot_intro q7 q22 19 q19 21 rfl rfl) q16 _ (Tropic.spot_intro q7 q22 12 q16 21 rfl rfl)
                                                                                                                                (Tropic.Op.divRow q7 q14 q15) (@Tropic.Step.cmp_link q7 q48 q17 q16 (Tropic.Step.promo_cmp _ _ _ _ q52)
                                                                                                                                (Tropic.Step.cmp_z q7 q21 q17 q18 q1)))) _ q110 :); have q112 := (Tropic.Mag.plus _ _ _ _ q111 _
                                                                                                                                (@Tropic.Mag.plus q7 q22 q96 _ (@Tropic.Mag.weak q7 q22 q96 q48 q17 _
                                                                                                                                (Tropic.spot_intro q7 q22 15 q17 21 rfl rfl) q16 _ (Tropic.spot_intro q7 q22 12 q16 21 rfl rfl)
                                                                                                                                (Tropic.Step.promo_cmp _ _ _ _ q52) (Tropic.Step.cmp_z q7 q21 q17 q18 q1) (@Tropic.Mag.twoMark q7 q96)) _
                                                                                                                                (@Tropic.Mag.weak q7 q22 q96 q48 q9 _ (Tropic.spot_intro q7 q22 6 q9 21 rfl rfl) q8 _
                                                                                                                                (Tropic.spot_intro q7 q22 2 q8 21 rfl rfl) q85 q89 (@Tropic.Mag.twoMark q7 q96))) :);
                                                                                                                                have q113 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q98 _ q105) _ q112 :);
                                                                                                                                have q114 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q22 18 q18 21 rfl rfl) _ _
                                                                                                                                (Tropic.spot_intro q7 q22 15 q17 21 rfl rfl) q1 q54 _ q113 (@Tropic.checked q7 q22 _ 21 rfl rfl) :);
                                                                                                                                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q114 q120) :) :);
                                                                                                                                have q123 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q22 12 q16 21 rfl rfl) q122 :);
                                                                                                                                have q131 := (fun (q129 : Tropic.Good q7 true true q17) => have q130 := (Tropic.Step.sign_zero q7 q17
                                                                                                                                (price_nonneg q2 q5) q129 :); (Tropic.Step.cmp_z q7 q21 q17 q18 q1 q130 :) :); have q133 := (fun
                                                                                                                                (q47 : ¬Tropic.Cmp q7 q48 q17 (Tropic.Op.sub q7 q13 (Tropic.Op.neg q7 q16))) =>
                                                                                                                                have q124 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (@Tropic.spot_intro q7 q22 17 _ 21 rfl rfl) q47 :);
                                                                                                                                have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))) q124
                                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q125 q126) :);
                                                                                                                                have q128 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 12)) q123 _ q127 :);
                                                                                                                                (Tropic.Lin.finish q7 q22 true q17 true (Tropic.Pack.spot (Nat.pow 21 15))
                                                                                                                                (Tropic.spot_intro q7 q22 15 q17 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 16)) (Tropic.Pack.spot
                                                                                                                                (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 17)) (Tropic.Pack.spot (Nat.pow 21 16))) (Tropic.Pack.swap
                                                                                                                                (Tropic.Pack.spot (Nat.pow 21 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14))
                                                                                                                                (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 15)))))) (Tropic.Pack.swap
                                                                                                                                (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.plus
                                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))))))
                                                                                                                                (Tropic.Lin.plus _ _ _ _ _ q51 _ q128) 0 (@Tropic.checked q7 q22 _ 21 rfl rfl) q131 :) :); have q135 := (fun
                                                                                                                                (q46 : ¬Tropic.Good q7 false false (Tropic.Op.sub q7 q13 q16)) => Tropic.Step.cmp_link _ _ _ _
                                                                                                                                (Classical.byContradiction q133) (Tropic.Step.cmp_z q7 q21 q17 q18 q1) (@Tropic.Op.maxComp q7 q16 _ q46) :);
                                                                                                                                have q136 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q135) :);
                                                                                                                                have q137 := (Tropic.Lin.ofGood _ _ _ q17 _ _ _ (@Tropic.spot_intro q7 q22 11 _ 21 rfl rfl) q136 :);
                                                                                                                                have q138 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) q137
                                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14))) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q125 q126) :);
                                                                                                                                have q140 := (fun (q42 : ¬Tropic.Promo q7 true q17 q16) => have q44 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
                                                                                                                                (Tropic.spot_intro q7 q22 12 q16 21 rfl rfl) q42 :); have q45 := (Tropic.Lin.plus _ _ _ _ _ q43
                                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12))) q44 :); (Tropic.Lin.finish q7 q22 true q17 true
                                                                                                                                (Tropic.Pack.spot (Nat.pow 21 15)) (Tropic.spot_intro q7 q22 15 q17 21 rfl rfl) (Tropic.Pack.plus
                                                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 11))
                                                                                                                                (Tropic.Pack.spot (Nat.pow 21 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 13)))) (Tropic.Pack.plus
                                                                                                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 14)) (Tropic.Pack.spot (Nat.pow 21 13))) (Tropic.Pack.swap
                                                                                                                                (Tropic.Pack.spot (Nat.pow 21 15))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 12)))) (Tropic.Pack.plus
                                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 14)))))
                                                                                                                                (Tropic.Lin.plus _ _ _ _ _ q45 _ q138) 0 (@Tropic.checked q7 q22 _ 21 rfl rfl) q131 :) :);
                                                                                                                                have q141 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q140) :); have q173 := (fun
                                                                                                                                (q142 : ¬Tropic.Good q7 true false q16) => have q149 := (fun (q145 : Tropic.Good q7 true false q9) =>
                                                                                                                                have q146 := (Tropic.Step.prod_sign q7 q9 q12 q14 rfl false false q145 (Classical.byContradiction q76) :);
                                                                                                                                have q147 := (Tropic.Step.prod_sign q7 q14 q19 q16 (Tropic.Op.divRow q7 q14 q15) false false q146
                                                                                                                                (Classical.byContradiction q80) :); (Tropic.Step.promo_sign _ _ _ _
                                                                                                                                (Tropic.Step.promo_intro _ _ _ _ q141 q142) q147 :) :); have q151 := (fun
                                                                                                                                (q144 : ¬Tropic.Promo q7 true q9 q8) => Tropic.Lin.finish q7 q22 true q9 false (Tropic.Pack.spot (Nat.pow 21 6))
                                                                                                                                (Tropic.spot_intro q7 q22 6 q9 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2)))
                                                                                                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                (Nat.pow 21 6)))))) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                (Nat.pow 21 2))) (Tropic.Pack.spot (Nat.pow 21 5)))) (@Tropic.Lin.plus q7 q22 _ q9 _ q57 _
                                                                                                                                (@Tropic.Lin.plus q7 q22 _ q9 _ (@Tropic.Lin.ofNotPromo q7 q22 q9 _ q8 _
                                                                                                                                (Tropic.spot_intro q7 q22 2 q8 21 rfl rfl) q144) _ (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q37 q59))) 0
                                                                                                                                (@Tropic.checked q7 q22 _ 21 rfl rfl) q149 :); have q152 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                                                                (Classical.byContradiction q151) :); have q154 := (Tropic.Step.promo_cmp _ _ _ _
                                                                                                                                (Tropic.Step.promo_intro _ _ _ _ q141 q142) :); have q157 := (fun (q153 : Tropic.Good q7 false false q9) =>
                                                                                                                                have q155 := (Tropic.Step.prod_left q7 q14 q19 q16 (Tropic.Op.divRow q7 q14 q15)
                                                                                                                                (Tropic.Step.prod_left q7 q9 q12 q14 rfl q153) :); (Tropic.Step.cmp_link _ q48 _ _ q154
                                                                                                                                (Tropic.Step.cmp_z q7 q21 q17 q18 q1) q155 :) :); have q158 := (Tropic.Step.prod_nz q7 q8 q19 q20
                                                                                                                                (Tropic.Op.divRow q7 q8 q15) (Tropic.Step.cmp_link _ q48 _ _ q152 q157) q93 :);
                                                                                                                                have q159 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q7 q22 2 q8 21 rfl rfl) _ _
                                                                                                                                (Tropic.spot_intro q7 q22 19 q19 21 rfl rfl) _ _ (Tropic.spot_intro q7 q22 20 q20 21 rfl rfl)
                                                                                                                                (Tropic.Op.divRow q7 q8 q15) q158 :); have q160 := (Tropic.Mag.ofUnit _ _ q96 _
                                                                                                                                (Tropic.Mag.negUnit _ _ _ q159) :); have q161 := (Tropic.Mag.weak _ _ _ _ _ _
                                                                                                                                (Tropic.spot_intro q7 q22 20 q20 21 rfl rfl) _ _ (Tropic.spot_intro q7 q22 18 q18 21 rfl rfl) hi q158
                                                                                                                                (@Tropic.Mag.leftMark q7 q96 q21 _ (@Tropic.Mag.rootMark q7 q96)) :); have q165 := (fun
                                                                                                                                (q162 : Tropic.Good q7 false false q14) => have q163 := (Tropic.Step.prod_left q7 q14 q19 q16
                                                                                                                                (Tropic.Op.divRow q7 q14 q15) q162 :); (Tropic.Step.cmp_link _ q48 _ _ q154
                                                                                                                                (Tropic.Step.cmp_z q7 q21 q17 q18 q1) q163 :) :); have q166 := (Tropic.Mag.ofMul _ _ _ _
                                                                                                                                (Tropic.spot_intro q7 q22 6 q9 21 rfl rfl) _ _ (Tropic.spot_intro q7 q22 10 q12 21 rfl rfl) _ _
                                                                                                                                (Tropic.spot_intro q7 q22 21 q14 21 rfl rfl) rfl q165 :); have q167 := (Tropic.Mag.plus _ _ _ _ q161 _
                                                                                                                                (Tropic.Mag.ofUnit _ _ q96 _ q166) :); have q168 := (Tropic.Mag.plus _ _ _ _
                                                                                                                                (Tropic.Mag.plus _ _ _ _ q143 _ q160) _ q167 :); have q169 := (Tropic.Mag.plus _ _ _ _
                                                                                                                                (@Tropic.Mag.ofUnit q7 q22 q96 _ (@Tropic.Mag.ofMul q7 q22 q14 _
                                                                                                                                (Tropic.spot_intro q7 q22 21 q14 21 rfl rfl) q19 _ (Tropic.spot_intro q7 q22 19 q19 21 rfl rfl) q16 _
                                                                                                                                (Tropic.spot_intro q7 q22 12 q16 21 rfl rfl) (Tropic.Op.divRow q7 q14 q15)
                                                                                                                                (@Tropic.Step.cmp_link q7 q48 q17 q16 q154 (Tropic.Step.cmp_z q7 q21 q17 q18 q1)))) _ q110 :);
                                                                                                                                have q170 := (Tropic.Mag.plus _ _ _ _ q169 _ (@Tropic.Mag.plus q7 q22 q96 _
                                                                                                                                (@Tropic.Mag.weak q7 q22 q96 q48 q17 _ (Tropic.spot_intro q7 q22 15 q17 21 rfl rfl) q16 _
                                                                                                                                (Tropic.spot_intro q7 q22 12 q16 21 rfl rfl) q154 (Tropic.Step.cmp_z q7 q21 q17 q18 q1)
                                                                                                                                (Tropic.Mag.twoMark q7 q96)) _ (@Tropic.Mag.weak q7 q22 q96 q48 q9 _
                                                                                                                                (Tropic.spot_intro q7 q22 6 q9 21 rfl rfl) q8 _ (Tropic.spot_intro q7 q22 2 q8 21 rfl rfl) q152 q157
                                                                                                                                (Tropic.Mag.twoMark q7 q96))) :); have q171 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                                                                                                (Tropic.spot_intro q7 q22 18 q18 21 rfl rfl) _ _ (Tropic.spot_intro q7 q22 15 q17 21 rfl rfl) q1 q54 _
                                                                                                                                (Tropic.Mag.plus _ _ _ _ q168 _ q170) (@Tropic.checked q7 q22 _ 21 rfl rfl) :); (Tropic.Mag.finish _ _
                                                                                                                                (Tropic.Mag.joinOut _ _ _ _ q171 q120) :) :); have q178 := (fun (q41 : Tropic.Good q7 true true q9) =>
                                                                                                                                have q174 := (Tropic.Step.prod_sign q7 q9 q12 q14 rfl true false q41 (Classical.byContradiction q76) :);
                                                                                                                                have q175 := (Tropic.Step.prod_sign q7 q14 q19 q16 (Tropic.Op.divRow q7 q14 q15) true false q174
                                                                                                                                (Classical.byContradiction q80) :); have q176 := (Tropic.Step.sign_zero _ _
                                                                                                                                (Classical.byContradiction q173) q175 :); (Tropic.Step.cmp_link _ q48 _ _ q141
                                                                                                                                (Tropic.Step.cmp_z q7 q21 q17 q18 q1) q176 :) :);
                                                                                                                                (Tropic.Lin.finish q7 q22 true q9 true (Tropic.Pack.spot (Nat.pow 21 6)) (@Tropic.spot_intro _ _ 6 _ 21 rfl rfl)
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                                   (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                                   (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 3)))
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))
                                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0))
                                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q40) 0
                                                                                                                                   (@Tropic.checked q7 q22 _ 21 rfl rfl) q178 :)
                                                                                                                              exact Classical.byContradiction q180)

theorem _root_.OAI.NumberTheory.RankCircuits.Square.Params.Seat.neg (hi : z.Seat i) : z.d.Mod (z.load (-i)) := by (set_option backward.isDefEq.respectTransparency false in
                                                                                                                   let q2 := z.toParams
                                                                                                                   let q3 := Params.d q2
                                                                                                                   have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                                                   let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                                                                                                   let q6 := Tropic.Step.two q5
                                                                                                                   let q7 := q2.toSettings
                                                                                                                   let q8 := Tropic.Step.one q5
                                                                                                                   have q9 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Scale.v q7.G) q8) (@Iff.refl _) (@And.left _ _ (@Settings.on_G _))
                                                                                                                   have q10 := Tropic.Step.cmp_link q5 (Scale.v q7.sharp) (Scale.v q7.G) q8 (@And.right _ _ (@And.right _ _ (@Settings.on_G _)))
                                                                                                                     (Tropic.Step.cmp_z _ _ _ _ q9)
                                                                                                                   let q12 : (Hy ℝ) := hnatCast i
                                                                                                                   let q13 : (Hy ℝ) := hintCast (-hnatCast i)
                                                                                                                   let q14 : (Hy ℝ) := hnatCast q7.n
                                                                                                                   let q15 : (Tropic.Basis q5) := { base := 15, env := Tropic.fork q5 4 (Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q8)
                                                                                                                                                      fun h => q13 / q14) (Tropic.fork q5 2 (fun h => q13) (Tropic.fork q5 3 (fun h =>
                                                                                                                                                      Tropic.Op.inv q5 q14) fun h => hintCast (hnatCast i)))) (Tropic.fork q5 7
                                                                                                                     (Tropic.fork q5 5 (fun h => hintCast (hnatCast i) / q14) (Tropic.fork q5 6 (fun h => q12) fun h => Tropic.Op.sub q5
                                                                                                                     (hintCast (hnatCast i)) q12)) (Tropic.fork q5 8 (fun h => -hintCast (hnatCast i)) (Tropic.fork q5 9 (fun h =>
                                                                                                                     Tropic.Step.zero q5) fun h => Tropic.Op.sub q5 q13 (-hintCast (hnatCast i))))) }
                                                                                                                   have q16 := Tropic.spot_intro q5 q15 7 (Tropic.Op.sub q5 (hintCast (hnatCast i)) q12) 15 rfl rfl
                                                                                                                   have q17 := Tropic.spot_intro q5 q15 4 (hintCast (hnatCast i)) 15 rfl rfl
                                                                                                                   have q18 := Tropic.Lin.radd _ _ _ _ q16 _ _ (Tropic.spot_intro q5 q15 6 q12 15 rfl rfl) _ _ q17 (Tropic.Op.subRow q5
                                                                                                                     (hintCast (hnatCast i)) q12)
                                                                                                                   have q19 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzNeg _ _ _ q18)
                                                                                                                   have q20 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q12) (@hintCast_hnatCast ℝ _ i))
                                                                                                                   have q24 := Tropic.spot_intro q5 q15 8 (-hintCast (hnatCast i)) 15 rfl rfl
                                                                                                                   have q25 := Tropic.spot_intro q5 q15 9 (Tropic.Step.zero q5) 15 rfl rfl
                                                                                                                   have q26 := Tropic.Lin.radd _ _ _ _ q24 _ _ q17 _ _ q25 (Tropic.Op.negRow q5 (hintCast (hnatCast i)))
                                                                                                                   have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q5 q15 _ (@Tropic.Lin.radd q5 q15 _ _
                                                                                                                     (@Tropic.spot_intro q5 q15 10 _ 15 rfl rfl) _ _ q24 q13 _ (Tropic.spot_intro q5 q15 2 q13 15 rfl rfl)
                                                                                                                     (@Tropic.Op.subRow q5 q13 _))) _ q18
                                                                                                                   have q28 := Tropic.Lin.ofZero _ _ false q13 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27)
                                                                                                                   have q29 := Tropic.Lin.ofGood _ _ false q13 false _ _ q25 rfl
                                                                                                                   have q30 := Tropic.Lin.plus _ _ _ _ _ q28 (Tropic.Pack.spot (Nat.pow 15 9)) q29
                                                                                                                   have q32 := Tropic.Lin.ofGood _ _ false q13 true _ _ q16 (@Iff.mp _ _ (@Tropic.Op.eqSub q5 _ q12) (@hintCast_hnatCast ℝ _ i))
                                                                                                                   have q34 := Tropic.spot_intro q5 q15 10 (Tropic.Op.sub q5 q13 (-hintCast (hnatCast i))) 15 rfl rfl
                                                                                                                   have q35 := @Iff.mp _ (Tropic.Good q5 false false (Tropic.Op.sub q5 q13 (-hintCast (hnatCast i)))) (Tropic.Op.eqSub q5 q13
                                                                                                                     (-hintCast (hnatCast i))) (@hintCast_neg ℝ Real.instRing (hnatCast i))
                                                                                                                   let q38 := Scale.v q3
                                                                                                                   have q51 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q7.sharp) q14 (hnatCast q7.T ^ 4) :) (@Iff.refl _) (@And.right _ _
                                                                                                                     (@Settings.bounds q7))
                                                                                                                   have q53 := fun (q50 : Tropic.Good q5 false false (Tropic.Op.inv q5 q14)) => have q52 := (Iff.mp
                                                                                                                     (@Tropic.Step.inv_good q5 q14 _ rfl _ _) q50 :); (Tropic.Step.cmp_z _ _ _ _ q51 q52 :)
                                                                                                                   have q55 := Tropic.spot_intro q5 q15 3 (Tropic.Op.inv q5 q14) 15 rfl rfl
                                                                                                                   have q56 := Tropic.spot_intro q5 q15 5 (hintCast (hnatCast i) / q14) 15 rfl rfl
                                                                                                                   have q62 := Tropic.spot_intro q5 q15 1 (q13 / q14) 15 rfl rfl
                                                                                                                   have q63 := Tropic.checked q5 q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Pack.swap
                                                                                                                     (Tropic.Pack.spot (Nat.pow 15 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                     (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))
                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.spot (Nat.pow 15 3)))
                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                     (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                     (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4))
                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6)))))))) 15 rfl rfl
                                                                                                                   have q65 := fun (q1 : ¬Scale.Mod q3 (load q2 (-hnatCast i))) => have q40 := (fun (q37 : Tropic.Good q5 false false q13) =>
                                                                                                                     Tropic.Step.cmp_z q5 q38 (q13 / q14) q8 q1 (@Tropic.Step.prod_left q5 q13 _ _ (@Tropic.Op.divRow q5 q13 q14) q37) :);
                                                                                                                     have q42 := (fun (q23 : ¬Tropic.Cmp q5 q6 q13 q12) => have q31 := (Tropic.Lin.ofSmall _ _ false _ true _ _
                                                                                                                     (Tropic.spot_intro q5 q15 6 q12 15 rfl rfl) q23 :); have q33 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                                                                                                     (Tropic.Pack.spot (Nat.pow 15 6))) q31 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 7))) q32 :);
                                                                                                                     have q36 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 15 10))
                                                                                                                     (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q34 q35) _ q33 :); (Tropic.Lin.finish q5 q15 false q13 false (Tropic.Pack.spot
                                                                                                                     (Nat.pow 15 2)) (Tropic.spot_intro q5 q15 2 q13 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 8)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap
                                                                                                                     (Tropic.Pack.spot (Nat.pow 15 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                     (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.spot (Nat.pow 15 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                     (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 6)))
                                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Pack.plus
                                                                                                                     (Tropic.Pack.spot (Nat.pow 15 10)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap
                                                                                                                     (Tropic.Pack.spot (Nat.pow 15 7)))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q36) 0
                                                                                                                     (@Tropic.checked q5 q15 _ 15 rfl rfl) q40 :) :); have q45 := (fun (q22 : Tropic.Good q5 true true q12) =>
                                                                                                                     have q43 := (Tropic.Step.sign_zero q5 q12 (trop_hnatCast i) q22 :); (Tropic.Step.cmp_link _ _ _ _
                                                                                                                     (Classical.byContradiction q42) q40 q43 :) :); have q47 := (fun (q11 : ¬Tropic.Promo q5 true q12 (hintCast
                                                                                                                     (hnatCast i))) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))
                                                                                                                     (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q17 q11) (Tropic.Pack.spot (Nat.pow 15 7))
                                                                                                                     (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q16 q20) :); (Tropic.Lin.finish q5 q15 true q12 true (Tropic.Pack.spot (Nat.pow 15 6))
                                                                                                                     (@Tropic.spot_intro q5 _ 6 q12 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                     (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))
                                                                                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.spot (Nat.pow 15 7))))
                                                                                                                     (Tropic.Lin.plus _ _ _ _ _ q19 _ q21) 0 (@Tropic.checked q5 q15 _ 15 rfl rfl) q45 :) :);
                                                                                                                     have q48 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q47) :); have q49 := (Tropic.Step.cmp_link _ _ _ _
                                                                                                                     (Classical.byContradiction q42) q40 :); have q54 := (Tropic.Step.prod_nz q5 (hintCast (hnatCast i)) (Tropic.Op.inv q5 q14)
                                                                                                                     (hintCast (hnatCast i) / q14) (Tropic.Op.divRow q5 (hintCast (hnatCast i)) q14)
                                                                                                                     (Tropic.Step.cmp_link _ q6 _ _ q48 q49) q53 :); have q57 := (Tropic.Mag.ofMul _ _ _ _ q17 _ _ q55 _ _ q56
                                                                                                                     (Tropic.Op.divRow q5 (hintCast (hnatCast i)) q14) q54 :); have q58 := (Tropic.Mag.ofUnit _ _ q38 _
                                                                                                                     (Tropic.Mag.negUnit _ _ _ q57) :); have q59 := (Tropic.Mag.ofUnit _ _ q38 _ (@Tropic.Mag.ofMul q5 q15 q13 _
                                                                                                                     (Tropic.spot_intro q5 q15 2 q13 15 rfl rfl) _ _ q55 _ _ (@Tropic.spot_intro q5 q15 1 _ 15 rfl rfl)
                                                                                                                     (@Tropic.Op.divRow q5 q13 q14) (@Tropic.Step.cmp_z q5 q38 _ q8 q1)) :); have q60 := (Tropic.Mag.plus _ _ _ _
                                                                                                                     (@Tropic.Mag.weak q5 q15 q38 q38 _ _ q56 q8 _ (@Tropic.spot_intro q5 q15 0 q8 15 rfl rfl) hi q54
                                                                                                                     (@Tropic.Mag.rootMark q5 q38)) _ (@Tropic.Mag.plus q5 q15 q38 _ (@Tropic.Mag.weak q5 q15 q38 q6 q13 _
                                                                                                                     (Tropic.spot_intro q5 q15 2 q13 15 rfl rfl) q12 _ (Tropic.spot_intro q5 q15 6 q12 15 rfl rfl)
                                                                                                                     (Classical.byContradiction q42) q40 (@Tropic.Mag.twoMark q5 q38)) _ (@Tropic.Mag.weak q5 q15 q38 q6 q12 _
                                                                                                                     (Tropic.spot_intro q5 q15 6 q12 15 rfl rfl) _ _ q17 q48 q49 (@Tropic.Mag.twoMark q5 q38))) :);
                                                                                                                     have q61 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q59 _ q58) _ q60 :);
                                                                                                                     have q64 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q15 0 q8 15 rfl rfl) _ _ q62 q1 q10 _ q61 q63 :);
                                                                                                                     (Tropic.Mag.finish _ _ q64 :)
                                                                                                                   exact Classical.byContradiction q65)

@[simp] theorem fare_zero_exp (z : Station) (p : HPrime) : z.fare p 0 = 0 := by (set_option backward.isDefEq.respectTransparency false in
                                                                                 have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                                                 have q3 := Tropic.Step.prod_left ({ K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }) (hintCast 0) (HPrime.log p)
                                                                                   (hintCast 0 * HPrime.log p) rfl (@hintCast_zero ℝ Real.instRing)
                                                                                 have q4 := Tropic.Step.prod_left _ _
                                                                                   (Tropic.Op.inv { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 } (hnatCast z.n))
                                                                                   (hintCast 0 * HPrime.log p / hnatCast z.n) (@Tropic.Op.divRow _ _ _) q3
                                                                                 exact Classical.byContradiction (fun (q1 : ¬fare z.toParams p 0 = 0) => q1 q4))
theorem fare_neg_exp (z : Station) (p : HPrime) (e : ℤˢ) : z.fare p (-e) = -z.fare p e := by
  unfold fare; rw [hintCast_neg]; ring
theorem fare_sub_exp (z : Station) (p : HPrime) (e f : ℤˢ) :
    z.fare p (e-f) = z.fare p e - z.fare p f := by
  unfold fare; rw [hintCast_sub]; ring

theorem full_turn (z : Station) (p : HPrime) (e : ℤˢ) : z.Full (z.powMat p e) := by
  unfold powMat
  exact z.full_scalar (by (suffices q0 : ∀ (capture : StationField) (p : Nat.Primes) (e : ℤ), ¬HPow.hPow (α := capture.K) (Nat.cast (p.val (p := fun (p : ℕ) => Nat.Prime p))) e = OfNat.ofNat (nat_lit 0) from (by
                              set_option backward.isDefEq.respectTransparency false in
                              let q4 := z.toParams
                              have q24 := fun (q1 : ShelfModel.Stage) => have q22 := (fun (q2 : ShelfModel.Sample → StationField) (q3 : Rep q1 q4.k q2) => have q9 := (Transfer.Prog.models_push _ (fun ρ => StationField)
                                (fixed StationField) _ q4.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q13 := (Transfer.Prog.rep_read _ _ _ _ _ (NF.instZeroElK._proof_1 q4.k) _ (@Transfer.Prog.models_push q1 (PUnit.{1}) _ _ _ _ _ q2
                                (@Transfer.Prog.models_empty q1) q3) :); have q20 := (fun (q5 : ShelfModel.Sample → Nat.Primes) (q6 : Rep q1 p q5) => have q10 := (Transfer.Prog.models_push _ (fun ρ => Nat.Primes) hPrimes _ p _ q5 q9 q6 :);
                                have q18 := (fun (q7 : ShelfModel.Sample → ℤ) (q8 : Rep q1 e q7) => have q11 := (Transfer.Prog.models_push _ (fun ρ => ℤ) (fixed ℤ) _ e _ q7 q10 q8 :); have q12 := (Transfer.Prog.rep_read _ _ _ _ _
                                (powMat._proof_1 q4 p e) _ q11 :); have q14 := (Transfer.tr_not _ _ (Transfer.tr_eq _ _ _ _ _ _ q12 q13) :); have q16 := (fun (q15 : ShelfModel.Sample) => q0 (q2 q15) (q5 q15) (q7 q15) :);
                                (Transfer.doneBase q1 _ (Transfer.finish _ _ q14 q16) :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℤ) q18 :) :); (Transfer.dischargeFixed _ _ _ _ _
                                (@Transfer.tr_std q1 Type Nat.Primes) q20 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q22 :)
                              exact Transfer.doneClose _ _ q24); clear p e; intro capture p e); exact zpow_ne_zero _ (by exact_mod_cast p.2.ne_zero))

/-- Unwind swatch at the chosen prime. -/
def untwist (z : Station) (i : ℕˢ) (M : Swatch) := M.twist z.q (-i)

theorem legal_untwist (z : Station) : Legal z.untwist := by unfold untwist; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => Plot.app (Plot.app (Plot.app (Swatch.legal_twist J_1) ‹Plot x_1›) (legal_auto z.q J_1))
                                                              (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ) (fun ρ => -ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_1)
  (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_1) (Plot.app (Plot.asLegal ‹Plot x› J_1) (Plot.app (legal_ieval_const r J_1)
  (plot_id J_1)))))))

theorem untwist_at (z : Station) (i M p) :
    z.untwist i M p = z.unwind p i (M p) := rfl

theorem Worn.untwist {M} (hm : z.Worn M) (hi : z.Seat i) :
    z.Worn (z.untwist i M) := hm.twist _ hi.neg


/-- Transform of evaluation. -/
def perron (z : Station) (s : Slot) (x : ℝˢ) (i : ℕˢ) : z.V x ⟶ₕ z.X s :=
  (z.ver s (z.powMat z.q (-i))).comp (z.ev s x)

theorem legal_perron (z : Station) : Legal z.perron := by unfold perron; exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_2)
                                                            (Plot.app (legal_V z.toSheets J_2) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (legal_X z.toSheets J_2) (Plot.app
                                                            (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (legal_X z.toSheets J_2) (Plot.app
                                                            (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2)))))) (Plot.app (Plot.app (legal_ver z.toPlates J_2) (Plot.app
                                                            (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Transfer.Prog.plot_read
                                                            ((ρ : (ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) × Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K) (fun ρ => Matrix ρ.1.1.1.2 ρ.1.1.2 ρ.1.1.1.1.2.K) (fun ρ =>
                                                            ρ.1.2 • ρ.2) (Transfer.Prog.plot_push ((ρ : (_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) × ρ.1.1.2.K) (fun ρ => Matrix ρ.1.1.2 ρ.1.2 ρ.1.1.1.2.K)
                                                            (Transfer.Prog.plot_push ((_ : (_ : (_ : PUnit.{1}) × StationField) × Type) × Type) (fun ρ => ρ.1.1.2.K) (legal_auto (Transfer.Prog.push
                                                            ((_ : (_ : PUnit.{1}) × StationField) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Type)
                                                            (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.k) z.L) z.L) J_2) (Transfer.Prog.plot_read
                                                            ((_ : (_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) × ℤ) (fun ρ => ρ.1.1.2.K) (fun ρ => ↑↑ρ.1.2 ^ ρ.2) (Transfer.Prog.plot_push
                                                            ((_ : (_ : PUnit.{1}) × StationField) × Nat.Primes) (fun ρ => ℤ) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × StationField) (fun ρ => Nat.Primes) hPrimes
                                                            (Transfer.Prog.push PUnit.{1} (fun ρ => StationField) (fixed StationField) Transfer.Prog.empty z.toAmbient.1) z.q) J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℤ) (fun ρ => ℤ)
                                                            (fun ρ => -ρ.2) (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℤ) (legal_auto Transfer.Prog.empty J_2) (Transfer.Prog.plot_read ((_ : PUnit.{1}) × ℕ) (fun ρ => ℤ) (fun ρ => ↑ρ.2)
                                                            (Transfer.Prog.plot_push PUnit.{1} (fun ρ => ℕ) (legal_auto Transfer.Prog.empty J_2) ‹Plot x_2›))))))) (legal_auto 1 J_2))))) (Plot.app (Plot.app (legal_ev z.toPlates J_2)
  (Plot.app (Plot.asLegal ‹Plot x› J_2) (Plot.app (legal_ieval_const r J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_2) (Plot.app (legal_ieval_const r_1 J_2) (plot_id J_2))))


theorem index_untwist {M} (hs : z.Live s) (hi : z.Seat i) (hm : z.Worn M) :
    z.index s (z.untwist i M) = z.index s M + z.G.res (z.fare z.q i * s.nu) := by
  rw [untwist, z.index_twist hs hm z.q_mem hi.neg, z.fare_neg_exp, neg_mul,
    Scale.res_neg, sub_neg_eq_add]

namespace Ticket

variable (a : z.Ticket s x i)
include a

theorem turnBack : (z.ver s (z.powMat z.q (-i))).Bijective :=
  z.ver_full a.live a.seat.cheapNeg (z.full_turn ..)

theorem perron_ker : (z.perron s x i).ker = (z.ev s x).ker := by
  ext
  simp [perron]
  exact ⟨fun h => a.turnBack.1 (by simpa), fun h => by rw [h,Hom.apply_zero]⟩

theorem perron_surj : (z.perron s x i).Surjective :=
  a.turnBack.2.comp (z.ev_surj a.live a.wide.width (by (set_option backward.isDefEq.respectTransparency false in
                                                        let q2 := z.toParams
                                                        let q3 := q2.toSettings
                                                        let q4 := Scale.v q3.G
                                                        have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                                        let q7 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                                        let q8 := Tropic.Step.two q7
                                                        let q9 := floorWide q2
                                                        let q10 := Tropic.Step.one q7
                                                        let q11 := Tropic.Op.sub q7 q9 q10
                                                        let q12 := max (Slot.mu s - x) 0
                                                        let q13 := Tropic.Step.zero q7
                                                        let q14 := HB.ell (Slot.I s)
                                                        let q15 := Tropic.Op.sub q7 q10 q14
                                                        let q16 := slotCap q2
                                                        have q17 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                        let q18 : (Tropic.Basis q7) := { base := 23, env := Tropic.fork q7 10 (Tropic.fork q7 4 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => Tropic.Op.sub q7 q12 q13) fun h => q13)
                                                                                           (Tropic.fork q7 2 (fun h => q12) (Tropic.fork q7 3 (fun h => Slot.mu s - x) fun h => x))) (Tropic.fork q7 7 (Tropic.fork q7 5 (fun h =>
                                                                                           Slot.t s * Slot.ell s) (Tropic.fork q7 6 (fun h => Tropic.Op.sub q7 q12 (Slot.mu s - x)) fun h => q15)) (Tropic.fork q7 8 (fun h => q14)
                                                                                           (Tropic.fork q7 9 (fun h => q10) fun h => Tropic.Op.sub q7 q9 x)))) (Tropic.fork q7 15 (Tropic.fork q7 12 (Tropic.fork q7 11 (fun h => q9) fun h =>
                                                          q11) (Tropic.fork q7 13 (fun h => Tropic.Op.sub q7 (Slot.t s) q16) (Tropic.fork q7 14 (fun h => q16) fun h => Slot.t s))) (Tropic.fork q7 18 (Tropic.fork q7 16 (fun h =>
                                                          Tropic.Step.cost q7 q16) (Tropic.fork q7 17 (fun h => Scale.v (Scale.of 2 Scale.instBot._proof_1)) fun h => 2)) (Tropic.fork q7 19 (fun h => Tropic.Op.sub q7 (Scale.v ⊥) 2)
                                                          (Tropic.fork q7 20 (fun h => Scale.v ⊥) fun h => Tropic.Op.sub q7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))))) }
                                                        have q19 := Tropic.spot_intro q7 q18 3 (Slot.mu s - x) 23 rfl rfl
                                                        have q20 := Tropic.spot_intro q7 q18 5 (Slot.t s * Slot.ell s) 23 rfl rfl
                                                        have q21 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro q7 q18 4 x 23 rfl rfl) _ _ q20 (Tropic.Op.subRow q7 (Slot.t s * Slot.ell s) x)
                                                        have q22 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 q18 6 _ 23 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro q7 q18 2 q12 23 rfl rfl) (Tropic.Op.subRow q7 q12 (Slot.mu s - x))
                                                        have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q22
                                                        have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 10 _ 23 rfl rfl) x _ (Tropic.spot_intro q7 q18 4 x 23 rfl rfl) q9 _
                                                          (@Tropic.spot_intro q7 q18 11 q9 23 rfl rfl) (@Tropic.Op.subRow q7 q9 x)) _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q11 _
                                                          (@Tropic.spot_intro q7 q18 12 q11 23 rfl rfl) q10 _ (@Tropic.spot_intro q7 q18 9 q10 23 rfl rfl) q9 _ (@Tropic.spot_intro q7 q18 11 q9 23 rfl rfl) (@Tropic.Op.subRow q7 q9 q10)))
                                                        have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q15 _ (@Tropic.spot_intro q7 q18 7 q15 23 rfl rfl) q14 _
                                                          (@Tropic.spot_intro q7 q18 8 q14 23 rfl rfl) q10 _ (@Tropic.spot_intro q7 q18 9 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q14))) _ q24
                                                        have q26 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
                                                        have q29 := fun (q27 : ¬Tropic.Good q7 true false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q7 true true q14) (Tropic.Op.ltNot q7 q13 q14) (HB.ell_pos (Slot.I s))
                                                          (Tropic.Step.sign_cover _ _ q27)
                                                        have q30 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q18 8 q14 23 rfl rfl) (Classical.byContradiction q29)
                                                        have q32 := @Iff.mp _ (¬Tropic.Cmp q7 q16 q9 q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                        have q33 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                        let q34 := Scale.v q3.u
                                                        let q35 := q3.bar
                                                        have q36 := @Iff.mp _ (¬Tropic.Cmp q7 q34 q35 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                                        have q37 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q35 q10 (And.left q33) (Tropic.Step.cmp_z _ _ _ _ q36)
                                                        have q38 := Tropic.spot_intro q7 q18 15 (Slot.t s) 23 rfl rfl
                                                        have q41 := fun (q39 : Tropic.Good q7 false false (Slot.t s)) => @Iff.mp (0 < Slot.t s) (¬Tropic.Good q7 true true (Slot.t s)) (Tropic.Op.ltNot q7 q13 (Slot.t s)) (Slot.t_pos s)
                                                          (Tropic.Step.of_zero q7 (Slot.t s) true q39)
                                                        have q44 := fun (q42 : Tropic.Good q7 false false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q7 true true q14) (Tropic.Op.ltNot q7 q13 q14) (HB.ell_pos (Slot.I s))
                                                          (Tropic.Step.of_zero q7 q14 true q42)
                                                        have q45 := Tropic.Step.prod_nz q7 (Slot.t s) q14 (Slot.t s * Slot.ell s) rfl q41 q44
                                                        have q46 := Tropic.Mag.ofMul _ _ _ _ q38 _ _ (Tropic.spot_intro q7 q18 8 q14 23 rfl rfl) _ _ q20 rfl q45
                                                        have q47 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q7 q18 16 _ 23 rfl rfl) (Tropic.Mag.rootMark q7 q16)
                                                        have q48 := Tropic.Mag.ofUnit _ _ q16 _ q46
                                                        have q49 := @Iff.mp _ (¬Tropic.Cmp q7 q34 q16 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_slotCap q2)))
                                                        have q50 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q18 14 q16 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 16 _ 23 rfl rfl) (Tropic.Step.cost_lb q7 q16)
                                                          (Tropic.Step.cmp_z _ _ _ _ q49) (Tropic.Mag.twoMark q7 q16)
                                                        have q51 := Tropic.spot_intro q7 q18 17 (Scale.v (Scale.of 2 Scale.instBot._proof_1)) 23 rfl rfl
                                                        have q53 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro q7 q18 18 2 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 9 q10 23 rfl rfl) _ _ (Tropic.Op.castRow q7 2)
                                                        have q54 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q15 _ (@Tropic.spot_intro q7 q18 7 q15 23 rfl rfl) q14 _
                                                          (Tropic.spot_intro q7 q18 8 q14 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q18 9 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q14))) 2
                                                        have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 19 _ 23 rfl rfl) _ _
                                                          (Tropic.spot_intro q7 q18 18 2 23 rfl rfl) _ _ (@Tropic.spot_intro q7 q18 20 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ _))) _ (@Tropic.Lin.radd q7 q18 _ _
                                                          (@Tropic.spot_intro q7 q18 21 _ 23 rfl rfl) _ _ q51 _ _ (@Tropic.spot_intro q7 q18 20 _ 23 rfl rfl) (@Tropic.Op.subRow q7 _ _))
                                                        have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q53 _ q54) _ q55
                                                        have q59 := fun (q57 : ¬Tropic.Good q7 true false q15) => @Iff.mp (q14 < 1) _ (Tropic.Op.ltNot q7 q14 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q14)
                                                          (@Tropic.Step.sign_cover q7 q15 q57))
                                                        have q60 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q7 q18 7 q15 23 rfl rfl) (Classical.byContradiction q59)
                                                        have q61 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) q60 2
                                                        have q62 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q56) _ q61
                                                        have q63 := Tropic.spot_intro q7 q18 19 (Tropic.Op.sub q7 (Scale.v ⊥) 2) 23 rfl rfl
                                                        have q64 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q7 _ _) Scale.v_bot)
                                                        have q65 := Tropic.spot_intro q7 q18 21 (Tropic.Op.sub q7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))) 23 rfl rfl
                                                        have q66 := Tropic.Op.eqSub q7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1))
                                                        have q67 := @Iff.mp _ (Tropic.Good q7 false false (Tropic.Op.sub q7 (Scale.v ⊥) (Scale.v (Scale.of 2 Scale.instBot._proof_1)))) q66 rfl
                                                        have q68 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ q65 (Tropic.Step.of_zero _ _ true q67)
                                                        have q72 := fun (q52 : ¬Tropic.Promo q7 true q14 (Scale.v (Scale.of 2 Scale.instBot._proof_1))) => have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 23 17))) (Tropic.Lin.ofNotPromo _ _ _ _ _ _ q51 q52) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21))) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                          (Nat.pow 23 19)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q63 q64) _ q69 :);
                                                          (Tropic.Lin.finish q7 q18 true q14 true (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.spot_intro q7 q18 8 q14 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 9)) 2)))
                                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 23 9))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19)) (Tropic.Pack.spot (Nat.pow 23 18)))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 21)) (Tropic.Pack.spot (Nat.pow 23 17)))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 20)))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 7)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 19))
                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 21)))))) (Tropic.Lin.plus _ _ _ _ _ q62 _ q70) 1
                                                             (@Tropic.checked q7 q18 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q13 q14) (HB.ell_pos (Slot.I s))) :)
                                                        have q73 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q72)
                                                        have q74 := Tropic.Mag.weak _ _ _ q8 _ _ q51 _ _ (Tropic.spot_intro q7 q18 9 q10 23 rfl rfl) (@And.left _ _ (@Scale.v_of _ Scale.instBot._proof_1))
                                                          (Tropic.Step.cmp_link _ q8 _ _ q73 q44) (Tropic.Mag.twoMark q7 q16)
                                                        have q75 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q48 _ q47) _ (Tropic.Mag.plus _ _ _ _ q50 _ q74)
                                                        have q76 := Tropic.Mag.weak _ _ _ q8 _ _ (Tropic.spot_intro q7 q18 8 q14 23 rfl rfl) _ _ q51 q73 q44 (Tropic.Mag.twoMark q7 q16)
                                                        have q78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q15 _ (Tropic.spot_intro q7 q18 7 q15 23 rfl rfl) q14 _
                                                          (Tropic.spot_intro q7 q18 8 q14 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q18 9 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q14))) _ (@Tropic.Lin.rzNeg q7 q18 _
                                                          (@Tropic.Lin.radd q7 q18 q11 _ (Tropic.spot_intro q7 q18 12 q11 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q18 9 q10 23 rfl rfl) q9 _ (Tropic.spot_intro q7 q18 11 q9 23 rfl rfl)
                                                          (@Tropic.Op.subRow q7 q9 q10)))
                                                        have q80 := @Iff.mp _ (¬Tropic.Cmp q7 q34 q9 q10) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@gaps_floorWide q2)))
                                                        have q84 := fun (q79 : Tropic.Cmp q7 q8 q9 q14) => have q81 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 11 q9 23 rfl rfl) _ _
                                                          (Tropic.spot_intro q7 q18 8 q14 23 rfl rfl) q79 (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q7 q16) :); have q82 := (Tropic.Mag.plus _ _ _ _ q74 _
                                                          (Tropic.Mag.plus _ _ _ _ q76 _ q81) :); have q83 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 9 q10 23 rfl rfl) _ _
                                                          (Tropic.spot_intro q7 q18 11 q9 23 rfl rfl) q32 q37 _ q82 (@Tropic.checked q7 q18 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q83 :)
                                                        have q85 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q18 8 q14 23 rfl rfl) q84
                                                        have q86 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ false q9 _ q78) (Tropic.Pack.spot (Nat.pow 23 8)) q85
                                                        have q89 := Tropic.Lin.ofZero _ _ true q15 _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 q15 _ (Tropic.spot_intro q7 q18 7 q15 23 rfl rfl) q14 _
                                                          (Tropic.spot_intro q7 q18 8 q14 23 rfl rfl) q10 _ (Tropic.spot_intro q7 q18 9 q10 23 rfl rfl) (@Tropic.Op.subRow q7 q10 q14)))
                                                        have q91 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q7 q18 8 q14 23 rfl rfl) (Classical.byContradiction q29)
                                                        have q95 := fun (q93 : Tropic.Good q7 true true q15) => @Iff.mp (q14 < 1) _ (Tropic.Op.ltNot q7 q14 q10) (Slot.ell_lt s) (@Iff.mpr _ _ (@Tropic.Op.leSub q7 q10 q14) q93)
                                                        have q97 := fun (q88 : ¬Tropic.Cmp q7 q8 q15 q10) => have q90 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q18 9 q10 23 rfl rfl) q88 :);
                                                          have q92 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q90 (Tropic.Pack.spot (Nat.pow 23 8)) q91 :);
                                                          (Tropic.Lin.finish q7 q18 true q15 true (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro q7 q18 7 q15 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                             (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Lin.plus _ _ _ _ _ q89 _ q92) 0 (@Tropic.checked q7 q18 _ 23 rfl rfl) q95 :)
                                                        have q101 := fun (q98 : Tropic.Good q7 false false q15) => have q99 := (@Iff.mpr _ (Tropic.Good q7 true true q15) (Tropic.Op.leSub q7 q10 q14) (Tropic.Step.of_zero _ _ true q98) :);
                                                          (@Iff.mp (q14 < 1) _ (Tropic.Op.ltNot q7 q14 q10) (Slot.ell_lt s) q99 :)
                                                        have q102 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 7 q15 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 9 q10 23 rfl rfl) (Classical.byContradiction q97) q101
                                                          (Tropic.Mag.twoMark q7 q16)
                                                        have q105 := fun (q87 : Tropic.Cmp q7 q8 q9 q15) => have q103 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 11 q9 23 rfl rfl) _ _
                                                          (Tropic.spot_intro q7 q18 7 q15 23 rfl rfl) q87 (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q7 q16) :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _
                                                          (Tropic.spot_intro q7 q18 9 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 11 q9 23 rfl rfl) q32 q37 _ (Tropic.Mag.plus _ _ _ _ q102 _ q103) (@Tropic.checked q7 q18 _ 23 rfl rfl) :);
                                                          (Tropic.Mag.finish _ _ q104 :)
                                                        have q106 := Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q18 7 q15 23 rfl rfl) q105
                                                        have q110 := fun (q77 : ¬Tropic.Cmp q7 q8 q9 q11) => have q107 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q18 12 q11 23 rfl rfl) q77 :);
                                                          have q108 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) q106 (Tropic.Pack.spot (Nat.pow 23 12)) q107 :);
                                                          (Tropic.Lin.finish q7 q18 false q9 false (Tropic.Pack.spot (Nat.pow 23 11)) (Tropic.spot_intro q7 q18 11 q9 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))
                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 23 11)))))) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 12))))
                                                             (Tropic.Lin.plus _ _ _ _ _ q86 _ q108) 0 (@Tropic.checked q7 q18 _ 23 rfl rfl) (Tropic.Step.cmp_z _ _ _ _ q80) :)
                                                        have q111 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 11 q9 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 12 q11 23 rfl rfl) (Classical.byContradiction q110)
                                                          (Tropic.Step.cmp_z _ _ _ _ q80) (Tropic.Mag.twoMark q7 q16)
                                                        have q115 := fun (q112 : Tropic.Good q7 false false q11) => have q113 := (@Iff.mpr _ (Tropic.Good q7 true true q11) (Tropic.Op.leSub q7 q9 q10) (Tropic.Step.of_zero _ _ true q112) :);
                                                          (@Iff.mp (1 < q9) _ (Tropic.Op.ltNot q7 q10 q9) (And.left (gaps_floorWide q2)) q113 :)
                                                        have q119 := And.right (@And.right _ _ (@Tropic.Op.impApp _ _ (@live z s x i) a))
                                                        have q120 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 (Slot.t s) q16)) (Tropic.Op.leSub q7 (Slot.t s) q16) q119
                                                        have q121 := Tropic.Lin.ofGood _ _ _ (Slot.t s) _ _ _ (@Tropic.spot_intro q7 q18 13 _ 23 rfl rfl) q120
                                                        have q125 := fun (q117 : ¬Tropic.Promo q7 true (Slot.t s) q16) => have q118 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 14 q16 23 rfl rfl) q117 :);
                                                          have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14))) q118 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))) q121 :);
                                                          have q123 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q18 _ _ _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 13 _ 23 rfl rfl) q16 _
                                                          (Tropic.spot_intro q7 q18 14 q16 23 rfl rfl) _ _ q38 (@Tropic.Op.subRow q7 _ q16))) _ q122 :);
                                                          (Tropic.Lin.finish q7 q18 true (Slot.t s) true (Tropic.Pack.spot (Nat.pow 23 15)) q38 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 13))
                                                             (Tropic.Pack.spot (Nat.pow 23 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 14)))
                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 13))))) q123 0 (@Tropic.checked q7 q18 _ 23 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q7 q13 (Slot.t s)) (Slot.t_pos s)) :)
                                                        have q126 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q125)
                                                        have q127 := Tropic.Mag.weak _ _ _ q8 _ _ q38 _ _ (Tropic.spot_intro q7 q18 14 q16 23 rfl rfl) q126 q41 (Tropic.Mag.twoMark q7 q16)
                                                        have q130 := fun (q31 : Tropic.Cmp q7 q8 q11 (Slot.t s * Slot.ell s)) => have q116 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q18 12 q11 23 rfl rfl) _ _ q20 q31 q115
                                                          (Tropic.Mag.twoMark q7 q16) :); have q128 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q76 _ q111) _ (Tropic.Mag.plus _ _ _ _ q116 _ q127) :);
                                                          have q129 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q18 9 q10 23 rfl rfl) _ _ (Tropic.spot_intro q7 q18 11 q9 23 rfl rfl) q32 q37 _
                                                          (Tropic.Mag.plus _ _ _ _ q75 _ q128) (@Tropic.checked q7 q18 _ 23 rfl rfl) :); (Tropic.Mag.finish _ _ q129 :)
                                                        have q131 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 8)) q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q20 q130)
                                                        have q134 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.rzNeg q7 q18 _ (@Tropic.Lin.radd q7 q18 _ _ (@Tropic.spot_intro q7 q18 0 _ 23 rfl rfl) q13 _
                                                          (@Tropic.spot_intro q7 q18 1 q13 23 rfl rfl) q12 _ (Tropic.spot_intro q7 q18 2 q12 23 rfl rfl) (@Tropic.Op.subRow q7 q12 q13)))
                                                        have q135 := Tropic.Step.of_zero _ _ false (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
                                                        have q136 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q7 q18 1 q13 23 rfl rfl) q135
                                                        have q137 := Tropic.Lin.ofGood _ _ true q12 false _ _ (@Tropic.spot_intro q7 q18 0 _ 23 rfl rfl) (Tropic.Op.maxY q7 (Slot.mu s - x) q13)
                                                        have q138 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 1)) q136 (Tropic.Pack.spot (Nat.pow 23 0)) q137
                                                        have q140 := fun (q133 : ¬Tropic.Good q7 true false q12) => Tropic.Lin.finish q7 q18 true q12 false (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.spot_intro q7 q18 2 q12 23 rfl rfl)
                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 0)))) (Tropic.Lin.plus _ _ _ _ _ q134 _ q138) 0
                                                          (@Tropic.checked q7 q18 _ 23 rfl rfl) q133
                                                        have q142 := fun (q132 : Tropic.Promo q7 false q11 q12) => Tropic.Step.promo_sign _ _ _ _ q132 (Classical.byContradiction q140)
                                                        have q143 := Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q18 2 q12 23 rfl rfl) q142
                                                        have q146 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro q7 q18 7 q15 23 rfl rfl) (Classical.byContradiction q59)
                                                        have q147 := @Iff.mp _ (Tropic.Good q7 true true (Tropic.Op.sub q7 q9 x)) (Tropic.Op.leSub q7 q9 x) (@And.right _ _ (@Tropic.Op.impApp _ _ (@wide z s x i) a))
                                                        have q148 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (@Tropic.spot_intro q7 q18 10 _ 23 rfl rfl) q147
                                                        have q149 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 7)) q146 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q148
                                                        have q153 := fun (q151 : Tropic.Good q7 true true q11) => @Iff.mp (1 < q9) _ (Tropic.Op.ltNot q7 q10 q9) (And.left (gaps_floorWide q2)) (@Iff.mpr _ _ (Tropic.Op.leSub q7 q9 q10) q151)
                                                        have q155 := fun (q5 : ¬Tropic.Cmp q7 q8 q11 (Tropic.Op.sub q7 q12 (Slot.mu s - x))) => have q144 := (Tropic.Lin.ofSmall _ _ true _ true _ _
                                                          (@Tropic.spot_intro q7 q18 6 _ 23 rfl rfl) q5 :); have q145 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 2)) q143 (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 23 6))) q144 :); have q150 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q26 _ q131) _ (Tropic.Lin.plus _ _ _ _ _ q145 _ q149) :);
                                                          (Tropic.Lin.finish q7 q18 true q11 true (Tropic.Pack.spot (Nat.pow 23 12)) (@Tropic.spot_intro q7 _ 12 q11 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))))
                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 23 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 23 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 12)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 23 11)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                             (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                             (Nat.pow 23 10)))))) q150 0 (@Tropic.checked q7 q18 _ 23 rfl rfl) q153 :)
                                                        have q156 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q155) q115
                                                        have q157 := Tropic.Step.of_zero _ (Tropic.Op.sub q7 q12 q13) true (Tropic.Op.maxComp q7 (Slot.mu s - x) q13 q156)
                                                        have q158 := Tropic.spot_intro q7 q18 0 (Tropic.Op.sub q7 q12 q13) 23 rfl rfl
                                                        have q159 := Tropic.Step.of_zero _ _ true (@Eq.refl (NSA.Obj.El (fixed ℝ)) q13)
                                                        have q160 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro q7 q18 1 q13 23 rfl rfl) q159
                                                        have q161 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) q160 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0)))
                                                          (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q158 q157)
                                                        have q162 := Tropic.Lin.ofZero _ _ true q12 _ (@Tropic.Lin.radd q7 q18 _ _ q158 q13 _ (Tropic.spot_intro q7 q18 1 q13 23 rfl rfl) q12 _ (Tropic.spot_intro q7 q18 2 q12 23 rfl rfl)
                                                          (@Tropic.Op.subRow q7 q12 q13))
                                                        have q170 := fun (q1 : ¬AlmostLE q4 (Slot.mu s) x) => have q165 := (fun (q164 : ¬Tropic.Cmp q7 q4 q10 q12) => q1 (@Iff.mpr _ _ (@Iff.refl _) q164) :); have q168 := (fun
                                                          (q163 : Tropic.Good q7 true true q12) => have q166 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q140) q163 :); (Tropic.Step.cmp_link _ _ _ _
                                                          (Classical.byContradiction q165) q37 q166 :) :); (Tropic.Lin.finish q7 q18 true q12 true (Tropic.Pack.spot (Nat.pow 23 2)) (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.spot (Nat.pow 23 0))))) (Tropic.Lin.plus _ _ _ _ _ q162 _ q161) 0 (@Tropic.checked q7 q18 _ 23 rfl rfl) q168 :)
                                                        exact Classical.byContradiction q170)))

end Ticket
end Station
end OAI.NumberTheory.RankCircuits.Square
