-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.Yard.Sound
public import OAI.NumberTheory.RankCircuits.Square.WC.Grade

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

variable {z : Station} {X Y Z : z.C.Obj} {X' Y' Z' : HPrime → z.H.Obj}
  {p : HPrime}

namespace Yard.Back

variable {a : Back z X X'} {b : Back z Y Y'} {F : z.sigX.Arr a.wire b.wire}
  {f : X ⟶ₕ Y} {f' : ∀ p, X' p ⟶ₕ Y' p}

theorem Lifts.rebate (h : a.Lifts b F f f') (U : X.Sub) (V : Y.Sub) :
    a.label.rebate b.label f U V = Scale.sumOn z.primes (fun p =>
      2 * z.B * ((a.cold.pull U).image F).leak (b.cold.pull V) -
        ((z.red₂ p (a.cold.pull U)).image F).leak (z.red₂ p (b.cold.pull V))) := by
  unfold Curve.Bundle.rebate
  have hX' : Legal X' := a.legal_out
  have : Legal Y' := b.legal_out
  refine Scale.sumOn_congr z.primes (by exact fun I => (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Curve.Bundle.legal_refund I) (legal_auto X I) :) (legal_auto Y I) :) (hX' I) :) (this I) :)
                                                          (legal_auto (label a) I) :) (legal_auto (label b) I) :) (legal_auto f I) :) (legal_auto U I) :) (legal_auto V I) :))
    (by exact fun I => plot_fun fun J r x a_1 => Plot.app (Plot.app (Scale.legal_sub J) (legal_auto (2 * Params.B z.toParams * Zone.leak (Zone.image (Stage.pull a.cold U) F) (Stage.pull b.cold V)) J)) (Plot.app (Plot.app (Plot.app
    (Zone.legal_leak J) (legal_auto b.wire J)) (Plot.app (Plot.app (Plot.app (Plot.app (Zone.legal_image J) (legal_auto a.wire J)) (legal_auto b.wire J)) (Plot.app (Plot.app (Plot.app (Chassis.legal_red₂ z.toChassis J) a_1)
    (legal_auto a.wire J)) (legal_auto (Stage.pull a.cold U) J))) (legal_auto F J))) (Plot.app (Plot.app (Plot.app (Chassis.legal_red₂ z.toChassis J) a_1) (legal_auto b.wire J)) (legal_auto (Stage.pull b.cold V) J)))) ?_
  intro p hp
  rw [(h.arrow.spec hp).refund_eq_bar, z.roof.res_double, h.cold.leak a.good,
    (h.hot hp).leak (a.good_hot hp), a.pull_red hp, b.pull_red hp]

theorem affordable (U : X.Sub) (h : z.h.Mod (a.label.mark U)) :
    z.h.Mod (z.height (a.cold.pull U)) := by (set_option backward.isDefEq.respectTransparency false in
                                              let q2 := z.toChassis
                                              let q3 := q2.toSettings
                                              let q4 := Scale.R.val (Chassis.height q2 (Stage.pull a.cold U))
                                              have q5 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q3)))
                                              have q6 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                              let q7 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q6 }
                                              let q8 := q3.bar
                                              let q9 := Tropic.Step.one q7
                                              have q10 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.u) q8 q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ (@Settings.gaps q3)))
                                              have q11 := Tropic.Step.cmp_link q7 (Scale.v q3.r) q8 q9 (And.left q5) (Tropic.Step.cmp_z _ _ _ _ q10)
                                              let q13 := Tropic.Step.two q7
                                              have q14 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q4) (Tropic.fork q7 2 (fun h => Scale.R.val (Curve.Bundle.mark
                                                                                    (label a) U)) fun h => Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val
                                                (Chassis.height q2 (Stage.pull a.cold ⊥))) fun h => Tropic.Op.sub q7 (Scale.R.val (Curve.Bundle.mark (label a) U)) (Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4))
                                                (Tropic.fork q7 6 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q7 (Scale.v q3.h))) }) 3 (Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4) 11 rfl rfl
                                              have q15 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q4) (Tropic.fork q7 2 (fun h => Scale.R.val (Curve.Bundle.mark
                                                                                    (label a) U)) fun h => Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val
                                                (Chassis.height q2 (Stage.pull a.cold ⊥))) fun h => Tropic.Op.sub q7 (Scale.R.val (Curve.Bundle.mark (label a) U)) (Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4))
                                                (Tropic.fork q7 6 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q7 (Scale.v q3.h))) }) 1 q4 11 rfl rfl
                                              have q16 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q4) (Tropic.fork q7 2 (fun h => Scale.R.val (Curve.Bundle.mark
                                                                                    (label a) U)) fun h => Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val
                                                (Chassis.height q2 (Stage.pull a.cold ⊥))) fun h => Tropic.Op.sub q7 (Scale.R.val (Curve.Bundle.mark (label a) U)) (Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4))
                                                (Tropic.fork q7 6 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q7 (Scale.v q3.h))) }) 4 (Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥))) 11 rfl rfl
                                              have q17 := Tropic.Op.subRow q7 (Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥))) q4
                                              have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q17)
                                              have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q7 _ 5 _ 11 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro q7 _ 2 _ 11 rfl rfl) (@Tropic.Op.subRow q7 _ _)
                                              have q20 := Tropic.Lin.ofZero _ _ false q4 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
                                              have q21 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q4) (Tropic.fork q7 2 (fun h => Scale.R.val (Curve.Bundle.mark
                                                                                    (label a) U)) fun h => Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val
                                                (Chassis.height q2 (Stage.pull a.cold ⊥))) fun h => Tropic.Op.sub q7 (Scale.R.val (Curve.Bundle.mark (label a) U)) (Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4))
                                                (Tropic.fork q7 6 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q7 (Scale.v q3.h))) }) 2 (Scale.R.val (Curve.Bundle.mark (label a) U)) 11 rfl rfl
                                              have q24 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q4) (Tropic.fork q7 2 (fun h => Scale.R.val (Curve.Bundle.mark
                                                                                    (label a) U)) fun h => Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val
                                                (Chassis.height q2 (Stage.pull a.cold ⊥))) fun h => Tropic.Op.sub q7 (Scale.R.val (Curve.Bundle.mark (label a) U)) (Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4))
                                                (Tropic.fork q7 6 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q7 (Scale.v q3.h))) }) 0 q9 11 rfl rfl
                                              have q26 := Tropic.Mag.rootMark q7 (Tropic.Mag.join q7 (Scale.v q3.h) (Scale.v q3.r))
                                              have q28 := Tropic.Mag.twoMark q7 (Tropic.Mag.join q7 (Scale.v q3.h) (Scale.v q3.r))
                                              have q31 := @Iff.mp _ (¬Tropic.Cmp q7 (Scale.v q3.r) (Scale.v q3.h) q9) (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))
                                              have q32 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q4) (Tropic.fork q7 2 (fun h => Scale.R.val (Curve.Bundle.mark
                                                                                    (label a) U)) fun h => Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val
                                                (Chassis.height q2 (Stage.pull a.cold ⊥))) fun h => Tropic.Op.sub q7 (Scale.R.val (Curve.Bundle.mark (label a) U)) (Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4))
                                                (Tropic.fork q7 6 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q7 (Scale.v q3.h))) }) 6 (Scale.v q3.h) 11 rfl rfl
                                              have q33 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q4) (Tropic.fork q7 2 (fun h => Scale.R.val (Curve.Bundle.mark
                                                                                    (label a) U)) fun h => Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val
                                                (Chassis.height q2 (Stage.pull a.cold ⊥))) fun h => Tropic.Op.sub q7 (Scale.R.val (Curve.Bundle.mark (label a) U)) (Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4))
                                                (Tropic.fork q7 6 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q7 (Scale.v q3.h))) }) 7 (Tropic.Step.cost q7 (Scale.v q3.h)) 11 rfl rfl
                                              have q34 := Tropic.Mag.weak _ _ _ q13 _ _ q32 _ _ q33 (Tropic.Step.cost_lb q7 (Scale.v q3.h)) (Tropic.Step.cmp_z _ _ _ _ q31) q28
                                              have q35 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q7 _ _ _ _ (@Tropic.spot_intro q7 _ 7 _ 11 rfl rfl) (@Tropic.Mag.leftMark q7 _ _ _ q26)) _ q34
                                              have q36 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q7 _ _ _ (@Tropic.Mag.ofOne q7 _ _ q24)) _ q35
                                              have q37 := Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ (@Tropic.spot_intro q7 _ 6 _ 11 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.left _ _ (@And.right _ _ q5))) q11 _ q36
                                                (@Tropic.checked q7 _ _ 11 rfl rfl)
                                              have q40 := Tropic.spot_intro q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q4) (Tropic.fork q7 2 (fun h => Scale.R.val (Curve.Bundle.mark
                                                                                    (label a) U)) fun h => Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val
                                                (Chassis.height q2 (Stage.pull a.cold ⊥))) fun h => Tropic.Op.sub q7 (Scale.R.val (Curve.Bundle.mark (label a) U)) (Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4))
                                                (Tropic.fork q7 6 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q7 (Scale.v q3.h))) }) 5 (Tropic.Op.sub q7 (Scale.R.val (Curve.Bundle.mark (label a) U)) (Scale.R.val (Chassis.height q2
                                                (Stage.pull a.cold ⊥)) - q4)) 11 rfl rfl
                                              have q41 := @Iff.mp (Scale.R.val (Curve.Bundle.mark (label a) U) = Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥) - Chassis.height q2 (Stage.pull a.cold U))) (Tropic.Good q7 false false
                                                (Tropic.Op.sub q7 (Scale.R.val (Curve.Bundle.mark (label a) U)) (Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4))) (@Tropic.Op.eqSub q7 _ _) (@Iff.mp _ _ (@RTrop.eq _ _ _)
                                                (@mark z X X' a U))
                                              have q48 := Tropic.checked q7 ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q4) (Tropic.fork q7 2 (fun h => Scale.R.val (Curve.Bundle.mark
                                                                                 (label a) U)) fun h => Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val
                                                (Chassis.height q2 (Stage.pull a.cold ⊥))) fun h => Tropic.Op.sub q7 (Scale.R.val (Curve.Bundle.mark (label a) U)) (Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4))
                                                (Tropic.fork q7 6 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q7 (Scale.v q3.h))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))) 11 rfl rfl
                                              have q50 := fun (q1 : ¬Scale.Mod q3.h q4) => have q39 := (fun (q23 : Tropic.Cmp q7 q13 q4 (Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)))) =>
                                                have q25 := (Tropic.Step.cmp_link _ _ _ _ q23 (@Tropic.Step.cmp_z q7 _ q4 q9 q1) :); have q27 := (Tropic.Mag.weak _ _ _ _ _ _ q16 _ _ q24 (@cost z X X' a) q25
                                                (Tropic.Mag.rightMark _ _ _ _ q26) :); have q29 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q16 q23 (Tropic.Step.cmp_z q7 (Scale.v q3.h) q4 q9 q1) q28 :);
                                                have q30 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q7 _ 0 q9 11 rfl rfl) _ _ q15 q1 q11 _ (Tropic.Mag.plus _ _ _ _ q27 _ q29) (@Tropic.checked q7 _ _ 11 rfl rfl) :);
                                                (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q30 q37) :) :); have q42 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4)))
                                                (Tropic.Lin.ofSmall _ _ false _ true _ _ q16 q39) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))) (Tropic.Lin.ofGood _ _ false q4 true _ _ q40 q41) :); have q44 := (fun
                                                (q12 : ¬Tropic.Cmp q7 q13 q4 (Scale.R.val (Curve.Bundle.mark (label a) U))) => have q22 := (Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.spot (Nat.pow 11 2))
                                                (Tropic.Lin.ofSmall _ _ false _ false _ _ q21 q12) :); (Tropic.Lin.finish q7
                                                ({ base := 11, env := Tropic.fork q7 3 (Tropic.fork q7 1 (Tropic.fork q7 0 (fun h => q9) fun h => q4) (Tropic.fork q7 2 (fun h => Scale.R.val (Curve.Bundle.mark (label a) U)) fun h =>
                                                     Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4)) (Tropic.fork q7 5 (Tropic.fork q7 4 (fun h => Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥))) fun h => Tropic.Op.sub q7
                                                (Scale.R.val (Curve.Bundle.mark (label a) U)) (Scale.R.val (Chassis.height q2 (Stage.pull a.cold ⊥)) - q4)) (Tropic.fork q7 6 (fun h => Scale.v q3.h) fun h => Tropic.Step.cost q7
                                                (Scale.v q3.h))) }) false q4 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q7 _ 1 q4 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 5)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.spot (Nat.pow 11 2)))
                                                (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q42) 0
                                                (@Tropic.checked q7 _ _ 11 rfl rfl) (Tropic.Step.cmp_z q7 (Scale.v q3.h) q4 q9 q1) :) :); have q45 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q44) (Tropic.Step.cmp_z q7
                                                (Scale.v q3.h) q4 q9 q1) :); have q46 := (Tropic.Mag.weak _ _ _ _ _ _ q21 _ _ q24 h q45 (Tropic.Mag.rootMark q7 (Scale.v q3.h)) :); have q47 := (Tropic.Mag.plus _ _ _ _ q46 _
                                                (@Tropic.Mag.weak q7 _ _ q13 q4 _ q15 _ _ q21 (Classical.byContradiction q44) (Tropic.Step.cmp_z q7 (Scale.v q3.h) q4 q9 q1) (@Tropic.Mag.twoMark q7 _)) :);
                                                have q49 := (Tropic.Mag.forceOut _ _ _ _ _ _ q24 _ _ q15 q1 q11 _ q47 q48 :); (Tropic.Mag.finish _ _ q49 :)
                                              exact Classical.byContradiction q50)

set_option maxHeartbeats 4000000 in
theorem Lifts.grade (h : a.Lifts b F f f') (U : X.Sub) (V : Y.Sub)
    (hu : z.h.Mod (a.label.mark U)) (hv : z.h.Mod (b.label.mark V)) :
    a.label.mark U + b.label.mark V + a.label.rebate b.label f U V ≤ₐ[z.h.v]
      a.label.mark (f.stop U V) + b.label.mark (f.pass U V) := by
  rw [a.mark,b.mark,a.mark,b.mark,h.cold.stop,h.cold.pass a.good b.good,h.rebate]
  have : z.h.Light z.primes := ⟨by (set_option backward.isDefEq.respectTransparency false in
                                    let q2 := z.toSettings
                                    let q3 := q2.h
                                    have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                                    let q5 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                                    let q6 := Tropic.Step.one q5
                                    have q7 := @Iff.mp _ (¬Tropic.Cmp q5 (Tropic.Step.two q5) (Scale.v q2.G) q6) (@Iff.refl _) (@And.left _ _ (@Settings.on_G q2))
                                    have q8 := Tropic.Step.cmp_link q5 (Scale.v q2.sharp) (Scale.v q2.G) q6 (@And.right _ _ (@Settings.on_sharp q2)) (Tropic.Step.cmp_z _ _ _ _ q7)
                                    have q9 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => hnatCast (HFinset.card q2.primes)) (Tropic.fork q5 2 (fun h => Scale.v q3) fun h =>
                                      Tropic.Step.cost q5 (Scale.v q3)) }) 0 q6 7 rfl rfl
                                    have q10 := Tropic.spot_intro q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => hnatCast (HFinset.card q2.primes)) (Tropic.fork q5 2 (fun h => Scale.v q3) fun h =>
                                      Tropic.Step.cost q5 (Scale.v q3)) }) 1 (hnatCast (HFinset.card q2.primes)) 7 rfl rfl
                                    have q12 := Tropic.Mag.rootMark q5 (Tropic.Mag.join q5 (Scale.v q3) (Scale.v q2.r))
                                    have q14 := Tropic.checked q5 ({ base := 7, env := Tropic.fork q5 1 (Tropic.fork q5 0 (fun h => q6) fun h => hnatCast (HFinset.card q2.primes)) (Tropic.fork q5 2 (fun h => Scale.v q3) fun h =>
                                      Tropic.Step.cost q5 (Scale.v q3)) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                      (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                                    have q16 := And.right (@And.right _ _ (@And.right _ _ (@Settings.gaps q2)))
                                    have q17 := @Iff.mp _ (¬Tropic.Cmp q5 (Scale.v q2.r) (Scale.v q3) q6) (@Iff.refl _) (And.left (And.right q16))
                                    have q18 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q5 _ _ _ (@Tropic.Mag.ofOne q5 _ _ q9)) _ (@Tropic.Mag.plus q5 _ _ _ (@Tropic.Mag.marked q5 _ _ _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl)
                                      (@Tropic.Mag.leftMark q5 _ _ _ q12)) _ (@Tropic.Mag.weak q5 _ _ _ _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) _ _ (@Tropic.spot_intro q5 _ 3 _ 7 rfl rfl) (@Tropic.Step.cost_lb q5 _)
                                      (@Tropic.Step.cmp_z q5 _ _ q6 q17) (@Tropic.Mag.twoMark q5 _)))
                                    have q19 := Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ (@Tropic.spot_intro q5 _ 2 _ 7 rfl rfl) q17 q8 _ q18 (@Tropic.checked q5 _ _ 7 rfl rfl)
                                    have q21 := fun (q1 : ¬Scale.Mod q3 (hnatCast (HFinset.card q2.primes))) => have q11 := (Tropic.Step.cmp_z q5 (Scale.v q3) (hnatCast (HFinset.card q2.primes)) q6 q1 :);
                                      have q13 := (Tropic.Mag.weak _ _ _ _ _ _ q10 _ _ q9 (@Scale.light_mod _ _ _ (Settings.r_small q2)) q11 (Tropic.Mag.rightMark _ _ _ _ q12) :);
                                      have q15 := (Tropic.Mag.forceOut _ _ _ _ _ _ q9 _ _ q10 q1 q8 _ q13 q14 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q15 q19) :)
                                    exact Classical.byContradiction q21)⟩
  have k := z.Q.ht_whereIn (a.cold.pull U) F (b.cold.pull V)
  rw [add_mul, one_mul] at k
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := z.toChassis
   let q3 := q2.toSettings
   let q4 := Scale.v q3.h
   let q5 := Chassis.height q2 (Stage.pull a.cold ⊥)
   let q6 := Stage.pull a.cold U
   let q7 := Chassis.height q2 q6
   let q8 := Chassis.height q2 (Stage.pull b.cold ⊥)
   let q9 := Stage.pull b.cold V
   let q10 := Chassis.height q2 q9
   have q11 := Settings.g_small q3
   have q12 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q13 := Scale.R.val (q5 - q7) + Scale.R.val (q8 - q10) + Scale.R.val (Scale.sumOn q3.primes fun p => 2 * Params.B q2.toParams * Zone.leak (Zone.image q6 F) q9 - Zone.leak (Zone.image (Chassis.red₂ q2 p q6) F) (Chassis.red₂ q2 p q9))
   let q14 := Scale.R.val (q5 - Chassis.height q2 (Zone.whereIn q6 F q9)) + Scale.R.val (q8 - Chassis.height q2 (Zone.image q6 F ⊔ q9))
   have q16 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q17 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q16 }
   let q18 := Chassis.Q q2
   let q19 := Scale.R.val q18.δ
   let q21 := q13 - q14
   let q22 := max q21 0
   let q23 := Tropic.Op.sub q17 q22 (Tropic.Step.zero q17)
   let q24 := q18.ht q6
   let q25 := q18.ht q9
   let q26 := Scale.R.val q24 + Scale.R.val q25
   let q27 : (Tropic.Basis q17) := { base := 51, env := Tropic.fork q17 12 (Tropic.fork q17 5 (Tropic.fork q17 2 (Tropic.fork q17 0 (fun h => q19) (Tropic.fork q17 1 (fun h => Tropic.Step.one q17) fun h => q22)) (Tropic.fork q17 3 (fun h =>
                                       q26) (Tropic.fork q17 4 (fun h => q19 * Scale.R.val (q24 + q25)) fun h => Scale.R.val q10))) (Tropic.fork q17 8 (Tropic.fork q17 6 (fun h => q23) (Tropic.fork q17 7 (fun h =>
                                       Scale.R.val q5 - Scale.R.val q7) fun h => Scale.R.val q7)) (Tropic.fork q17 10 (Tropic.fork q17 9 (fun h => Scale.R.val q5) fun h => Scale.R.val q8 - Scale.R.val q10) (Tropic.fork q17 11 (fun h =>
                                       Scale.R.val q8) fun h => Scale.R.val (q5 - q7) + Scale.R.val (q8 - q10))))) (Tropic.fork q17 19 (Tropic.fork q17 15 (Tropic.fork q17 13 (fun h => Scale.R.val (Scale.sumOn q3.primes fun p =>
     2 * Params.B q2.toParams * Zone.leak (Zone.image q6 F) q9 - Zone.leak (Zone.image (Chassis.red₂ q2 p q6) F) (Chassis.red₂ q2 p q9))) (Tropic.fork q17 14 (fun h => q13) fun h => Scale.R.val q5 - Scale.R.val (Chassis.height q2
     (Zone.whereIn q6 F q9)))) (Tropic.fork q17 17 (Tropic.fork q17 16 (fun h => Scale.R.val (Chassis.height q2 (Zone.whereIn q6 F q9))) fun h => Scale.R.val q8 - Scale.R.val (Chassis.height q2 (Zone.image q6 F ⊔ q9))) (Tropic.fork q17 18
     (fun h => Scale.R.val (Chassis.height q2 (Zone.image q6 F ⊔ q9))) fun h => q14))) (Tropic.fork q17 22 (Tropic.fork q17 20 (fun h => q21) (Tropic.fork q17 21 (fun h => Tropic.Op.sub q17 q22 q21) fun h => Tropic.Step.zero q17))
     (Tropic.fork q17 24 (Tropic.fork q17 23 (fun h => Scale.R.val (q18.ht (Zone.whereIn q6 F q9)) + Scale.R.val (q18.ht (Zone.image q6 F ⊔ q9))) fun h => Scale.R.val (q18.ht (Zone.whereIn q6 F q9) + q18.ht
     (Zone.image q6 F ⊔ q9)) + Scale.R.val (Scale.sumOn q3.primes fun p => 2 * Params.B q2.toParams * Zone.leak (Zone.image q6 F) q9 - Zone.leak (Zone.image (q18.red p q6) F) (q18.red p q9))) (Tropic.fork q17 25 (fun h => Scale.R.val
     (q24 + q25) + Scale.R.val (q18.δ * (q24 + q25))) fun h => Tropic.Op.sub q17 (Scale.R.val (q18.ht (Zone.whereIn q6 F q9) + q18.ht (Zone.image q6 F ⊔ q9)) + Scale.R.val (Scale.sumOn q3.primes fun p => 2 * Params.B q2.toParams * Zone.leak
     (Zone.image q6 F) q9 - Zone.leak (Zone.image (q18.red p q6) F) (q18.red p q9))) (Scale.R.val (q24 + q25) + Scale.R.val (q18.δ * (q24 + q25))))))) }
   have q28 := Tropic.spot_intro q17 q27 10 (Scale.R.val q8 - Scale.R.val q10) 51 rfl rfl
   have q29 := Tropic.spot_intro q17 q27 5 (Scale.R.val q10) 51 rfl rfl
   have q30 := Tropic.spot_intro q17 q27 11 (Scale.R.val q8) 51 rfl rfl
   have q31 := Tropic.Op.subRow q17 (Scale.R.val q8) (Scale.R.val q10)
   have q32 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q30 q31)
   have q33 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro q17 q27 7 _ 51 rfl rfl) _ _ q28 _ _ (@Tropic.spot_intro q17 q27 12 _ 51 rfl rfl) rfl
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q17 _ _ (@Tropic.Lin.radd q17 _ _ _ (@Tropic.spot_intro q17 _ 7 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q17 _ 8 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q17 _ 9 _ 51 rfl rfl)
     (@Tropic.Op.subRow q17 _ _))) _ (Tropic.Lin.rzPlus _ _ _ q32 _ q33)
   have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q17 q27 _ _ (@Tropic.spot_intro q17 q27 17 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q17 q27 18 _ 51 rfl rfl) _ _ q30 (@Tropic.Op.subRow q17 _ _)) _ (@Tropic.Lin.rzNeg q17 q27 _
     (@Tropic.Lin.radd q17 q27 _ _ (@Tropic.spot_intro q17 q27 15 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q17 q27 17 _ 51 rfl rfl) q14 _ (@Tropic.spot_intro q17 q27 19 q14 51 rfl rfl) rfl))
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus q17 q27 _ (@Tropic.Lin.radd q17 q27 _ _ (@Tropic.spot_intro q17 q27 12 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q17 q27 13 _ 51 rfl rfl) q13 _
     (@Tropic.spot_intro q17 q27 14 q13 51 rfl rfl) rfl) _ (@Tropic.Lin.radd q17 q27 _ _ (@Tropic.spot_intro q17 q27 15 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q17 q27 16 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q17 q27 9 _ 51 rfl rfl)
     (@Tropic.Op.subRow q17 _ _))) _ q35
   have q37 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q17 q27 _ (@Tropic.Lin.radd q17 q27 q21 _ (@Tropic.spot_intro q17 q27 20 q21 51 rfl rfl) q14 _ (@Tropic.spot_intro q17 q27 19 q14 51 rfl rfl) q13 _
     (@Tropic.spot_intro q17 q27 14 q13 51 rfl rfl) (@Tropic.Op.subRow q17 q13 q14))) _ (@Tropic.Lin.radd q17 q27 _ _ (@Tropic.spot_intro q17 q27 21 _ 51 rfl rfl) q21 _ (@Tropic.spot_intro q17 q27 20 q21 51 rfl rfl) q22 _
     (@Tropic.spot_intro q17 q27 2 q22 51 rfl rfl) (@Tropic.Op.subRow q17 q22 q21))
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q17 q27 _ (@Tropic.Lin.radd q17 q27 q23 _ (@Tropic.spot_intro q17 q27 6 q23 51 rfl rfl) _ _ (@Tropic.spot_intro q17 q27 22 _ 51 rfl rfl) q22 _
     (@Tropic.spot_intro q17 q27 2 q22 51 rfl rfl) (@Tropic.Op.subRow q17 q22 _))) _ (@Tropic.Lin.rzNeg q17 q27 _ (@Tropic.Lin.radd q17 q27 _ _ (@Tropic.spot_intro q17 q27 16 _ 51 rfl rfl) _ _
     (@Tropic.spot_intro q17 q27 18 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q17 q27 23 _ 51 rfl rfl) rfl))
   have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q17 q27 _ (@Tropic.Lin.radd q17 q27 _ _ (@Tropic.spot_intro q17 q27 23 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q17 q27 13 _ 51 rfl rfl) _ _
     (@Tropic.spot_intro q17 q27 24 _ 51 rfl rfl) rfl)) _ (@Tropic.Lin.radd q17 q27 _ _ (@Tropic.spot_intro q17 q27 8 _ 51 rfl rfl) _ _ q29 q26 _ (@Tropic.spot_intro q17 q27 3 q26 51 rfl rfl) rfl)
   have q40 := Tropic.Lin.rzPlus _ _ _ q39 _ (@Tropic.Lin.rzPlus q17 q27 _ (@Tropic.Lin.radd q17 q27 q26 _ (@Tropic.spot_intro q17 q27 3 q26 51 rfl rfl) _ _ (@Tropic.spot_intro q17 q27 4 _ 51 rfl rfl) _ _
     (@Tropic.spot_intro q17 q27 25 _ 51 rfl rfl) rfl) _ (@Tropic.Lin.radd q17 q27 _ _ (@Tropic.spot_intro q17 q27 26 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q17 q27 25 _ 51 rfl rfl) _ _ (@Tropic.spot_intro q17 q27 24 _ 51 rfl rfl)
     (@Tropic.Op.subRow q17 _ _)))
   have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q37 _ q38) _ q40
   have q42 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q34 _ q36) _ q41
   have q43 := Tropic.spot_intro q17 q27 22 (Tropic.Step.zero q17) 51 rfl rfl
   have q44 := Tropic.Step.of_zero _ _ false (@Eq.refl (Hy ℝ) (Tropic.Step.zero q17))
   have q45 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q42) (Tropic.Pack.spot (Nat.pow 51 22)) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q43 q44)
   let q48 := Tropic.Step.two q17
   have q49 := Tropic.Lin.ofZero _ _ false q22 _ (@Tropic.Lin.rzNeg q17 q27 _ (@Tropic.Lin.radd q17 q27 q23 _ (@Tropic.spot_intro q17 q27 6 q23 51 rfl rfl) _ _ q43 q22 _ (Tropic.spot_intro q17 q27 2 q22 51 rfl rfl)
     (@Tropic.Op.subRow q17 q22 _)))
   have q50 := Tropic.Lin.ofGood _ _ false q22 false _ _ q43 rfl
   have q55 := @Iff.mp _ (¬Tropic.Cmp q17 q4 (Tropic.Step.one q17) q19) (@Iff.refl _) (Factory.discount z.toFactory)
   have q64 := Tropic.spot_intro q17 q27 26 (Tropic.Op.sub q17 (Scale.R.val (q18.ht (Zone.whereIn q6 F q9) + q18.ht (Zone.image q6 F ⊔ q9)) + Scale.R.val (Scale.sumOn q3.primes fun p => 2 * Params.B q2.toParams * Zone.leak
     (Zone.image q6 F) q9 - Zone.leak (Zone.image (q18.red p q6) F) (q18.red p q9))) (Scale.R.val (q24 + q25) + Scale.R.val (q18.δ * (q24 + q25)))) 51 rfl rfl
   have q65 := @Iff.mp (Scale.R.val (q18.ht (Zone.whereIn q6 F q9) + q18.ht (Zone.image q6 F ⊔ q9) + Scale.sumOn q3.primes fun p => 2 * Params.B q2.toParams * Zone.leak (Zone.image q6 F) q9 - Zone.leak (Zone.image (q18.red p q6) F)
     (q18.red p q9)) ≤ Scale.R.val (q24 + q25 + q18.δ * (q24 + q25))) (Tropic.Good q17 true true (Tropic.Op.sub q17 (Scale.R.val (q18.ht (Zone.whereIn q6 F q9) + q18.ht (Zone.image q6 F ⊔ q9)) + Scale.R.val (Scale.sumOn q3.primes fun p =>
     2 * Params.B q2.toParams * Zone.leak (Zone.image q6 F) q9 - Zone.leak (Zone.image (q18.red p q6) F) (q18.red p q9))) (Scale.R.val (q24 + q25) + Scale.R.val (q18.δ * (q24 + q25))))) (@Tropic.Op.leSub q17 _ _) (@Iff.mp _ _
     (@RTrop.le _ _ _) k)
   have q78 := Tropic.spot_intro q17 q27 1 (Tropic.Step.one q17) 51 rfl rfl
   have q79 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofOne _ _ _ q78)
   have q82 := Tropic.Mag.ofUnit _ _ q4 _ q79
   have q103 := Tropic.checked q17 q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 51 1))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 0)) (Tropic.Pack.spot
     (Nat.pow 51 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 51 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 6)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 51 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3)))))))) 51 rfl rfl
   have q105 := fun (q1 : ¬AlmostLE q4 q13 q14) => have q54 := (fun (q53 : ¬Tropic.Cmp q17 q4 (Tropic.Step.one q17) q22) => q1 (@Iff.mpr _ _ (@Iff.refl _) q53) :); have q56 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q54)
     (Tropic.Step.cmp_z _ _ _ _ q55) :); have q58 := (fun (q47 : ¬Tropic.Cmp q17 q48 q22 q23) => have q51 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q17 q27 6 q23 51 rfl rfl) q47 :); have q52 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 51 22)) q50 (Tropic.Pack.spot (Nat.pow 51 6)) q51 :); (Tropic.Lin.finish q17 q27 false q22 false (Tropic.Pack.spot (Nat.pow 51 2)) (Tropic.spot_intro q17 q27 2 q22 51 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 6)) (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 22))
     (Tropic.Pack.spot (Nat.pow 51 6)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q52) 0 (@Tropic.checked q17 q27 _ 51 rfl rfl) q56 :) :); have q61 := (fun (q46 : ¬Tropic.Good q17 false false (Tropic.Op.sub q17 q22 q21)) =>
     have q59 := (Tropic.Op.maxComp q17 q21 (Tropic.Step.zero q17) q46 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) q56 q59 :) :); have q62 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q61) :);
     have q63 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ (@Tropic.spot_intro q17 q27 21 _ 51 rfl rfl) q62 :); have q71 := (fun (q68 : Tropic.Good q17 true true q23) => have q69 := (Tropic.Step.sign_zero _ q23 (Tropic.Op.maxY q17 q21
     (Tropic.Step.zero q17)) q68 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) q56 q69 :) :); have q73 := (fun (q20 : ¬Tropic.Promo q17 true q23 (q19 * Scale.R.val (q24 + q25))) => have q66 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))) (@Tropic.Lin.ofNotPromo q17 q27 q23 _ _ _ (@Tropic.spot_intro q17 q27 4 _ 51 rfl rfl) q20) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 26)))
     (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q64 q65) :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 21))) q63 _ q66 :); (Tropic.Lin.finish q17 q27 true q23 true (Tropic.Pack.spot (Nat.pow 51 6))
     (@Tropic.spot_intro q17 _ 6 q23 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 7))
     (Tropic.Pack.spot (Nat.pow 51 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 10)) (Tropic.Pack.spot (Nat.pow 51 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 7)) (Tropic.Pack.spot (Nat.pow 51 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 12))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 12)) (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 14)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 51 15)) (Tropic.Pack.spot (Nat.pow 51 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 17)) (Tropic.Pack.spot
     (Nat.pow 51 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 15)) (Tropic.Pack.spot (Nat.pow 51 17))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 51 19)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 20)) (Tropic.Pack.spot (Nat.pow 51 19))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 51 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 21)) (Tropic.Pack.spot (Nat.pow 51 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 6)) (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 51 16)) (Tropic.Pack.spot (Nat.pow 51 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 23))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 23))
     (Tropic.Pack.spot (Nat.pow 51 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 51 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 3)) (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 25)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 51 26)) (Tropic.Pack.spot (Nat.pow 51 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 24)))))))) (Tropic.Pack.spot (Nat.pow 51 22))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 51 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 26)))))) (Tropic.Lin.plus _ _ _ _ _ q45 _ q67) 0 (@Tropic.checked q17 q27 _ 51 rfl rfl) q71 :) :);
     have q74 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q73) :); have q75 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q58) q56 :); have q77 := (fun (q15 : Tropic.Good q17 false false q19) =>
     Tropic.Step.cmp_link _ q48 _ _ q74 q75 (@Tropic.Step.prod_left q17 q19 q26 _ rfl q15) :); have q80 := (Tropic.Mag.weak _ _ _ _ _ _ q78 _ _ (Tropic.spot_intro q17 q27 2 q22 51 rfl rfl) (Classical.byContradiction q54)
     (Tropic.Step.cmp_z _ _ _ _ q55) (Tropic.Mag.rootMark q17 q4) :); have q81 := (Tropic.Mag.plus _ _ _ _ q80 _ (@Tropic.Mag.ofUnit q17 q27 q4 _ (@Tropic.Mag.ofMul q17 q27 q19 _ (@Tropic.spot_intro q17 q27 0 q19 51 rfl rfl) q26 _
     (@Tropic.spot_intro q17 q27 3 q26 51 rfl rfl) _ _ (@Tropic.spot_intro q17 q27 4 _ 51 rfl rfl) rfl (@Tropic.Step.cmp_link q17 q48 q23 _ q74 q75))) :); have q87 := (fun (q85 : Tropic.Good q17 false false q26) =>
     Tropic.Step.cmp_link _ q48 _ _ q74 q75 (@Tropic.Step.prod_right q17 q19 q26 _ rfl q85) :); have q89 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q17 q27 2 q22 51 rfl rfl) _ _ (Tropic.spot_intro q17 q27 6 q23 51 rfl rfl)
     (Classical.byContradiction q58) q56 (Tropic.Mag.twoMark q17 q4) :); have q93 := (fun (q84 : Tropic.Cmp q17 q48 q26 (Scale.R.val q7)) => have q88 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q17 q27 8 _ 51 rfl rfl) _ _ q78
     (affordable _ hu) (Tropic.Step.cmp_link _ _ _ _ q84 q87) (Tropic.Mag.rootMark q17 q4) :); have q90 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q88 _ q89) _ (@Tropic.Mag.plus q17 q27 q4 _ (@Tropic.Mag.weak q17 q27 q4 q48 q23 _
     (Tropic.spot_intro q17 q27 6 q23 51 rfl rfl) _ _ (@Tropic.spot_intro q17 q27 4 _ 51 rfl rfl) q74 q75 (Tropic.Mag.twoMark q17 q4)) _ (@Tropic.Mag.weak q17 q27 q4 q48 q26 _ (Tropic.spot_intro q17 q27 3 q26 51 rfl rfl) _ _
     (@Tropic.spot_intro q17 q27 8 _ 51 rfl rfl) q84 q87 (Tropic.Mag.twoMark q17 q4))) :); have q91 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q82 _ q81) _ q90 :); have q92 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q17 q27 0 q19 51 rfl rfl) _ _ q78 q55 q77 _ q91 (@Tropic.checked q17 q27 _ 51 rfl rfl) :); (Tropic.Mag.finish _ _ q92 :) :); have q94 := (Tropic.Lin.ofSmall _ _ false _ true _ _
     (@Tropic.spot_intro q17 q27 8 _ 51 rfl rfl) q93 :); have q98 := (fun (q83 : ¬Tropic.Cmp q17 q48 q26 (Scale.R.val q10)) => have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))) q94 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Lin.ofSmall _ _ false _ true _ _ q29 q83) :); have q96 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q17 q27 _ q26 _ (@Tropic.Lin.radd q17 q27 _ _
     (@Tropic.spot_intro q17 q27 8 _ 51 rfl rfl) _ _ q29 q26 _ (Tropic.spot_intro q17 q27 3 q26 51 rfl rfl) rfl)) _ q95 :); (Tropic.Lin.finish q17 q27 false q26 true (Tropic.Pack.spot (Nat.pow 51 3))
     (Tropic.spot_intro q17 q27 3 q26 51 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 51 8)) (Tropic.Pack.spot (Nat.pow 51 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 3))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 51 5))))) q96 0 (@Tropic.checked q17 q27 _ 51 rfl rfl) q87 :) :); have q99 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q98) q87 :); have q100 := (Tropic.Mag.weak _ _ _ _ _ _ q29 _ _ q78 (affordable _ hv) q99 (Tropic.Mag.rootMark q17 q4) :); have q101 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q100 _ q89) _
     (@Tropic.Mag.plus q17 q27 q4 _ (@Tropic.Mag.weak q17 q27 q4 q48 q23 _ (Tropic.spot_intro q17 q27 6 q23 51 rfl rfl) _ _ (@Tropic.spot_intro q17 q27 4 _ 51 rfl rfl) q74 q75 (Tropic.Mag.twoMark q17 q4)) _
     (@Tropic.Mag.weak q17 q27 q4 q48 q26 _ (Tropic.spot_intro q17 q27 3 q26 51 rfl rfl) _ _ q29 (Classical.byContradiction q98) q87 (Tropic.Mag.twoMark q17 q4))) :); have q102 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.plus _ _ _ _ q82 _ q81) _ q101 :); have q104 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q17 q27 0 q19 51 rfl rfl) _ _ q78 q55 q77 _ q102 q103 :); (Tropic.Mag.finish _ _ q104 :)
   exact Classical.byContradiction q105)

instance : z.yard.Graded where
  grade_mark := by
    intro _ _ _ _ a b f f' hf
    obtain ⟨F,h⟩ := hf
    exact h.grade

end Yard.Back
end OAI.NumberTheory.RankCircuits.Square
