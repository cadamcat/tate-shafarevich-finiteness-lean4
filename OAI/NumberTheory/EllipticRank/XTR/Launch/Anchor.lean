-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Bounce
public import OAI.NumberTheory.EllipticRank.XTR.Launch.Silent
public import OAI.NumberTheory.EllipticRank.XTR.Lab.Project

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false
namespace OAI.NumberTheory.RankCircuits.XTR.Player
open NSA Growth ScaleSeq HX Lab
set_option synthInstance.maxSize 4096
open HX.Obj Tally

open Dither

namespace Stock

variable {G : Scale} [Deep G] {κ : HX.Sig G} {C : HX G κ} {E : Lab C} {V : C.Obj}
variable {T : NSA.Obj.{0}} [HFinite T] [Testable T] [Nonempty T]
    {pos : 0 < V.dim} (z : Stock T pos)

open Room

set_option maxHeartbeats 4000000 in
private theorem low_mark :
    -2 * G.res (bins G).a = (bins G).ht * (countR G - 1) := by
  rw [ht, countR, show (bins G).a = -depth from rfl,depth,cast_courses]
  rw [Scale.res_neg,Scale.res_div,Scale.res_mul,Scale.res_sub]
  · simp; ring
  all_goals (first
             | (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1
                let q2 : (Hy ℝ) := hnatCast height
                have q3 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 510000000 rfl
                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                let q6 := Q 509400000
                let q7 := Tropic.Step.one q5
                have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) q7) (@Iff.refl _) (Q_gap q3)
                have q9 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                let q10 : (Tropic.Basis q5) := { base := 9, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 3 (fun h => q6) (Tropic.fork q5 4
                  (fun h => Q 510000000) fun h => Tropic.Op.sub q5 q2 q6)) }
                have q11 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q10 0 q7 9 rfl rfl)
                let q12 := Tropic.Mag.join q5 (Scale.v G) q6
                have q13 := Tropic.Mag.rightMark q5 q12 (Scale.v G) q6 (Tropic.Mag.rootMark q5 q12)
                have q14 := Tropic.spot_intro q5 q10 2 (Tropic.Step.cost q5 q6) 9 rfl rfl
                have q15 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q12 _ q11) _ (Tropic.Mag.marked _ _ _ _ _ q14 q13)
                have q18 := fun (q16 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q16)
                let q19 := Tropic.Step.two q5
                have q20 := Tropic.Mag.weak q5 q10 q12 q19 q6 (Tropic.Pack.spot (Nat.pow 9 3)) (Tropic.spot_intro q5 q10 3 q6 9 rfl rfl) (Tropic.Step.cost q5 q6) (Tropic.Pack.spot (Nat.pow 9 2)) q14 (Tropic.Step.cost_lb q5 q6) q18
                  (Tropic.Mag.twoMark q5 q12)
                have q23 := Tropic.spot_intro q5 q10 5 (Tropic.Op.sub q5 q2 q6) 9 rfl rfl
                have q24 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q5 q2 q6) (@QN_cast _))
                have q34 := Tropic.checked q5 q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 9 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1))))))) 9 rfl rfl
                have q37 := fun (q1 : ¬Scale.Mod G q2) => have q29 := (fun (q27 : Tropic.Good q5 true true q2) => have q28 := (Tropic.Step.sign_zero q5 q2 (trop_hnatCast (QN 509400000)) q27 :); (Tropic.Step.cmp_z q5
                  (Scale.v G) q2 q7 q1 q28 :) :); have q31 := (fun (q21 : ¬Tropic.Cmp q5 q19 q2 q6) => have q22 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q5 q10 3 q6 9 rfl rfl) q21 :);
                  have q25 := (Tropic.Lin.plus q5 q10 true q2 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 3))) q22 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q23 q24) :);
                  have q26 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q5 q10 _ q2 _ (@Tropic.Lin.radd q5 q10 _ _ (@Tropic.spot_intro q5 q10 5 _ 9 rfl rfl) q6 _ (Tropic.spot_intro q5 q10 3 q6 9 rfl rfl) q2 _
                  (Tropic.spot_intro q5 q10 1 q2 9 rfl rfl) (@Tropic.Op.subRow q5 q2 q6))) _ q25 :); (Tropic.Lin.finish q5 q10 true q2 true (Tropic.Pack.spot (Nat.pow 9 1)) (Tropic.spot_intro q5 q10 1 q2 9 rfl rfl) (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 5)) (Tropic.Pack.spot (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 9 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 5))))) q26 0 (@Tropic.checked q5 q10 _ 9 rfl rfl) q29 :) :); have q32 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q10 1 q2 9 rfl rfl) _ _
                  (Tropic.spot_intro q5 q10 3 q6 9 rfl rfl) (Classical.byContradiction q31) (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1) (Tropic.Mag.twoMark q5 q12) :); have q33 := (Tropic.Mag.plus _ _ _ _ q15 _
                  (Tropic.Mag.plus _ _ _ _ q20 _ q32) :); have q35 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q5 q10 0 q7 9 rfl rfl) _ _ (Tropic.spot_intro q5 q10 1 q2 9 rfl rfl) q1 q9 _ q33 q34 :);
                  have q36 := (Tropic.Mag.joinOut _ _ _ _ q35 (@Tropic.Mag.forceOut q5 q10 q12 q6 q7 _ (Tropic.spot_intro q5 q10 0 q7 9 rfl rfl) _ _ (@Tropic.spot_intro q5 q10 4 _ 9 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q5 q10 q12 _ _ _
                  (@Tropic.spot_intro q5 q10 4 _ 9 rfl rfl) q7 _ (Tropic.spot_intro q5 q10 0 q7 9 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.leftMark q5 q12 _ q6 (Tropic.Mag.rootMark q5 q12)))
                  (@Tropic.checked q5 q10 _ 9 rfl rfl)) :); (Tropic.Mag.finish _ _ q36 :)
                exact Classical.byContradiction q37)
             | (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1
                have q2 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q3 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q2 }
                let q4 := Tropic.Step.one q3
                let q5 : (Tropic.Basis q3) := { base := 3, env := fun h => q4 }
                let q7 := Q 510000000
                have q9 := fun (q6 : Tropic.Good q3 false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good q3 true true q7) (Tropic.Op.ltNot q3 (Tropic.Step.zero q3) q7) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q3 q7 true q6)
                have q10 := Tropic.Step.cmp_link q3 (Scale.v G) q7 q4 (@tall _ qi1) q9
                have q12 := fun (q1 : ¬Scale.Mod G 1) => have q11 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) _ _ (Tropic.spot_intro q3 q5 0 q4 3 rfl rfl) q1 q10 _ (Tropic.Mag.zero q3 q5 (Scale.v G))
                  (@Tropic.checked q3 q5 _ 3 rfl rfl) :); (Tropic.Mag.finish _ _ q11 :)
                exact Classical.byContradiction q12)
             | (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1
                let q2 : (Hy ℝ) := hnatCast height - 1
                have q3 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 510000000 rfl
                have q4 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q5 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q4 }
                let q6 := Q 509400000
                let q7 := Tropic.Step.one q5
                have q8 := @Iff.mp _ (¬Tropic.Cmp q5 q6 (Q 510000000) q7) (@Iff.refl _) (Q_gap q3)
                have q9 := Tropic.Step.cmp_link q5 (Scale.v G) (Q 510000000) q7 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8)
                let q10 := Tropic.Op.sub q5 (hnatCast height) q6
                let q11 : (Tropic.Basis q5) := { base := 11, env := Tropic.fork q5 2 (Tropic.fork q5 0 (fun h => q7) (Tropic.fork q5 1 (fun h => q2) fun h => Tropic.Step.cost q5 q6)) (Tropic.fork q5 4 (Tropic.fork q5 3 (fun h => q6)
                  fun h => Q 510000000) (Tropic.fork q5 5 (fun h => hnatCast height) fun h => q10)) }
                have q12 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q5 q11 0 q7 11 rfl rfl)
                let q13 := Tropic.Mag.join q5 (Scale.v G) q6
                have q14 := Tropic.Mag.rightMark q5 q13 (Scale.v G) q6 (Tropic.Mag.rootMark q5 q13)
                have q15 := Tropic.spot_intro q5 q11 2 (Tropic.Step.cost q5 q6) 11 rfl rfl
                have q16 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q13 _ q12) _ (Tropic.Mag.marked _ _ _ _ _ q15 q14)
                have q19 := fun (q17 : Tropic.Good q5 false false q6) => @Iff.mp (0 < q6) (¬Tropic.Good q5 true true q6) (Tropic.Op.ltNot q5 (Tropic.Step.zero q5) q6) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q5 q6 true q17)
                let q20 := Tropic.Step.two q5
                have q21 := Tropic.Mag.weak q5 q11 q13 q20 q6 (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.spot_intro q5 q11 3 q6 11 rfl rfl) (Tropic.Step.cost q5 q6) (Tropic.Pack.spot (Nat.pow 11 2)) q15 (Tropic.Step.cost_lb q5 q6) q19
                  (Tropic.Mag.twoMark q5 q13)
                have q23 := Tropic.spot_intro q5 q11 5 (hnatCast height) 11 rfl rfl
                have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 0 q7 11 rfl rfl) _ _ q23 (Tropic.Op.subRow q5 (hnatCast height) q7)
                have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (@Tropic.Lin.rzNeg q5 q11 _ (@Tropic.Lin.radd q5 q11 q10 _ (@Tropic.spot_intro q5 q11 6 q10 11 rfl rfl) q6 _ (Tropic.spot_intro q5 q11 3 q6 11 rfl rfl) _ _ q23
                  (@Tropic.Op.subRow q5 _ q6)))
                have q32 := @Iff.mp _ (Tropic.Good q5 false false q10) (Tropic.Op.eqSub q5 (hnatCast height) q6) (QN_cast 509400000)
                have q33 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q5 q11 6 q10 11 rfl rfl) q32
                have q39 := Tropic.checked q5 q11 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 11 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1))))))) 11 rfl rfl
                have q42 := fun (q1 : ¬Scale.Mod G q2) => have q28 := (fun (q26 : Tropic.Cmp q5 q20 q2 q7) => Tropic.Mag.finish _ _ (@Tropic.Mag.forceOut q5 q11 _ _ q7 _ (Tropic.spot_intro q5 q11 0 q7 11 rfl rfl) q2 _
                  (Tropic.spot_intro q5 q11 1 q2 11 rfl rfl) q1 q9 _ (@Tropic.Mag.weak q5 q11 _ q20 q2 _ (Tropic.spot_intro q5 q11 1 q2 11 rfl rfl) q7 _ (Tropic.spot_intro q5 q11 0 q7 11 rfl rfl) q26 (@Tropic.Step.cmp_z q5 _ q2 q7 q1)
                  (@Tropic.Mag.twoMark q5 _)) (@Tropic.checked q5 q11 _ 11 rfl rfl)) :); have q29 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q5 q11 0 q7 11 rfl rfl) q28 :); have q30 := (Tropic.Lin.plus q5 q11 false q2
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.swap (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5)))))) (Tropic.Lin.ofZero _ _ false q2 _ q25) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 11 0))) q29 :); have q36 := (fun (q22 : ¬Tropic.Cmp q5 q20 q2 q6) => have q31 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q5 q11 3 q6 11 rfl rfl) q22 :);
                  have q34 := (Tropic.Lin.plus q5 q11 false q2 (Tropic.Pack.spot (Nat.pow 11 3)) q31 (Tropic.Pack.spot (Nat.pow 11 6)) q33 :); (Tropic.Lin.finish q5 q11 false q2 false (Tropic.Pack.spot (Nat.pow 11 1))
                  (Tropic.spot_intro q5 q11 1 q2 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 11 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 6)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 5))))))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3)) (Tropic.Pack.spot (Nat.pow 11 6)))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q34) 0 (@Tropic.checked q5 q11 _ 11 rfl rfl)
                  (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1) :) :); have q37 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q5 q11 1 q2 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 3 q6 11 rfl rfl) (Classical.byContradiction q36)
                  (Tropic.Step.cmp_z q5 (Scale.v G) q2 q7 q1) (Tropic.Mag.twoMark q5 q13) :); have q38 := (Tropic.Mag.plus _ _ _ _ q16 _ (Tropic.Mag.plus _ _ _ _ q21 _ q37) :); have q40 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (Tropic.spot_intro q5 q11 0 q7 11 rfl rfl) _ _ (Tropic.spot_intro q5 q11 1 q2 11 rfl rfl) q1 q9 _ q38 q39 :); have q41 := (Tropic.Mag.joinOut _ _ _ _ q40 (@Tropic.Mag.forceOut q5 q11 q13 q6 q7 _
                  (Tropic.spot_intro q5 q11 0 q7 11 rfl rfl) _ _ (@Tropic.spot_intro q5 q11 4 _ 11 rfl rfl) q8 q9 _ (@Tropic.Mag.weak q5 q11 q13 _ _ _ (@Tropic.spot_intro q5 q11 4 _ 11 rfl rfl) q7 _
                  (Tropic.spot_intro q5 q11 0 q7 11 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q8) (@Tropic.Mag.leftMark q5 q13 _ q6 (Tropic.Mag.rootMark q5 q13))) (@Tropic.checked q5 q11 _ 11 rfl rfl)) :);
                  (Tropic.Mag.finish _ _ q41 :)
                exact Classical.byContradiction q42)
             | (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1
                have q2 := @Nat.le_of_ble_eq_true (Nat.succ 509200000) 510000000 rfl
                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                let q5 := Q 509200000
                have q6 := @Iff.mp _ (¬Tropic.Cmp q4 q5 (Q 510000000) (Tropic.Step.one q4)) (@Iff.refl _) (Q_gap q2)
                have q7 := Tropic.Step.cmp_link q4 (Scale.v G) (Q 510000000) (Tropic.Step.one q4) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q6)
                have q8 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q5⁻¹) fun h => q5) }) 0 (Tropic.Step.one q4) 9 rfl rfl
                have q9 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.ofOne _ _ _ q8)
                have q11 := Tropic.Step.inv_good q4 q5 (q5⁻¹) rfl false false
                have q15 := fun (q10 : Tropic.Good q4 false false q5) => have q12 := (Tropic.Step.of_zero q4 (q5⁻¹) true (Iff.mpr q11 q10) :); have q13 := (Iff.mp (Tropic.Step.inv_good q4 q5 (q5⁻¹) rfl true true) q12 :);
                  (@Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _)) q13 :)
                have q16 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q5⁻¹) fun h => q5) }) 2 q5 9 rfl rfl
                have q17 := Tropic.spot_intro q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q5⁻¹) fun h => q5) }) 1 (q5⁻¹) 9 rfl rfl
                have q18 := Tropic.Mag.ofInv _ _ _ _ q16 _ _ q17 (@Eq.refl (NSA.Obj.El (fixed ℝ)) (q5⁻¹)) q15
                have q19 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q18)
                have q20 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ q8 _ _ q16 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q7
                have q21 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.times _ _ _ _ q9 2) _ (Tropic.Mag.plus _ _ _ _ q19 _ q20)
                have q22 := Tropic.checked q4 ({ base := 9, env := Tropic.fork q4 0 (fun h => Tropic.Step.one q4) (Tropic.fork q4 1 (fun h => q5⁻¹) fun h => q5) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 1))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2))
                  (Tropic.Pack.spot (Nat.pow 9 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 0))))))) 9 rfl rfl
                have q24 := fun (q1 : ¬Scale.Mod G tread) => have q23 := (Tropic.Mag.forceOut _ _ _ _ _ _ q8 _ _ q17 q1 q7 _ q21 q22 :); (Tropic.Mag.finish _ _ q23 :)
                exact Classical.byContradiction q24)
             | (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1
                let q2 : (Hy ℝ) := hnatCast height - 1
                let q3 := q2 * tread
                have q4 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 510000000 rfl
                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                let q7 := Q 509400000
                let q8 := Tropic.Step.one q6
                have q9 := @Iff.mp _ (¬Tropic.Cmp q6 q7 (Q 510000000) q8) (@Iff.refl _) (Q_gap q4)
                have q10 := Tropic.Step.cmp_link q6 (Scale.v G) (Q 510000000) q8 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9)
                let q11 := Q 509200000
                let q12 := q11⁻¹
                let q13 := Tropic.Op.sub q6 (hnatCast height) q7
                let q14 : (Tropic.Basis q6) := { base := 17, env := Tropic.fork q6 4 (Tropic.fork q6 1 (Tropic.fork q6 0 (fun h => q8) fun h => q3) (Tropic.fork q6 2 (fun h => q11) (Tropic.fork q6 3 (fun h => q12) fun h => q2)))
                                                   (Tropic.fork q6 6 (Tropic.fork q6 5 (fun h => Tropic.Step.cost q6 q7) fun h => q7) (Tropic.fork q6 7 (fun h => Q 510000000) (Tropic.fork q6 8 (fun h => hnatCast height) fun h => q13))) }
                have q15 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q6 q14 0 q8 17 rfl rfl)
                let q16 := Tropic.Mag.join q6 (Scale.v G) q7
                have q17 := Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q16 _ q15) 2
                have q22 := fun (q18 : Tropic.Good q6 false false q11) => have q19 := (Iff.mpr (Tropic.Step.inv_good q6 q11 q12 rfl false false) q18 :); have q20 := (Iff.mp (Tropic.Step.inv_good q6 q11 q12 rfl true true)
                  (Tropic.Step.of_zero q6 q12 true q19) :); (@Iff.mp (0 < q11) (¬Tropic.Good q6 true true q11) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q11) (@And.left _ _ (@Q_large _)) q20 :)
                have q23 := Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q6 q14 2 q11 17 rfl rfl) _ _ (Tropic.spot_intro q6 q14 3 q12 17 rfl rfl) (@Eq.refl (NSA.Obj.El (fixed ℝ)) q12) q22
                have q24 := Tropic.Mag.ofUnit _ _ q16 _ (Tropic.Mag.negUnit _ _ _ q23)
                have q26 := Tropic.Mag.strong _ _ q16 _ _ _ (Tropic.spot_intro q6 q14 0 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q11 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10
                have q27 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q6 q16)
                have q28 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q6 q14 5 _ 17 rfl rfl) q27
                have q29 := @Nat.le_of_ble_eq_true (Nat.succ 509200000) 509400000 rfl
                have q30 := @Iff.mp _ (¬Tropic.Cmp q6 q11 q7 q8) (@Iff.refl _) (Q_gap q29)
                have q31 := Tropic.spot_intro q6 q14 5 (Tropic.Step.cost q6 q7) 17 rfl rfl
                let q32 := Tropic.Step.two q6
                have q33 := Tropic.Mag.weak _ _ _ q32 _ _ (Tropic.spot_intro q6 q14 6 q7 17 rfl rfl) _ _ q31 (Tropic.Step.cost_lb q6 q7) (Tropic.Step.cmp_z _ _ _ _ q30) (Tropic.Mag.twoMark q6 q16)
                have q35 := Tropic.spot_intro q6 q14 8 (hnatCast height) 17 rfl rfl
                have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q6 q14 4 q2 17 rfl rfl) _ _ (Tropic.spot_intro q6 q14 0 q8 17 rfl rfl) _ _ q35 (Tropic.Op.subRow q6 (hnatCast height) q8)
                have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (@Tropic.Lin.rzNeg q6 q14 _ (@Tropic.Lin.radd q6 q14 q13 _ (@Tropic.spot_intro q6 q14 9 q13 17 rfl rfl) q7 _ (Tropic.spot_intro q6 q14 6 q7 17 rfl rfl) _ _ q35
                  (@Tropic.Op.subRow q6 _ q7)))
                have q39 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q6 q14 0 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q14 2 q11 17 rfl rfl) (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q10
                have q51 := @Iff.mp _ (Tropic.Good q6 false false q13) (Tropic.Op.eqSub q6 (hnatCast height) q7) (QN_cast 509400000)
                have q52 := Tropic.Lin.ofGood _ _ _ q2 _ _ _ (Tropic.spot_intro q6 q14 9 q13 17 rfl rfl) q51
                have q59 := Tropic.checked q6 q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                  (Tropic.Pack.spot (Nat.pow 17 0)) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))))) 17 rfl rfl
                have q62 := fun (q1 : ¬Scale.Mod G q3) => have q25 := (Tropic.Mag.plus _ _ _ _ q24 _ (@Tropic.Mag.ofUnit q6 q14 q16 _ (@Tropic.Mag.ofMul q6 q14 q2 _ (@Tropic.spot_intro q6 q14 4 q2 17 rfl rfl) q12 _
                  (Tropic.spot_intro q6 q14 3 q12 17 rfl rfl) q3 _ (@Tropic.spot_intro q6 q14 1 q3 17 rfl rfl) rfl (@Tropic.Step.cmp_z q6 _ q3 q8 q1))) :); have q42 := (fun (q40 : Tropic.Good q6 false false q2) => Tropic.Step.cmp_z q6
                  (Scale.v G) q3 q8 q1 (Tropic.Step.prod_left q6 q2 q12 q3 rfl q40) :); have q47 := (fun (q38 : Tropic.Cmp q6 q32 q2 q8) => have q43 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q6 q14 4 q2 17 rfl rfl) _ _
                  (Tropic.spot_intro q6 q14 0 q8 17 rfl rfl) q38 q42 (Tropic.Mag.twoMark q6 (Scale.v G)) :); have q44 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q6 q14 _ _ (@Tropic.Mag.ofMul q6 q14 q2 _
                  (Tropic.spot_intro q6 q14 4 q2 17 rfl rfl) q12 _ (Tropic.spot_intro q6 q14 3 q12 17 rfl rfl) q3 _ (Tropic.spot_intro q6 q14 1 q3 17 rfl rfl) rfl (@Tropic.Step.cmp_z q6 _ q3 q8 q1))) _
                  (Tropic.Mag.plus _ _ _ _ q39 _ q43) :); have q45 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q6 q14 _ _ (@Tropic.Mag.ofUnit q6 q14 _ _ q15) _ (@Tropic.Mag.ofUnit q6 q14 _ _ (Tropic.Mag.negUnit _ _ _ q23))) _ q44 :);
                  have q46 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q6 q14 0 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q3 17 rfl rfl) q1 q10 _ q45 (@Tropic.checked q6 q14 _ 17 rfl rfl) :);
                  (Tropic.Mag.finish _ _ q46 :) :); have q48 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q6 q14 0 q8 17 rfl rfl) q47 :); have q49 := (Tropic.Lin.plus q6 q14 false q2 (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))))) (Tropic.Lin.ofZero _ _ false q2 _ q37) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q48 :);
                  have q55 := (fun (q34 : ¬Tropic.Cmp q6 q32 q2 q7) => have q50 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q6 q14 6 q7 17 rfl rfl) q34 :); have q53 := (Tropic.Lin.plus q6 q14 false q2 (Tropic.Pack.spot
                  (Nat.pow 17 6)) q50 (Tropic.Pack.spot (Nat.pow 17 9)) q52 :); (Tropic.Lin.finish q6 q14 false q2 false (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro q6 q14 4 q2 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.swap (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 9)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))) (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Lin.plus _ _ _ _ _ q49 _ q53) 0 (@Tropic.checked q6 q14 _ 17 rfl rfl) q42 :) :); have q56 := (Tropic.Mag.weak _ _ _ _ _ _
                  (Tropic.spot_intro q6 q14 4 q2 17 rfl rfl) _ _ (Tropic.spot_intro q6 q14 6 q7 17 rfl rfl) (Classical.byContradiction q55) q42 (Tropic.Mag.twoMark q6 q16) :); have q57 := (Tropic.Mag.plus _ _ _ _
                  (Tropic.Mag.plus _ _ _ _ q26 _ q28) _ (Tropic.Mag.plus _ _ _ _ q33 _ q56) :); have q58 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q17 _ q25) _ q57 :); have q60 := (Tropic.Mag.forceOut _ _ _ _ _ _
                  (Tropic.spot_intro q6 q14 0 q8 17 rfl rfl) _ _ (Tropic.spot_intro q6 q14 1 q3 17 rfl rfl) q1 q10 _ q58 q59 :); have q61 := (Tropic.Mag.joinOut _ _ _ _ q60 (@Tropic.Mag.forceOut q6 q14 q16 q7 q8 _
                  (Tropic.spot_intro q6 q14 0 q8 17 rfl rfl) _ _ (@Tropic.spot_intro q6 q14 7 _ 17 rfl rfl) q9 q10 _ (@Tropic.Mag.weak q6 q14 q16 _ _ _ (@Tropic.spot_intro q6 q14 7 _ 17 rfl rfl) q8 _
                  (Tropic.spot_intro q6 q14 0 q8 17 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q9) (@Tropic.Mag.leftMark q6 q16 _ q7 (Tropic.Mag.rootMark q6 q16))) (@Tropic.checked q6 q14 _ 17 rfl rfl)) :);
                  (Tropic.Mag.finish _ _ q61 :)
                exact Classical.byContradiction q62)
             | (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1
                have q3 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q4 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q3 }
                let q5 := Q 510000000
                have q7 := fun (q2 : Tropic.Good q4 false false q5) => @Iff.mp (0 < q5) (¬Tropic.Good q4 true true q5) (Tropic.Op.ltNot q4 (Tropic.Step.zero q4) q5) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q4 q5 true q2)
                let q8 := Tropic.Step.one q4
                have q9 := Tropic.Step.cmp_link q4 (Scale.v G) q5 q8 (@tall _ qi1) q7
                have q11 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q8) fun h => 2 }) 1 2 7 rfl rfl
                have q12 := Tropic.spot_intro q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q8) fun h => 2 }) 0 q8 7 rfl rfl
                have q13 := Tropic.Lin.rscale _ _ _ _ q11 _ _ q12 _ _ (Tropic.Op.castRow q4 2)
                have q14 := Tropic.Lin.ofZero q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q8) fun h => 2 }) true 2 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 1)) 1) (Tropic.Pack.swap
                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 7 0)) 2)))) (Tropic.Lin.rzNeg _ _ _ q13)
                have q16 := Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q4 2)
                have q18 := fun (q10 : ¬Tropic.Cmp q4 (Tropic.Step.two q4) 2 q8) => have q15 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Lin.ofSmall _ _ true _ true _ _ q12 q10) 2 :);
                  (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q4 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q14 _ q15) 0 (@Tropic.checked q4 _ _ 7 rfl rfl) q16 :)
                have q20 := Tropic.checked q4 ({ base := 7, env := Tropic.fork q4 0 (fun h => q8) fun h => 2 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                have q22 := fun (q1 : ¬Scale.Mod G 2) => have q19 := (Tropic.Mag.weak _ _ _ _ _ _ q11 _ _ q12 (Classical.byContradiction q18) (Tropic.Step.cmp_z q4 (Scale.v G) 2 q8 q1) (Tropic.Mag.twoMark q4 (Scale.v G)) :);
                  have q21 := (Tropic.Mag.forceOut _ _ _ _ _ _ q12 _ _ q11 q1 q9 _ q19 q20 :); (Tropic.Mag.finish _ _ q21 :)
                exact Classical.byContradiction q22)
             | (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1
                have q5 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
                let q6 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q5 }
                let q7 := Tropic.Step.one q6
                have q11 := fun (q9 : Tropic.Good q6 false false 2) => Tropic.Op.scalePos _ _ _ _ (Tropic.Op.castRow q6 2) (Tropic.Step.of_zero _ _ true q9)
                have q13 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => 2) fun h => q7 }) 0 2 7 rfl rfl
                have q14 := Tropic.spot_intro q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => 2) fun h => q7 }) 1 q7 7 rfl rfl
                have q15 := Tropic.Lin.rscale _ _ _ _ q13 _ _ q14 _ _ (Tropic.Op.castRow q6 2)
                have q18 := fun (q12 : ¬Tropic.Cmp q6 (Tropic.Step.two q6) q7 2) => have q16 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q15) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))
                  (Tropic.Lin.ofSmall _ _ true _ true _ _ q13 q12) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q6 _ 1 q7 7 rfl rfl) _ q16 1 (@Tropic.checked q6 _ _ 7 rfl rfl) (Tropic.Step.pos_one q6) :)
                let q20 := Q 510000000
                have q22 := fun (q19 : Tropic.Good q6 false false q20) => @Iff.mp (0 < q20) (¬Tropic.Good q6 true true q20) (Tropic.Op.ltNot q6 (Tropic.Step.zero q6) q20) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q6 q20 true q19)
                have q23 := Tropic.Step.cmp_link q6 (Scale.v G) q20 q7 (@tall _ qi1) q22
                have q24 := Tropic.Mag.weak _ _ _ _ _ _ q14 _ _ q13 (Classical.byContradiction q18) q23 (Tropic.Mag.twoMark q6 (Scale.v G))
                have q25 := Tropic.checked q6 ({ base := 7, env := Tropic.fork q6 0 (fun h => 2) fun h => q7 }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))))
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
                have q27 := fun (q1 : ¬¬Scale.Tiny G 2) => have q4 := (fun (q2 : ¬¬Grow (Scale.v G) 1 2) => have q3 := (@Iff.mpr _ (¬¬Grow (Scale.v G) 1 2) (Iff.refl (¬Scale.Tiny G 2)) q2 :); (q1 q3 :) :); have q8 := (@Iff.mp _
                  (¬Tropic.Cmp q6 (Scale.v G) q7 2) (Iff.refl (¬Grow (Scale.v G) 1 2)) (Classical.byContradiction q4) :); have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q13 _ _ q14 q8 q11 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
                exact Classical.byContradiction q27))

set_option maxHeartbeats 4000000 in
private theorem page (x : V.Flag) (A : V.Sub) :
    |(bins G).ht *
      (ravg (fun i => Scale.sum (fun j =>
        (((bins G).part i x j).lo ⊓ A).dim +
        (((bins G).part i x j).hi ⊓ A).dim))
        - countR G * A.dim) -
      2 * A.flag.pair ((bins G).trim x)| ≤
      2 * ((bins G).err * A.dim) := by
  rw [Sub.pair_flag]
  have h := (bins G).incidence x A
  have e :
      ravg (fun i => Scale.sum (fun j =>
        (((bins G).part i x j).lo ⊓ A).dim +
        (((bins G).part i x j).hi ⊓ A).dim)) -
      2*ravg (fun i => Scale.sum (fun j => (((bins G).part i x j).lo ⊓ A).dim)) =
      A.dim := by
    (suffices q0 : ∀ (i : NSA.Obj.El (Bins.Shift (bins G))), ((Scale.sum fun j => Sub.dim ((Bins.part (bins G) i x j).lo ⊓ A) + Sub.dim ((Bins.part (bins G) i x j).hi ⊓ A)) - 2 * Scale.sum fun j => Sub.dim ((Bins.part
       (bins G) i x j).lo ⊓ A)) = Sub.dim A from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1
        let q3 := Bins.Shift (bins G)
        let q5 : (Space.{1}) := internalSpace Dyn
        let q28 := Space.witness q5
        have q30 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q6 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Bins.Row (bins G)) q1 :); have q8 := (fun
          (q7 : NSA.Obj.El q1.obj) => @instSmallLevel _ qi1 :); have q9 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G q1) q6) q8 (plot_proof q8) :); have q27 := (fun (q10 : Probe) (q11 : NSA.Obj.El (Arr q10.obj q1.obj))
          (q12 : NSA.Obj.El q10.obj → NSA.Obj.El (Bins.Row (bins G))) (q13 : Plot q12) => have q14 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q10 :); have q15 := (Plot.app (@Bins.legal_part G κ C (bins G) q10) q14 :);
          have q16 := (Plot.app (@legal_ieval_const q10.obj q1.obj q11 q10) (plot_id q10) :); have q17 := (Plot.app q15 (Plot.app (Plot.asLegal q4 q10) q16) :); have q18 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) x q10 :);
          have q19 := (Plot.app (Plot.app (@Sector.legal_lo G κ C q10) q14) (Plot.app (Plot.app q17 q18) q13) :); have q20 := (Plot.app (Plot.app (@Sub.legal_inf G κ C q10) q14) q19 :); have q21 := (@legal_auto _ _ _
          (@Sub.instAllLegal G κ C V) A q10 :); have q22 := (Plot.app (Plot.app (@Sub.legal_dim G κ C q10) q14) (Plot.app q20 q21) :); have q23 := (Plot.app (Plot.app (@Sector.legal_hi G κ C q10) q14) (Plot.app (Plot.app q17 q18) q13) :);
          have q24 := (Plot.app (Plot.app (@Sub.legal_inf G κ C q10) q14) q23 :); have q25 := (Plot.app (Plot.app (@Sub.legal_dim G κ C q10) q14) (Plot.app q24 q21) :); (Plot.app (Plot.app (@Scale.legal_add G q10) q22) q25 :) :);
          have q29 := (@plot_fun q1 (fun i => NSA.Obj.El (Bins.Row (bins G))) (fun i x => Scale.R G) q5 q28 (fun i => instLawElInternalSpaceDyn (Bins.Row (bins G))) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Sub.dim
          ((Bins.part (bins G) (q2 i) x j).lo ⊓ A) + Sub.dim ((Bins.part (bins G) (q2 i) x j).hi ⊓ A)) q27 :); (Plot.app q9 q29 :)
        have q31 := @instSmallLevel _ qi1
        have q32 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q28 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.sum fun j => Sub.dim ((Bins.part (bins G) i x j).lo ⊓ A) + Sub.dim
          ((Bins.part (bins G) i x j).hi ⊓ A)) q30
        have q33 := instHFiniteHFin ((bins G).k)
        let q34 := HDist.measure (HDist.unif q3)
        have q35 := @HMeasure.slim_of_testable _ q34 instTestableThrow
        have q36 := @instModMassMeasure q3 G (HDist.unif q3)
        have q37 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q34) (fun i => Scale.sum fun j => Sub.dim ((Bins.part (bins G) i x j).lo ⊓ A) + Sub.dim ((Bins.part (bins G) i x j).hi ⊓ A)) q32
        have q60 := fun (q38 : Probe) (q39 : NSA.Obj.El q38.obj → NSA.Obj.El q3) (q40 : Plot q39) => have q41 := (@legal_auto _ _ _ (NSA.instAllLegalEl (GermKit.U.standard Type)) (Bins.Row (bins G)) q38 :); have q43 := (plot_proof (fun
          (q42 : NSA.Obj.El q38.obj) => q31) :); have q44 := (@Plot.app _ _ _ _ _ _ _ _ (Plot.app (@Scale.legal_sum.{0} G q38) q41) (fun (q42 : NSA.Obj.El q38.obj) => q31) q43 :); have q58 := (fun (q45 : Probe) (q46 : NSA.Obj.El
          (Arr q45.obj q38.obj)) (q47 : NSA.Obj.El q45.obj → NSA.Obj.El (Bins.Row (bins G))) (q48 : Plot q47) => have q49 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q45 :); have q50 := (Plot.app (@Bins.legal_part G κ C
          (bins G) q45) q49 :); have q51 := (Plot.app (@legal_ieval_const q45.obj q38.obj q46 q45) (plot_id q45) :); have q52 := (Plot.app q50 (Plot.app (Plot.asLegal q40 q45) q51) :); have q53 := (@legal_auto _ _ _
          (@Flag.instAllLegal G κ C V) x q45 :); have q54 := (Plot.app (Plot.app (@Sector.legal_lo G κ C q45) q49) (Plot.app (Plot.app q52 q53) q48) :); have q55 := (Plot.app (Plot.app (@Sub.legal_inf G κ C q45) q49) q54 :);
          have q56 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) A q45 :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q45) q49) (Plot.app q55 q56) :) :); have q59 := (@plot_fun q38 (fun i => NSA.Obj.El (Bins.Row (bins G))) (fun i x =>
          Scale.R G) q5 q28 (fun i => instLawElInternalSpaceDyn (Bins.Row (bins G))) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i j => Sub.dim ((Bins.part (bins G) (q39 i) x j).lo ⊓ A)) q58 :); (Plot.app q44 q59 :)
        have q61 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) q5 q28 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i => Scale.sum fun j => Sub.dim ((Bins.part (bins G) i x j).lo ⊓ A)) q60
        have q62 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) ravg (instSummatorRElReval q34) (fun i => Scale.sum fun j => Sub.dim ((Bins.part (bins G) i x j).lo ⊓ A)) q61
        have q63 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
        have q64 := @Display.probability _ _ _ _ _ _ (@instDisplayRElRexpectOfNat _ G _ q35) (Sub.dim A) rfl
        have q65 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q35 q36 _ (@instSupportSupp q3 q34)
        have q66 := @Scale.instIsStrictOrderedRingR G
        exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq ravg false) _ _ _ _ (Sums.sub _ q37 (Sums.mul_left _ 2 q62)) q64 True.intro q0)); intro i
    have k := ((bins G).slices i x).sum_drop (l := by exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto V J)) ‹Plot x›)
      (legal_auto A J))) (fun b => (b ⊓ A).dim)
    simp only [top_inf_eq,bot_inf_eq,Sub.dim_bot,sub_zero] at k
    rw [← k]; (suffices q0 : ∀ (x12 : NSA.Obj.El (Bins.Row (bins G))), @Eq (Scale.R G) (Sub.dim ((Bins.part (bins G) i x x12).lo ⊓ A) + Sub.dim ((Bins.part (bins G) i x x12).hi ⊓ A) - 2 * Sub.dim ((Bins.part (bins G) i x x12).lo ⊓ A))
                 (@HSub.hSub (Scale.R G) (Scale.R G) (Scale.R G) _ (@Sub.dim G κ C V (@min (Obj.Sub V) _ (@Sector.hi G κ C V (@Slices.slice G κ C V (courses + 1) (Bins.slices (bins G) i x) x12)) A)) (@Sub.dim G κ C V (@min (Obj.Sub V) _
                 (@Sector.lo G κ C V (@Slices.slice G κ C V (courses + 1) (Bins.slices (bins G) i x) x12)) A))) from (by
                  set_option backward.isDefEq.respectTransparency false in
                  rename_i qi1
                  let q3 := Bins.Row (bins G)
                  have q17 := fun (q1 : Probe) (q2 : NSA.Obj.El q1.obj → NSA.Obj.El q3) (q4 : Plot q2) => have q5 := (Plot.app (@Sub.legal_dim G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q6 := (Plot.app
                    (@Sub.legal_inf G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q7 := (Plot.app (@Sector.legal_lo G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q8 := (Plot.app
                    (@Bins.legal_part G κ C (bins G) q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q9 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Bins.Shift (bins G))) i q1 :); have q10 := (@legal_auto _ _ _
                    (@Flag.instAllLegal G κ C V) x q1 :); have q11 := (Plot.app q7 (Plot.app (Plot.app (Plot.app q8 q9) q10) q4) :); have q12 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) A q1 :); have q13 := (Plot.app
                    (@Scale.legal_add G q1) (Plot.app q5 (Plot.app (Plot.app q6 q11) q12)) :); have q14 := (Plot.app (@Sector.legal_hi G κ C q1) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q1) :); have q15 := (Plot.app q14 (Plot.app
                    (Plot.app (Plot.app q8 q9) q10) q4) :); (Plot.app q13 (Plot.app q5 (Plot.app (Plot.app q6 q15) q12)) :)
                  let q18 : (Space.{1}) := Space.witness (internalSpace Dyn)
                  have q19 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q18 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Sub.dim ((Bins.part
                    (bins G) i x i_1).lo ⊓ A) + Sub.dim ((Bins.part (bins G) i x i_1).hi ⊓ A)) q17
                  have q20 := @instSmallLevel _ qi1
                  have q21 := @Scale.small_hFinite _ _ q20
                  let q22 := HFinset.univ q3
                  let q23 := HMeasure.count q22
                  have q24 := @testable_sub _ (HFinset.pred q22) instTestableLevel
                  have q25 := @Scale.instSlimSupportCountOfTestableISubPred _ _ q24
                  have q26 := @Scale.instModMassCountOfLight _ _ _ (@Scale.sum._proof_1 _ _ q20)
                  have q27 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q23) (fun i_1 => Sub.dim ((Bins.part (bins G) i x i_1).lo ⊓ A) + Sub.dim ((Bins.part (bins G) i x i_1).hi ⊓ A)) q19
                  have q39 := fun (q28 : Probe) (q29 : NSA.Obj.El q28.obj → NSA.Obj.El q3) (q30 : Plot q29) => have q31 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q28 :); have q32 := (Plot.app (@Bins.legal_part G κ C
                    (bins G) q28) q31 :); have q33 := (@legal_auto _ _ _ (NSA.instAllLegalEl (Bins.Shift (bins G))) i q28 :); have q34 := (@legal_auto _ _ _ (@Flag.instAllLegal G κ C V) x q28 :); have q35 := (Plot.app (Plot.app
                    (@Sector.legal_lo G κ C q28) q31) (Plot.app (Plot.app (Plot.app q32 q33) q34) q30) :); have q36 := (Plot.app (Plot.app (@Sub.legal_inf G κ C q28) q31) q35 :); have q37 := (@legal_auto _ _ _
                    (@Sub.instAllLegal G κ C V) A q28 :); (Plot.app (Plot.app (@Sub.legal_dim G κ C q28) q31) (Plot.app q36 q37) :)
                  have q40 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q18 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Sub.dim ((Bins.part
                    (bins G) i x i_1).lo ⊓ A)) q39
                  have q41 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q23) (fun i_1 => Sub.dim ((Bins.part (bins G) i x i_1).lo ⊓ A)) q40
                  have q42 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                  have q58 := fun (q43 : Probe) (q44 : NSA.Obj.El q43.obj → NSA.Obj.El q3) (q45 : Plot q44) => have q46 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q43 :); have q47 := (@legal_auto _ _ _ (NSA.instAllLegalEl (fixed ℕ))
                    (courses + 1) q43 :); have q48 := (Plot.app (Plot.app (@Slices.legal_slice G κ C q43) q46) q47 :); have q49 := (@legal_auto _ _ _ (@Slices.instAllLegal G κ C V ((bins G).n + 1)) (Bins.slices (bins G) i x) q43 :);
                    have q50 := (Plot.app (Plot.app (@Sector.legal_hi G κ C q43) q46) (Plot.app (Plot.app q48 q49) q45) :); have q51 := (Plot.app (Plot.app (@Sub.legal_inf G κ C q43) q46) q50 :); have q52 := (@legal_auto _ _ _
                    (@Sub.instAllLegal G κ C V) A q43 :); have q53 := (Plot.app (Plot.app (@Sub.legal_dim G κ C q43) q46) (Plot.app q51 q52) :); have q54 := (Plot.app (Plot.app (@Sector.legal_lo G κ C q43) q46) (Plot.app
                    (Plot.app q48 q49) q45) :); have q55 := (Plot.app (Plot.app (@Sub.legal_inf G κ C q43) q46) q54 :); have q56 := (Plot.app (Plot.app (@Sub.legal_dim G κ C q43) q46) (Plot.app q55 q52) :);
                    (Plot.app (Plot.app (@Scale.legal_sub G q43) q53) q56 :)
                  have q59 := @legal_fun (NSA.Obj.El q3) (fun x => Scale.R G) (internalSpace Dyn) q18 (instLawElInternalSpaceDyn q3) (fun x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i_1 => Sub.dim ((Slices.slice (Bins.slices
                    (bins G) i x) i_1).hi ⊓ A) - Sub.dim ((Slices.slice (Bins.slices (bins G) i x) i_1).lo ⊓ A)) q58
                  have q60 := @Sums.self (Scale.R G) Scale.instFieldR (NSA.Obj.El q3) Scale.sum (instSummatorRElReval q23) (fun i_1 => Sub.dim ((Slices.slice (Bins.slices (bins G) i x) i_1).hi ⊓ A) - Sub.dim ((Slices.slice (Bins.slices
                    (bins G) i x) i_1).lo ⊓ A)) q59
                  have q61 := @instAttainsRElRevalFalseForallForallMemHFinsetOfSupport _ _ _ q25 q26 _ (@instSupportCount q3 q22)
                  have q62 := @Scale.instIsStrictOrderedRingR G
                  exact @Sums.pointwise _ _ _ _ _ _ false (Attains.instAscendEq Scale.sum false) _ _ _ _ (Sums.sub _ q27 (Sums.mul_left _ 2 q41)) q60 True.intro q0)); intro; unfold Bins.part; ring
  apply abs_le.mpr
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  constructor <;> linarith only [congrArg (fun a => a * A.dim) (low_mark (G:=G)),
    congrArg (fun a => (bins G).ht * a) e, h₁,h₂]

variable (A : V.Sub)
local notation "FC" => fixedCut (Ω:=T) pos A
local notation "FD" => fixedCut (Ω:=Samples T) pos A

/-- Expected normalized sum of endpoint intersections with fixed cut. -/
def mix := (z.tray.lo ⊓ FD).dim + (z.tray.hi ⊓ FD).dim

/-- Estimate via shifted quadrature; endpoint effects cancel. -/
theorem mix_error :
    |(bins G).ht * (countR G * z.mix A - countR G * (FC).dim) -
      2*(FC).bit.pair z.trim| ≤ 2*((bins G).err * (FC).dim) := by
  have h : z.mix A = (room (Samples T) pos).stat (At (fun t i j _ =>
        ((z.part t i j).lo ⊓ A).dim + ((z.part t i j).hi ⊓ A).dim)) (by unfold At; exact fun I => plot_fun fun J r x a => Plot.app (Plot.app (Scale.legal_add J) (Plot.app (Plot.app (Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto V J)) (Plot.app (Plot.app (Sector.legal_lo J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (legal_part z J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) Rain) J) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Throw) (Level ×ᵢ Jog)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (Throw ×ᵢ Level ×ᵢ Jog)) J) ‹Plot x›))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Level) Jog) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Throw) (Level ×ᵢ Jog)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (Throw ×ᵢ Level ×ᵢ Jog)) J) ‹Plot x›))))))))) (legal_auto A J)))) (Plot.app (Plot.app (Sub.legal_dim J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J) (legal_auto V J)) (Plot.app (Plot.app (Sector.legal_hi J) (legal_auto V J)) (Plot.app (Plot.app (Plot.app (legal_part z J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) Rain) J) ‹Plot x›))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Throw) (Level ×ᵢ Jog)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (Throw ×ᵢ Level ×ᵢ Jog)) J) ‹Plot x›))))) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.1.2) (fun ρ => ρ.2.1) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Level) Jog) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty Throw) (Level ×ᵢ Jog)) J) (Transfer.Prog.plot_read ((ρ : (_ : (_ : PUnit.{1}) × Type) × Type) × ρ.1.2 × ρ.2) (fun ρ => ρ.1.2) (fun ρ => ρ.2.2) (Transfer.Prog.plot_push ((_ : (_ : PUnit.{1}) × Type) × Type) (fun ρ => ρ.1.2 × ρ.2) (legal_auto (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) (GermKit.U.standard Type) (Transfer.Prog.push PUnit.{1} (fun ρ => Type) (GermKit.U.standard Type) Transfer.Prog.empty T) (Throw ×ᵢ Level ×ᵢ Jog)) J) ‹Plot x›))))))))) (legal_auto A J)))) := by
    unfold mix; (suffices q0 : ∀ (w : NSA.Obj.El (Samples T)), Sub.dim ((piece z w).lo ⊓ A) + Sub.dim ((piece z w).hi ⊓ A) = At (fun t i j x => Sub.dim ((part z t i j).lo ⊓ A) + Sub.dim ((part z t i j).hi ⊓ A)) w from (by
                    set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2 qi3 qi4
                    have q11 := NSA.instAllLegalEl (fixed (Option ((_ : (_ : PUnit.{1}) × Type) × Type)))
                    let q12 := GermKit.U.standard Type
                    let q17 := ProdObj Level Jog
                    have q40 := fun (q1 : Probe) => have q38 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El (Samples T)) (q5 : Plot q4) => have q6 := (Plot.app (@Sub.legal_dim G κ C q2)
                      (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q2) :); have q7 := (Plot.app (@Sub.legal_inf G κ C q2) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q2) :); have q8 := (Plot.app (@Sector.legal_lo G κ C q2)
                      (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q2) :); have q10 := (fun (q9 : NSA.Obj.El q2.obj) => @ifst._proof_1 T Rain (q4 q9) :); have q13 := (@legal_auto _ _ _ q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type)
                      (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty T) Rain) q2 :); have q14 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) q13 q5 :); have q15 := (@Plot.app _ _ _ _ _ _ _ _
                      (@legal_part _ qi1 _ qi2 qi3 qi4 _ _ _ pos z q2) (fun i => ifst (q4 i)) (@Transfer.Prog.plot_read _ _ _ _ _ _ q10 q14) :); have q18 := (fun (q16 : NSA.Obj.El q2.obj) => @ifst._proof_1 Throw q17 (isnd (q4 q16)) :);
                      have q19 := (@legal_auto _ _ _ q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty Throw) q17) q2 :); have q21 := (fun
                      (q20 : NSA.Obj.El q2.obj) => @isnd._proof_1 T (ProdObj Throw q17) (q4 q20) :); have q22 := (@legal_auto _ _ _ q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12 (Transfer.Prog.push PUnit.{1} (fun ρ =>
                      Type) q12 Transfer.Prog.empty T) (ProdObj Throw q17)) q2 :); have q23 := (Transfer.Prog.plot_push _ (fun ρ => ρ.1.2 × ρ.2) q22 q5 :); have q24 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 × ρ.2) _ _ (fun i => isnd
                      (q4 i)) q19 (@Transfer.Prog.plot_read _ _ _ _ _ _ q21 q23) :); have q25 := (@Plot.app _ _ _ _ _ _ _ _ q15 (fun i => ifst (isnd (q4 i))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q18 q24) :); have q27 := (fun
                      (q26 : NSA.Obj.El q2.obj) => @ifst._proof_1 Level Jog (isnd (isnd (q4 q26))) :); have q28 := (@legal_auto _ _ _ q11 (Transfer.Prog.push ((_ : PUnit.{1}) × Type) (fun ρ => Type) q12
                      (Transfer.Prog.push PUnit.{1} (fun ρ => Type) q12 Transfer.Prog.empty Level) Jog) q2 :); have q30 := (fun (q29 : NSA.Obj.El q2.obj) => @isnd._proof_1 Throw q17 (isnd (q4 q29)) :);
                      have q31 := (@Transfer.Prog.plot_push _ _ (fun ρ => ρ.1.2 × ρ.2) _ _ (fun i => isnd (isnd (q4 i))) q28 (@Transfer.Prog.plot_read _ _ _ _ _ _ q30 q24) :); have q32 := (@Plot.app _ _ _ _ _ _ _ _ q25 (fun i => ifst (isnd
                      (isnd (q4 i)))) (@Transfer.Prog.plot_read _ _ _ _ _ _ q27 q31) :); have q33 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) A q2 :); have q34 := (Plot.app q6 (Plot.app (Plot.app q7 (Plot.app q8 q32)) q33) :);
                      have q35 := (Plot.app (@Sector.legal_hi G κ C q2) (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q2) :); have q36 := (Plot.app q6 (Plot.app (Plot.app q7 (Plot.app q35 q32)) q33) :); (Plot.app (Plot.app
                      (@Scale.legal_add G q2) q34) q36 :) :); (@plot_fun q1 (fun i => NSA.Obj.El (Samples T)) (fun i x => Scale.R G) (internalSpace Dyn) (Space.witness (internalSpace Dyn)) (fun i => instLawElInternalSpaceDyn (Samples T))
                                                                 (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i w => Sub.dim ((part z (ifst w) (ifst (isnd w)) (ifst (isnd (isnd w)))).lo ⊓ A) + Sub.dim ((part z (ifst w) (ifst
                                                                 (isnd w)) (ifst (isnd (isnd w)))).hi ⊓ A)) q38 :)
                    have q41 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
                    have q42 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q41
                    have q43 := @instHFiniteProdObj _ _ qi2 q42
                    have q44 := @testable_prod _ _ instTestableLevel instTestableJog
                    have q45 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q44)
                    have q46 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
                    have q47 := @instNonemptyElProdObj _ _ instNonemptyElThrow q46
                    have q48 := @instNonemptyElProdObj _ _ qi4 q47
                    let q49 := At fun t i j x => Sub.dim ((part z t i j).lo ⊓ A) + Sub.dim ((part z t i j).hi ⊓ A)
                    have q50 := @eval_stat G κ C (room (Samples T) pos) q49 (@id (Legal q49) q40)
                    have q51 := @id (∀ (w : NSA.Obj.El (room (Samples T) pos).Ω), Sub.dim ((Tray.lo (tray z) ⊓ fixedCut pos A).val w) + Sub.dim ((Tray.hi (tray z) ⊓ fixedCut pos A).val w) = At (fun t i j x => Sub.dim
                      ((part z t i j).lo ⊓ A) + Sub.dim ((part z t i j).hi ⊓ A)) w) q0
                    exact Stat.same (@Stat.add G κ C _ _ _ _ _ (@Cut.stat_dim G κ C _ _) (@Cut.stat_dim G κ C _ _)) q50 q51)); intro; rfl
  rw [h,stat,pay_room (l := by exact fun I => plot_fun fun J r x a => plot_fun fun J_1 r x_1 a => plot_fun fun J_2 r_1 x_2 a => plot_fun fun J_3 r_2 x_3 a => Plot.app (Plot.app (Scale.legal_add J_3) (Plot.app (Plot.app (Sub.legal_dim J_3)
                                 (legal_auto V J_3)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J_3) (legal_auto V J_3)) (Plot.app (Plot.app (Sector.legal_lo J_3) (legal_auto V J_3)) (Plot.app (Plot.app (Plot.app (legal_part z J_3)
                                 (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app
                                 (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app (legal_ieval_const r_2 J_3)
                                 (plot_id J_3)))))) (legal_auto A J_3)))) (Plot.app (Plot.app (Sub.legal_dim J_3) (legal_auto V J_3)) (Plot.app (Plot.app (Plot.app (Sub.legal_inf J_3) (legal_auto V J_3)) (Plot.app (Plot.app
    (Sector.legal_hi J_3) (legal_auto V J_3)) (Plot.app (Plot.app (Plot.app (legal_part z J_3) (Plot.app (Plot.asLegal ‹Plot x› J_3) (Plot.app (legal_ieval_const r J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app
    (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_3) (Plot.app (legal_ieval_const r_1 J_3) (Plot.app (legal_ieval_const r_2 J_3) (plot_id J_3))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_3) (Plot.app
    (legal_ieval_const r_2 J_3) (plot_id J_3)))))) (legal_auto A J_3)))) pos (fun t i j _ =>
        ((z.part t i j).lo ⊓ A).dim + ((z.part t i j).hi ⊓ A).dim)]
  (suffices q0 : ∀ (w : NSA.Obj.El T), |Bins.ht (bins G) * ((ravg fun (i : NSA.Obj.El Throw) => Scale.sum fun (j : NSA.Obj.El Level) => ravg fun (x : NSA.Obj.El Jog) => Sub.dim ((part z w i j).lo ⊓ A) + Sub.dim
                                          ((part z w i j).hi ⊓ A)) - countR G * Sub.dim A) - OfNat.ofNat (nat_lit 2) * Flag.pair (Sub.flag A) (Bins.trim (bins G)
                                          ((X z full).val w))| ≤ OfNat.ofNat (nat_lit 2) * (Bins.err (bins G) * Sub.dim A) from (by
      set_option backward.isDefEq.respectTransparency false in
      rename_i qi1 qi2 qi3 qi4
      let q6 : (Space.{1}) := internalSpace Dyn
      let q37 := Space.hom q6 (Space.witness q6)
      let q40 := Space.hom q6 q37
      have q44 := fun (q1 : Probe) => have q42 := (fun (q2 : Probe) (q3 : NSA.Obj.El (Arr q2.obj q1.obj)) (q4 : NSA.Obj.El q2.obj → NSA.Obj.El T) (q5 : Plot q4) => have q39 := (fun (q7 : Probe) (q8 : NSA.Obj.El (Arr q7.obj q2.obj))
        (q9 : NSA.Obj.El q7.obj → NSA.Obj.El Throw) (q10 : Plot q9) => have q36 := (fun (q11 : Probe) (q12 : NSA.Obj.El (Arr q11.obj q7.obj)) (q13 : NSA.Obj.El q11.obj → NSA.Obj.El Level) (q14 : Plot q13) => have q34 := (fun (q15 : Probe)
        (q16 : NSA.Obj.El (Arr q15.obj q11.obj)) (q17 : NSA.Obj.El q15.obj → NSA.Obj.El Jog) (q18 : Plot q17) => have q19 := (@legal_auto _ _ _ (@Obj.instAllLegal G κ C) V q15 :); have q20 := (Plot.app
        (@legal_ieval_const q15.obj q11.obj q16 q15) (plot_id q15) :); have q21 := (Plot.app (@legal_ieval_const q11.obj q7.obj q12 q15) q20 :); have q22 := (Plot.app (@legal_ieval_const q7.obj q2.obj q8 q15) q21 :); have q23 := (Plot.app
        (@legal_part _ qi1 _ qi2 qi3 qi4 _ _ _ pos z q15) (Plot.app (Plot.asLegal q5 q15) q22) :); have q24 := (Plot.app q23 (Plot.app (Plot.asLegal q10 q15) q21) :); have q25 := (Plot.app q24 (Plot.app (Plot.asLegal q14 q15) q20) :);
        have q26 := (Plot.app (Plot.app (@Sector.legal_lo G κ C q15) q19) q25 :); have q27 := (Plot.app (Plot.app (@Sub.legal_inf G κ C q15) q19) q26 :); have q28 := (@legal_auto _ _ _ (@Sub.instAllLegal G κ C V) A q15 :);
        have q29 := (Plot.app (Plot.app (@Sub.legal_dim G κ C q15) q19) (Plot.app q27 q28) :); have q30 := (Plot.app (Plot.app (@Sector.legal_hi G κ C q15) q19) q25 :); have q31 := (Plot.app (Plot.app (@Sub.legal_inf G κ C q15) q19) q30 :);
        have q32 := (Plot.app (Plot.app (@Sub.legal_dim G κ C q15) q19) (Plot.app q31 q28) :); (Plot.app (Plot.app (@Scale.legal_add G q15) q29) q32 :) :); (@plot_fun q11 (fun i => NSA.Obj.El Jog) (fun i x => Scale.R G) q6
        (Space.witness q6) (fun i => instLawElInternalSpaceDyn Jog) (fun i x => Scale.instLawRWitnessInternalSpaceDyn G) (fun i x => Sub.dim ((part z (q4 (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i)).lo ⊓ A) + Sub.dim ((part z (q4
        (ieval q8 (ieval q12 i))) (q9 (ieval q12 i)) (q13 i)).hi ⊓ A)) q34 :) :); (@plot_fun q7 (fun i => NSA.Obj.El Level) (fun i x => NSA.Obj.El Jog → Scale.R G) q6 q37 (fun i => instLawElInternalSpaceDyn Level) (fun i x =>
        instLawForallHom) (fun i j x => Sub.dim ((part z (q4 (ieval q8 i)) (q9 i) j).lo ⊓ A) + Sub.dim ((part z (q4 (ieval q8 i)) (q9 i) j).hi ⊓ A)) q36 :) :); (@plot_fun q2 (fun i => NSA.Obj.El Throw) (fun i x =>
        NSA.Obj.El Level → NSA.Obj.El Jog → Scale.R G) q6 q40 (fun i => instLawElInternalSpaceDyn Throw) (fun i x => instLawForallHom) (fun i i_1 j x => Sub.dim ((part z (q4 i) i_1 j).lo ⊓ A) + Sub.dim ((part z
        (q4 i) i_1 j).hi ⊓ A)) q39 :) :); (@plot_fun q1 (fun i => NSA.Obj.El T) (fun i x => NSA.Obj.El Throw → NSA.Obj.El Level → NSA.Obj.El Jog → Scale.R G) q6 (Space.hom q6 q40) (fun i => instLawElInternalSpaceDyn T) (fun i x =>
                                             instLawForallHom) (fun i t i_1 j x => Sub.dim ((part z t i_1 j).lo ⊓ A) + Sub.dim ((part z t i_1 j).hi ⊓ A)) q42 :)
      have q45 := @pay_room._proof_1 _ qi1 _ qi2 qi3 qi4 _ _ _ pos _ q44
      have q46 := @Cut.stat_dim G κ C (room T pos) (fixedCut pos A)
      have q47 := Stat.sub (eval_stat q45) (Stat.mul q46 (countR G))
      have q48 := @Ray.stat_pair G κ C (room T pos) (Cut.bit (fixedCut pos A)) (trim z)
      have q49 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      have q50 := Stat.sub (Stat.mul q47 (Bins.ht (bins G))) (Stat.mul q48 2)
      have q51 := instHFiniteHFin breadth
      have q52 := @instSmallLevel _ qi1
      have q53 := instHFiniteHFin skips
      have q54 := @id (∀ (w : NSA.Obj.El (room T pos).Ω), |Bins.ht (bins G) * ((ravg fun (i : NSA.Obj.El Throw) => Scale.sum fun (j : NSA.Obj.El Level) => ravg fun (x : NSA.Obj.El Jog) => Sub.dim ((part z w i j).lo ⊓ A) + Sub.dim
        ((part z w i j).hi ⊓ A)) - countR G * Sub.dim ((fixedCut pos A).val w)) - OfNat.ofNat (nat_lit 2) * Flag.pair ((Cut.bit (fixedCut pos A)).val w) ((trim z).val w)| ≤ OfNat.ofNat (nat_lit 2) * (Bins.err (bins G) * Sub.dim
        ((fixedCut pos A).val w))) q0
      exact Stat.abs q50 (@Stat.mul G κ C _ _ _ (@Stat.mul G κ C _ _ _ q46 _) _) q54)); intro t
  simp only [ravg_const]
  exact page (z.X full t) A

theorem trim_pair_le : (FC).bit.pair z.trim ≤ₐ[ruby G] 0 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 : (Ray (room T pos)) := Cut.bit (fixedCut pos A)
   let q3 := Ray.pair q2 (trim z)
   have q6 := @Scale.instIsStrictOrderedRingR G
   let q7 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q6 }
   let q8 := Tropic.Step.one q7
   have q10 := fun (q5 : Tropic.Good q7 false false q8) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q5)
   let q12 := Tropic.Step.two q7
   let q13 := Ray.energy q2
   let q14 := Cut.dim (E := room T pos) (fixedCut pos A)
   let q15 := Tropic.Op.sub q7 q13 q14
   let q16 := Tropic.Op.sub q7 q14 q8
   let q17 : (Tropic.Basis q7) := { base := nat_lit 11, env := Tropic.fork q7 (nat_lit 1) (Tropic.fork q7 (nat_lit 0) (fun (h : ℕ) => q8) fun (h : ℕ) => q13) (Tropic.fork q7 (nat_lit 2) (fun (h : ℕ) => q15) (Tropic.fork q7 (nat_lit 3) (fun
     (h : ℕ) => q14) fun (h : ℕ) => q16)) }
   have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q17 2 q15 11 rfl rfl) _ _ (Tropic.spot_intro q7 q17 3 q14 11 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q13 11 rfl rfl) (Tropic.Op.subRow q7 q13 q14)
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q17 4 q16 11 rfl rfl) _ _ (Tropic.spot_intro q7 q17 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q7 q17 3 q14 11 rfl rfl) (Tropic.Op.subRow q7 q14 q8)
   have q20 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19)
   have q23 := @Cut.stat_dim G κ C (room T pos) (fixedCut pos A)
   have q25 := @congrArg _ Prop _ _ (fun _a => _a = Sub.dim A) (@Sub.pair_flag G κ C V A (Sub.flag A))
   have q26 := @congrArg _ Prop _ _ (fun _a => _a = Sub.dim A) (@Sub.moment_flag G κ C V A A)
   have q27 := @inf_idem (Obj.Sub V) Sub.instLattice.toSemilatticeInf A
   have q28 := @congrArg _ Prop _ _ (fun _a => Sub.dim _a = Sub.dim A) q27
   have q29 := Eq.mpr (id q25) (Eq.mpr (id q26) (Eq.mpr (id q28) rfl))
   have q30 := @id (∀ (w : NSA.Obj.El (room T pos).Ω), Flag.pair (q2.val w) (q2.val w) = Sub.dim ((fixedCut pos A).val w)) (fun (q24 : NSA.Obj.El T) => q29)
   have q31 := Stat.same (@Ray.stat_energy G κ C (room T pos) q2) q23 q30
   have q32 := @Iff.mp _ (Tropic.Good q7 false false q15) (Tropic.Op.eqSub q7 q13 q14) q31
   have q33 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q17 2 q15 11 rfl rfl) (Tropic.Step.of_zero _ _ true q32)
   have q34 := @Iff.mp (q14 ≤ OfNat.ofNat (nat_lit 1)) (Tropic.Good q7 true true q16) (Tropic.Op.leSub q7 q14 q8) (@Cut.unit G κ C (room T pos) (fixedCut pos A))
   have q35 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro q7 q17 4 q16 11 rfl rfl) q34
   have q36 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))) q35
   let q39 := Scale.res G (Q 509300000)
   have q44 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 1))))) 11 rfl rfl
   have q46 := fun (q4 : ¬Ray.Mild (ruby G) q2) => have q40 := (fun (q37 : Tropic.Good q7 true true q13) => have q38 := (Tropic.Step.sign_zero q7 q13 (@Ray.energy_nonneg G κ C (room T pos) q2) q37 :);
     (Tropic.Step.cmp_z q7 q39 q13 q8 q4 q38 :) :); have q42 := (fun (q11 : ¬Tropic.Cmp q7 q12 q13 q8) => have q21 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q17 0 q8 11 rfl rfl) q11 :);
     have q22 := (Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q21 :); (Tropic.Lin.finish q7 q17 true q13 true (Tropic.Pack.spot (Nat.pow 11 1)) (@Tropic.spot_intro q7 _ 1 q13 11 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q22 _ q36) 0 (@Tropic.checked q7 q17 _ 11 rfl rfl) q40 :) :); have q43 := (Tropic.Mag.weak _ _ _ _ _ _
     (Tropic.spot_intro q7 q17 1 q13 11 rfl rfl) _ _ (Tropic.spot_intro q7 q17 0 q8 11 rfl rfl) (Classical.byContradiction q42) (Tropic.Step.cmp_z q7 q39 q13 q8 q4) (Tropic.Mag.twoMark q7 q39) :);
     have q45 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q17 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q13 11 rfl rfl) q4 q10 _ q43 q44 :); (Tropic.Mag.finish _ _ q45 :)
   have q47 := Ray.Near.pair_r (@trim_near _ qi1 _ _ _ _ qi2 qi3 qi4 pos z) (Classical.byContradiction q46)
   let q48 := Ray.pair q2 (X z full) - q3
   have q49 := @Iff.mp _ (¬Tropic.Cmp q7 q39 q8 q48) (@Iff.refl _) q47
   let q51 := q3 - 0
   let q52 := max q51 0
   let q53 := Tropic.Step.zero q7
   let q54 := Tropic.Op.sub q7 q52 q53
   let q55 := Tropic.Op.sub q7 q52 q51
   let q56 := max (Ray.pair q2 (X z full) - 0) 0
   let q57 : (Tropic.Basis q7) := { base := 25, env := Tropic.fork q7 5 (Tropic.fork q7 2 (Tropic.fork q7 0 (fun h => q48) (Tropic.fork q7 1 (fun h => q8) fun h => q52)) (Tropic.fork q7 3 (fun h => q54) (Tropic.fork q7 4 (fun h => q51)
                                      fun h => q53))) (Tropic.fork q7 8 (Tropic.fork q7 6 (fun h => q3) (Tropic.fork q7 7 (fun h => q55) fun h => Ray.pair q2 (X z full) - 0)) (Tropic.fork q7 9 (fun h => Ray.pair q2 (X z full))
     (Tropic.fork q7 10 (fun h => Tropic.Op.sub q7 q56 (Ray.pair q2 (X z full) - 0)) fun h => q56))) }
   have q58 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q57 7 q55 25 rfl rfl) _ _ (Tropic.spot_intro q7 q57 4 q51 25 rfl rfl) _ _ (Tropic.spot_intro q7 q57 2 q52 25 rfl rfl) (Tropic.Op.subRow q7 q52 q51)
   have q59 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q7 q57 3 q54 25 rfl rfl) _ _ (Tropic.spot_intro q7 q57 5 q53 25 rfl rfl) _ _ (Tropic.spot_intro q7 q57 2 q52 25 rfl rfl) (Tropic.Op.subRow q7 q52 q53)
   have q60 := Tropic.Lin.rzPlus _ _ _ q58 _ (Tropic.Lin.rzNeg _ _ _ q59)
   have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 _ _ (@Tropic.Lin.radd q7 _ q51 _ (@Tropic.spot_intro q7 _ 4 q51 25 rfl rfl) q53 _ (@Tropic.spot_intro q7 _ 5 q53 25 rfl rfl) q3 _ (@Tropic.spot_intro q7 _ 6 q3 25 rfl rfl)
     (@Tropic.Op.subRow q7 q3 q53))) _ q60
   have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q7 q57 _ (@Tropic.Lin.radd q7 q57 _ _ (@Tropic.spot_intro q7 q57 10 _ 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q57 8 _ 25 rfl rfl) q56 _ (@Tropic.spot_intro q7 q57 11 q56 25 rfl rfl)
     (@Tropic.Op.subRow q7 q56 _))) _ (@Tropic.Lin.rzNeg q7 q57 _ (@Tropic.Lin.radd q7 q57 q48 _ (@Tropic.spot_intro q7 q57 0 q48 25 rfl rfl) q3 _ (@Tropic.spot_intro q7 q57 6 q3 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q57 9 _ 25 rfl rfl)
     (@Tropic.Op.subRow q7 _ q3)))
   have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q7 q57 _ _ (@Tropic.spot_intro q7 q57 8 _ 25 rfl rfl) q53 _ (Tropic.spot_intro q7 q57 5 q53 25 rfl rfl) _ _ (@Tropic.spot_intro q7 q57 9 _ 25 rfl rfl)
     (@Tropic.Op.subRow q7 _ q53)) _ q62
   have q64 := Tropic.Lin.ofZero _ _ true q54 _ (Tropic.Lin.rzPlus _ _ _ q61 _ q63)
   have q65 := Tropic.Step.of_zero _ _ false (@Eq.refl (Scale.R G) q53)
   have q66 := Tropic.Lin.ofGood _ _ _ q54 _ _ _ (Tropic.spot_intro q7 q57 5 q53 25 rfl rfl) q65
   have q72 := Tropic.Lin.ofGood _ _ false q52 false _ _ (Tropic.spot_intro q7 q57 5 q53 25 rfl rfl) rfl
   have q76 := Tropic.checked q7 q57 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 25 2)) 1))) 25 rfl rfl
   have q89 := fun (q85 : NSA.Obj.El (HPerm T)) => have q88 := (fun (q86 : NSA.Obj.El (room T pos).Ω) => @rfl (Obj.Flag ((room T pos).V q86)) ((Ray.pull q85 q2).val q86) :); (Ray.ext (@funext _ _ _ q2.val q88) :)
   let q94 := Scale.res G (Q 506000000)
   have q98 := Tropic.checked q7 q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 11 1))) 1))) 11 rfl rfl
   have q103 := fun (q90 : ¬Ray.Mild (nGoal G) q2) => have q95 := (fun (q92 : Tropic.Good q7 true true q13) => have q93 := (Tropic.Step.sign_zero q7 q13 (@Ray.energy_nonneg G κ C (room T pos) q2) q92 :);
     (Tropic.Step.cmp_z q7 q94 q13 q8 q90 q93 :) :); have q100 := (fun (q91 : ¬Tropic.Cmp q7 q12 q13 q8) => have q96 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q7 q17 0 q8 11 rfl rfl) q91 :);
     have q97 := (Tropic.Lin.plus _ _ _ _ _ q20 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0))) q96 :); (Tropic.Lin.finish q7 q17 true q13 true (Tropic.Pack.spot (Nat.pow 11 1)) (Tropic.spot_intro q7 q17 1 q13 11 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 2)) (Tropic.Pack.spot (Nat.pow 11 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.spot (Nat.pow 11 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 0)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 11 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 4))))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q36) 0 q98 q95 :) :); have q101 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q17 1 q13 11 rfl rfl) _ _
     (Tropic.spot_intro q7 q17 0 q8 11 rfl rfl) (Classical.byContradiction q100) (Tropic.Step.cmp_z q7 q94 q13 q8 q90) (Tropic.Mag.twoMark q7 q94) :); have q102 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q17 0 q8 11 rfl rfl) _ _ (Tropic.spot_intro q7 q17 1 q13 11 rfl rfl) q90 q10 _ q101 q44 :); (Tropic.Mag.finish _ _ q102 :)
   have q104 := @silent _ qi1 _ _ _ _ qi2 qi3 qi4 pos z _ q89 (Classical.byContradiction q103)
   have q105 := @Iff.mp _ (¬Tropic.Cmp q7 q39 q8 q56) (@Iff.refl _) q104
   have q112 := Tropic.Lin.ofGood _ _ true q54 false _ _ (@Tropic.spot_intro q7 q57 10 _ 25 rfl rfl) (@Tropic.Op.maxX q7 _ q53)
   have q125 := Tropic.checked q7 q57 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))))) 25 rfl rfl
   have q127 := fun (q1 : ¬AlmostLE (ruby G) q3 0) => have q70 := (fun (q69 : ¬Tropic.Cmp q7 q39 q8 q52) => q1 (@Iff.mpr _ _ (@Iff.refl _) q69) :); have q71 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q70)
     (Tropic.Step.cmp_z _ _ _ _ q49) :); have q78 := (fun (q68 : ¬Tropic.Cmp q7 q12 q52 q54) => have q73 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q7 q57 3 q54 25 rfl rfl) q68 :); have q74 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 25 5)) q72 (Tropic.Pack.spot (Nat.pow 25 3)) q73 :); have q75 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q7 q57 _ q52 _ (Tropic.Lin.rzNeg _ _ _ q59)) _ q74 :); (Tropic.Lin.finish q7 q57 false q52 false
     (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.spot_intro q7 q57 2 q52 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 3)))) q75 0 q76 q71 :) :); have q80 := (fun (q67 : ¬Tropic.Good q7 false false q55) =>
     Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q71 (Tropic.Op.maxComp q7 q51 q53 q67) :); have q81 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q80) :); have q82 := (Tropic.Lin.ofGood _ _ _ q54 _ _ _
     (Tropic.spot_intro q7 q57 7 q55 25 rfl rfl) q81 :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 5)) q66 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) q82 :); have q106 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q78) q71 :); have q109 := (fun (q84 : Tropic.Promo q7 true q54 q56) => have q107 := (Tropic.Step.cmp_link _ q12 _ _ (Tropic.Step.promo_cmp _ _ _ _ q84) q106 :); have q108 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q7 q57 11 q56 25 rfl rfl) _ _ (Tropic.spot_intro q7 q57 1 q8 25 rfl rfl) q105 q107 _ (@Tropic.Mag.plus q7 q57 q39 _ (@Tropic.Mag.weak q7 q57 q39 q39 q8 _ (Tropic.spot_intro q7 q57 1 q8 25 rfl rfl) q52 _
     (Tropic.spot_intro q7 q57 2 q52 25 rfl rfl) (Classical.byContradiction q70) (Tropic.Step.cmp_z _ _ _ _ q49) (@Tropic.Mag.rootMark q7 q39)) _ (@Tropic.Mag.plus q7 q57 q39 _ (@Tropic.Mag.weak q7 q57 q39 q12 q52 _
     (Tropic.spot_intro q7 q57 2 q52 25 rfl rfl) q54 _ (Tropic.spot_intro q7 q57 3 q54 25 rfl rfl) (Classical.byContradiction q78) q71 (Tropic.Mag.twoMark q7 q39)) _ (@Tropic.Mag.weak q7 q57 q39 q12 q54 _
     (Tropic.spot_intro q7 q57 3 q54 25 rfl rfl) q56 _ (Tropic.spot_intro q7 q57 11 q56 25 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q84) q106 (Tropic.Mag.twoMark q7 q39)))) (@Tropic.checked q7 q57 _ 25 rfl rfl) :);
     (Tropic.Mag.finish _ _ q108 :) :); have q110 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q57 11 q56 25 rfl rfl) q109 :); have q119 := (fun (q116 : Tropic.Good q7 true true q54) =>
     have q117 := (Tropic.Step.sign_zero _ q54 (Tropic.Op.maxY q7 q51 q53) q116 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q78) q71 q117 :) :); have q121 := (fun (q50 : ¬Tropic.Promo q7 false q54 q48) =>
     have q111 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q7 q57 0 q48 25 rfl rfl) q50 :); have q113 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 10)) q112 (Tropic.Pack.spot (Nat.pow 25 0)) q111 :);
     have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q110 _ q113 :); have q115 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q64 _ q83) _ q114 :);
     (Tropic.Lin.finish q7 q57 true q54 true (Tropic.Pack.spot (Nat.pow 25 3)) (@Tropic.spot_intro q7 _ 3 q54 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7))
     (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 0))))) q115 0 (@Tropic.checked q7 q57 _ 25 rfl rfl) q119 :) :);
     have q122 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q121) :); have q123 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q7 q57 1 q8 25 rfl rfl) _ _ (Tropic.spot_intro q7 q57 2 q52 25 rfl rfl)
     (Classical.byContradiction q70) (Tropic.Step.cmp_z _ _ _ _ q49) (Tropic.Mag.rootMark q7 q39) :); have q124 := (Tropic.Mag.plus _ _ _ _ q123 _ (@Tropic.Mag.plus q7 q57 q39 _ (@Tropic.Mag.weak q7 q57 q39 q12 q52 _
     (Tropic.spot_intro q7 q57 2 q52 25 rfl rfl) q54 _ (Tropic.spot_intro q7 q57 3 q54 25 rfl rfl) (Classical.byContradiction q78) q71 (Tropic.Mag.twoMark q7 q39)) _ (@Tropic.Mag.weak q7 q57 q39 q12 q54 _
     (Tropic.spot_intro q7 q57 3 q54 25 rfl rfl) q48 _ (Tropic.spot_intro q7 q57 0 q48 25 rfl rfl) q122 q106 (Tropic.Mag.twoMark q7 q39))) :); have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q7 q57 0 q48 25 rfl rfl) _ _
     (Tropic.spot_intro q7 q57 1 q8 25 rfl rfl) q49 (Tropic.Step.cmp_link _ q12 _ _ q122 q106) _ q124 q125 :); (Tropic.Mag.finish _ _ q126 :)
   exact Classical.byContradiction q127)

set_option maxHeartbeats 4000000 in
theorem trim_pair_ge (h : A = ⊤) : 0 ≤ₐ[ruby G] (FC).bit.pair z.trim := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 := Ray.pair (Cut.bit (fixedCut pos A)) (trim z)
   let q4 := fixed ℝ
   have q7 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q8 : Tropic.Kit := { K := NSA.Obj.El q4, field := instFieldHy, order := instLinearOrderHy, strict := q7 }
   let q9 := Q 510000000
   have q11 := fun (q6 : Tropic.Good q8 false false q9) => @Iff.mp (0 < q9) (¬Tropic.Good q8 true true q9) (Tropic.Op.ltNot q8 (Tropic.Step.zero q8) q9) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q8 q9 true q6)
   let q12 := Tropic.Step.one q8
   have q13 := Tropic.Step.cmp_link q8 (Scale.v G) q9 q12 (@tall _ qi1) q11
   have q15 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 0 (fun h => q12) (Tropic.fork q8 1 (fun h => -1) fun h => Tropic.Step.zero q8) }) 1 (-1) 7 rfl rfl
   have q16 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 0 (fun h => q12) (Tropic.fork q8 1 (fun h => -1) fun h => Tropic.Step.zero q8) }) 0 q12 7 rfl rfl
   have q17 := Tropic.spot_intro q8 ({ base := 7, env := Tropic.fork q8 0 (fun h => q12) (Tropic.fork q8 1 (fun h => -1) fun h => Tropic.Step.zero q8) }) 2 (Tropic.Step.zero q8) 7 rfl rfl
   have q18 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 (Tropic.Op.negRow q8 q12)
   have q19 := Tropic.Lin.ofZero q8 ({ base := 7, env := Tropic.fork q8 0 (fun h => q12) (Tropic.fork q8 1 (fun h => -1) fun h => Tropic.Step.zero q8) }) false (-1) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 7 1)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) (Tropic.Lin.rzNeg _ _ _ q18)
   have q20 := Tropic.Lin.ofGood q8 ({ base := 7, env := Tropic.fork q8 0 (fun h => q12) (Tropic.fork q8 1 (fun h => -1) fun h => Tropic.Step.zero q8) }) false (-1) true (Tropic.Step.zero q8) (Tropic.Pack.spot (Nat.pow 7 2)) q17 (@Eq.refl
     (NSA.Obj.El q4) (Tropic.Step.zero q8))
   have q25 := Tropic.checked q8 ({ base := 7, env := Tropic.fork q8 0 (fun h => q12) (Tropic.fork q8 1 (fun h => -1) fun h => Tropic.Step.zero q8) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
   have q27 := fun (q5 : ¬Scale.Mod G (-1)) => have q23 := (fun (q14 : ¬Tropic.Cmp q8 (Tropic.Step.two q8) (-1) q12) => have q21 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q20 (Tropic.Pack.spot
     (Nat.pow 7 0)) (Tropic.Lin.ofSmall _ _ false _ false _ _ q16 q14) :); (Tropic.Lin.finish _ _ _ _ true _ (@Tropic.spot_intro q8 _ 1 _ 7 rfl rfl) _ (Tropic.Lin.plus _ _ _ _ _ q19 _ q21) 0 (@Tropic.checked q8 _ _ 7 rfl rfl)
     (Tropic.Step.cmp_z q8 (Scale.v G) (-1) q12 q5) :) :); have q24 := (Tropic.Mag.weak _ _ _ _ _ _ q15 _ _ q16 (Classical.byContradiction q23) (Tropic.Step.cmp_z q8 (Scale.v G) (-1) q12 q5) (Tropic.Mag.twoMark q8 (Scale.v G)) :);
     have q26 := (Tropic.Mag.forceOut _ _ _ _ _ _ q16 _ _ q15 q5 q13 _ q24 q25 :); (Tropic.Mag.finish _ _ q26 :)
   have q28 := Classical.byContradiction q27
   let q29 := Lab.const (room T pos) (-1) q28
   have q31 := @Scale.instIsStrictOrderedRingR G
   let q32 : Tropic.Kit := { K := Scale.R G, field := Scale.instFieldR, order := Scale.instLinearOrderR, strict := q31 }
   let q33 := Tropic.Step.one q32
   have q35 := fun (q30 : Tropic.Good q32 false false q33) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q30)
   let q37 := Tropic.Step.two q32
   let q38 := Ray.energy q29
   have q42 := (by norm_num : (@Eq (NSA.Obj.El q4) (-1 * -1) 1))
   have q49 := fun (q40 : NSA.Obj.El q4) => have q47 := (fun (q41 : NSA.Obj.El q4) => have q43 := (implies_congr (@Eq.refl Prop (Scale.Mod G q41)) (eq_true q42) :); have q44 := (Eq.trans (Eq.trans q43 (implies_true (Scale.Mod G q41)))
     (eq_true True.intro) :); have q45 := (implies_congr (@Eq.refl Prop (Scale.Mod G q40)) q44 :); (Eq.trans (Eq.trans q45 (implies_true (Scale.Mod G q40))) (eq_true True.intro) :) :); have q48 := (Eq.trans (forall_congr q47) (implies_true
     (NSA.Obj.El q4)) :); (Eq.trans q48 (eq_true True.intro) :)
   have q50 := Eq.trans (forall_congr q49) (implies_true (NSA.Obj.El q4))
   have q54 := fun (q39 : NSA.Obj.El T) => have q51 := (@Stage.Eval.const _ κ C ((room T pos).V q39) ((trim z).val q39) ((trim z).val q39) (stageOf ((trim z).val q39) ((trim z).val q39)) _ q28 :); have q52 := (@Stage.dim G κ C
     ((room T pos).V q39) ((trim z).val q39) ((trim z).val q39) (stageOf ((trim z).val q39) ((trim z).val q39)) :); (Stage.finish _ (Stage.eq (Stage.Eval.pair q51 q51) q52) (of_eq_true (Eq.trans q50 (eq_true True.intro))) :)
   have q55 := @id (∀ (w : NSA.Obj.El (room T pos).Ω), Flag.pair (q29.val w) (q29.val w) = dim ((room T pos).V w)) q54
   have q56 := Stat.same (@Ray.stat_energy G κ C (room T pos) q29) (@stat_one G κ C (room T pos)) q55
   have q57 := @Iff.mp (q38 = 1) (Tropic.Good q32 false false (Tropic.Op.sub q32 q38 q33)) (Tropic.Op.eqSub q32 q38 q33) (id q56)
   let q58 : (Tropic.Basis q32) := { base := 7, env := Tropic.fork q32 0 (fun h => q33) (Tropic.fork q32 1 (fun h => q38) fun h => Tropic.Op.sub q32 q38 q33) }
   have q59 := Tropic.spot_intro q32 q58 2 (Tropic.Op.sub q32 q38 q33) 7 rfl rfl
   have q60 := Tropic.Lin.ofGood _ _ _ q38 _ _ _ q59 (Tropic.Step.of_zero _ _ true q57)
   let q66 := Scale.res G (Q 509300000)
   have q71 := Tropic.checked q32 q58 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 0)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 7 1))))) 7 rfl rfl
   have q73 := fun (q3 : ¬Ray.Mild (ruby G) q29) => have q67 := (fun (q64 : Tropic.Good q32 true true q38) => have q65 := (Tropic.Step.sign_zero q32 q38 (@Ray.energy_nonneg G κ C (room T pos) q29) q64 :);
     (Tropic.Step.cmp_z q32 q66 q38 q33 q3 q65 :) :); have q69 := (fun (q36 : ¬Tropic.Cmp q32 q37 q38 q33) => have q61 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q32 q58 0 q33 7 rfl rfl) q36 :);
     have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q60 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q32 _ _ q38 _
     (@Tropic.Lin.radd q32 _ _ _ (@Tropic.spot_intro q32 _ 2 _ 7 rfl rfl) q33 _ (@Tropic.spot_intro q32 _ 0 q33 7 rfl rfl) q38 _ (@Tropic.spot_intro q32 _ 1 q38 7 rfl rfl) (@Tropic.Op.subRow q32 q38 q33))) _ q62 :);
     (Tropic.Lin.finish q32 q58 true q38 true (Tropic.Pack.spot (Nat.pow 7 1)) (@Tropic.spot_intro q32 _ 1 q38 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot
     (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q63 0
     (@Tropic.checked q32 q58 _ 7 rfl rfl) q67 :) :); have q70 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q32 q58 1 q38 7 rfl rfl) _ _ (Tropic.spot_intro q32 q58 0 q33 7 rfl rfl) (Classical.byContradiction q69)
     (Tropic.Step.cmp_z q32 q66 q38 q33 q3) (Tropic.Mag.twoMark q32 q66) :); have q72 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q32 q58 0 q33 7 rfl rfl) _ _ (Tropic.spot_intro q32 q58 1 q38 7 rfl rfl) q3 q35 _ q70 q71 :);
     (Tropic.Mag.finish _ _ q72 :)
   have q74 := Ray.Near.pair_r (@trim_near _ qi1 _ _ _ _ qi2 qi3 qi4 pos z) (Classical.byContradiction q73)
   let q75 := Ray.pair q29 (X z full)
   let q76 := Ray.pair q29 (trim z)
   let q77 := q75 - q76
   have q78 := @Iff.mp _ (¬Tropic.Cmp q32 q66 q33 q77) (@Iff.refl _) q74
   let q80 := 0 - q2
   let q81 := max q80 0
   let q82 := Tropic.Op.sub q32 q81 (Tropic.Step.zero q32)
   let q83 := max (q75 - 0) 0
   let q84 : (Tropic.Basis q32) := { base := 29, env := Tropic.fork q32 6 (Tropic.fork q32 2 (Tropic.fork q32 0 (fun h => q77) (Tropic.fork q32 1 (fun h => q33) fun h => q81)) (Tropic.fork q32 4 (Tropic.fork q32 3 (fun h => q82) fun h =>
                                       q80) (Tropic.fork q32 5 (fun h => q2) fun h => Tropic.Step.zero q32))) (Tropic.fork q32 9 (Tropic.fork q32 7 (fun h => Tropic.Op.sub q32 q81 q80) (Tropic.fork q32 8 (fun h => q75 - 0) fun h => q75))
     (Tropic.fork q32 11 (Tropic.fork q32 10 (fun h => Tropic.Op.sub q32 q83 (q75 - 0)) fun h => q83) (Tropic.fork q32 12 (fun h => q76) fun h => q76 + q2))) }
   have q85 := Tropic.spot_intro q32 q84 7 (Tropic.Op.sub q32 q81 q80) 29 rfl rfl
   have q86 := Tropic.Lin.radd _ _ _ _ q85 _ _ (Tropic.spot_intro q32 q84 4 q80 29 rfl rfl) _ _ (Tropic.spot_intro q32 q84 2 q81 29 rfl rfl) (Tropic.Op.subRow q32 q81 q80)
   have q87 := Tropic.spot_intro q32 q84 6 (Tropic.Step.zero q32) 29 rfl rfl
   have q88 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q32 q84 3 q82 29 rfl rfl) _ _ q87 _ _ (Tropic.spot_intro q32 q84 2 q81 29 rfl rfl) (Tropic.Op.subRow q32 q81 (Tropic.Step.zero q32))
   have q89 := Tropic.Lin.rzPlus _ _ _ q86 _ (Tropic.Lin.rzNeg _ _ _ q88)
   have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q32 _ _ (@Tropic.Lin.radd q32 _ q80 _ (@Tropic.spot_intro q32 _ 4 q80 29 rfl rfl) q2 _ (@Tropic.spot_intro q32 _ 5 q2 29 rfl rfl) _ _ (@Tropic.spot_intro q32 _ 6 _ 29 rfl rfl)
     (@Tropic.Op.subRow q32 _ q2))) _ q89
   have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q32 q84 _ _ (@Tropic.spot_intro q32 q84 8 _ 29 rfl rfl) _ _ q87 q75 _ (@Tropic.spot_intro q32 q84 9 q75 29 rfl rfl) (@Tropic.Op.subRow q32 q75 _)) _ (@Tropic.Lin.rzNeg q32 q84 _
     (@Tropic.Lin.radd q32 q84 _ _ (@Tropic.spot_intro q32 q84 10 _ 29 rfl rfl) _ _ (@Tropic.spot_intro q32 q84 8 _ 29 rfl rfl) q83 _ (@Tropic.spot_intro q32 q84 11 q83 29 rfl rfl) (@Tropic.Op.subRow q32 q83 _)))
   have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q32 q84 _ (@Tropic.Lin.radd q32 q84 q77 _ (@Tropic.spot_intro q32 q84 0 q77 29 rfl rfl) q76 _ (@Tropic.spot_intro q32 q84 12 q76 29 rfl rfl) q75 _
     (@Tropic.spot_intro q32 q84 9 q75 29 rfl rfl) (@Tropic.Op.subRow q32 q75 q76))) _ (@Tropic.Lin.radd q32 q84 q76 _ (@Tropic.spot_intro q32 q84 12 q76 29 rfl rfl) q2 _ (@Tropic.spot_intro q32 q84 5 q2 29 rfl rfl) _ _
     (@Tropic.spot_intro q32 q84 13 _ 29 rfl rfl) rfl)
   have q93 := Tropic.Lin.rzPlus _ _ _ q90 _ (Tropic.Lin.rzPlus _ _ _ q91 _ q92)
   have q94 := Tropic.Step.of_zero _ _ true (@Eq.refl (Scale.R G) (Tropic.Step.zero q32))
   have q100 := Tropic.Lin.ofGood _ _ false q81 false _ _ q87 rfl
   have q104 := Tropic.checked q32 q84 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 2)) 1))) 29 rfl rfl
   have q118 := fun (q114 : NSA.Obj.El (HPerm T)) => have q117 := (fun (q115 : NSA.Obj.El (room T pos).Ω) => @rfl (Obj.Flag ((room T pos).V q115)) ((Ray.pull q114 q29).val q115) :); (Ray.ext (@funext _ _ _ q29.val q117) :)
   have q131 := Tropic.Mag.twoMark q32 (Scale.res G (Q 506000000))
   have q134 := fun (q119 : ¬Ray.Mild (nGoal G) q29) => have q127 := (fun (q124 : Tropic.Good q32 true true q38) => have q125 := (Tropic.Step.sign_zero q32 q38 (@Ray.energy_nonneg G κ C (room T pos) q29) q124 :); (Tropic.Step.cmp_z q32
     (Scale.res G (Q 506000000)) q38 q33 q119 q125 :) :); have q129 := (fun (q120 : ¬Tropic.Cmp q32 q37 q38 q33) => have q121 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q32 q58 0 q33 7 rfl rfl) q120 :);
     have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) q121 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))) q60 :); have q123 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q32 q58 _ q38 _
     (@Tropic.Lin.radd q32 q58 _ _ q59 q33 _ (Tropic.spot_intro q32 q58 0 q33 7 rfl rfl) q38 _ (Tropic.spot_intro q32 q58 1 q38 7 rfl rfl) (@Tropic.Op.subRow q32 q38 q33))) _ q122 :); (Tropic.Lin.finish q32 q58 true q38 true
     (Tropic.Pack.spot (Nat.pow 7 1)) (Tropic.spot_intro q32 q58 1 q38 7 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 7 2)) (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 7 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 7 2))))) q123 0 (@Tropic.checked q32 q58 _ 7 rfl rfl) q127 :) :); have q130 := (Tropic.Step.cmp_z q32
     (Scale.res G (Q 506000000)) q38 q33 q119 :); have q132 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q32 q58 1 q38 7 rfl rfl) _ _ (Tropic.spot_intro q32 q58 0 q33 7 rfl rfl) (Classical.byContradiction q129) q130 q131 :);
     have q133 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q32 q58 0 q33 7 rfl rfl) _ _ (Tropic.spot_intro q32 q58 1 q38 7 rfl rfl) q119 q35 _ q132 q71 :); (Tropic.Mag.finish _ _ q133 :)
   have q135 := @silent _ qi1 _ _ _ _ qi2 qi3 qi4 pos z _ q118 (Classical.byContradiction q134)
   have q136 := @Iff.mp _ (¬Tropic.Cmp q32 q66 q33 q83) (@Iff.refl _) q135
   have q142 := Tropic.Lin.ofGood _ _ true q82 false _ _ (@Tropic.spot_intro q32 q84 10 _ 29 rfl rfl) (@Tropic.Op.maxX q32 _ _)
   have q159 := fun (q155 : NSA.Obj.El q4) (q156 : NSA.Obj.El q4) (q157 : Scale.Mod G q155) (q158 : Scale.Mod G q156) => (by linarith : (-1 * q155 + q155 = 0))
   have q161 := fun (q145 : NSA.Obj.El T) => have q146 := (@Sub.pair_flag G κ C V A (Bins.trim (bins G) ((X z full).val q145)) :); have q147 := (@congrArg _ Prop _ _ (fun _a => Flag.pair (Obj.const V (-1) q28) (Bins.trim (bins G)
     ((X z full).val q145)) + _a = 0) q146 :); have q148 := (@congrArg _ Prop _ _ (fun _a => Flag.pair (Obj.const V (-1) q28) (Bins.trim (bins G) ((X z full).val q145)) + Flag.moment (Bins.trim (bins G) ((X z full).val q145)) _a = 0) h :);
     have q149 := (@Flag.moment_top G κ C V (Bins.trim (bins G) ((X z full).val q145)) :); have q150 := (@congrArg _ Prop _ _ (fun _a => Flag.pair (Obj.const V (-1) q28) (Bins.trim (bins G) ((X z full).val q145)) + _a = 0) q149 :);
     have q151 := (@Stage.Eval.const _ κ C ((room T pos).V q145) (Bins.trim (bins G) ((X z full).val q145)) (Bins.trim (bins G) ((X z full).val q145)) (stageOf (Bins.trim (bins G) ((X z full).val q145)) (Bins.trim (bins G)
     ((X z full).val q145))) _ q28 :); have q152 := (@Stage.Eval.x G κ C ((room T pos).V q145) (Bins.trim (bins G) ((X z full).val q145)) (Bins.trim (bins G) ((X z full).val q145)) (stageOf (Bins.trim (bins G) ((X z full).val q145))
     (Bins.trim (bins G) ((X z full).val q145))) :); have q153 := (Stage.Val.add (Stage.Eval.pair q151 q152) (Stage.Eval.tr q152) :); have q154 := (@Stage.zero G κ C ((room T pos).V q145) (Bins.trim (bins G) ((X z full).val q145))
     (Bins.trim (bins G) ((X z full).val q145)) (stageOf (Bins.trim (bins G) ((X z full).val q145)) (Bins.trim (bins G) ((X z full).val q145))) :); have q160 := (Eq.mpr (id q150) (Stage.finish _ (Stage.eq q153 q154) q159) :);
     (Eq.mpr (id q147) (Eq.mpr (id q148) q160) :)
   have q162 := @id (∀ (w : NSA.Obj.El (room T pos).Ω), Flag.pair (q29.val w) ((trim z).val w) + Flag.pair ((Cut.bit (fixedCut pos A)).val w) ((trim z).val w) = 0) q161
   have q163 := Stat.same (@Stat.add G κ C _ q76 q2 _ _ (@Ray.stat_pair G κ C _ q29 _) (@Ray.stat_pair G κ C _ _ _)) (@stat_zero G κ C (room T pos)) q162
   have q164 := Tropic.Step.of_zero q32 (q76 + q2) false (id q163)
   have q165 := Tropic.Lin.ofGood _ _ _ q82 _ _ _ (@Tropic.spot_intro q32 q84 13 _ 29 rfl rfl) q164
   have q177 := Tropic.checked q32 q84 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))))) 29 rfl rfl
   have q179 := fun (q1 : ¬AlmostLE (ruby G) 0 q2) => have q98 := (fun (q97 : ¬Tropic.Cmp q32 q66 q33 q81) => q1 (@Iff.mpr _ _ (@Iff.refl _) q97) :); have q99 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q98)
     (Tropic.Step.cmp_z _ _ _ _ q78) :); have q106 := (fun (q96 : ¬Tropic.Cmp q32 q37 q81 q82) => have q101 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q32 q84 3 q82 29 rfl rfl) q96 :);
     have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 6)) q100 (Tropic.Pack.spot (Nat.pow 29 3)) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q32 q84 _ q81 _
     (Tropic.Lin.rzNeg _ _ _ q88)) _ q102 :); (Tropic.Lin.finish q32 q84 false q81 false (Tropic.Pack.spot (Nat.pow 29 2)) (Tropic.spot_intro q32 q84 2 q81 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 3)))) q103 0 q104 q99 :) :);
     have q109 := (fun (q95 : ¬Tropic.Good q32 false false (Tropic.Op.sub q32 q81 q80)) => have q107 := (Tropic.Op.maxComp q32 q80 (Tropic.Step.zero q32) q95 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q99 q107 :) :);
     have q110 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q109) :); have q111 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Lin.ofGood _ _ _ q82 _ _ _ q87 q94) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Lin.ofGood _ _ _ q82 _ _ _ q85 q110) :); have q112 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q82 _ q93) _ q111 :); have q137 := (Tropic.Step.cmp_link _ _ _ _
     (Classical.byContradiction q106) q99 :); have q140 := (fun (q113 : Tropic.Promo q32 true q82 q83) => have q138 := (Tropic.Step.cmp_link _ q37 _ _ (Tropic.Step.promo_cmp _ _ _ _ q113) q137 :);
     have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q32 q84 11 q83 29 rfl rfl) _ _ (Tropic.spot_intro q32 q84 1 q33 29 rfl rfl) q136 q138 _ (@Tropic.Mag.plus q32 q84 q66 _ (@Tropic.Mag.weak q32 q84 q66 q66 q33 _
     (Tropic.spot_intro q32 q84 1 q33 29 rfl rfl) q81 _ (Tropic.spot_intro q32 q84 2 q81 29 rfl rfl) (Classical.byContradiction q98) (Tropic.Step.cmp_z _ _ _ _ q78) (@Tropic.Mag.rootMark q32 q66)) _ (@Tropic.Mag.plus q32 q84 q66 _
     (@Tropic.Mag.weak q32 q84 q66 q37 q81 _ (Tropic.spot_intro q32 q84 2 q81 29 rfl rfl) q82 _ (Tropic.spot_intro q32 q84 3 q82 29 rfl rfl) (Classical.byContradiction q106) q99 (Tropic.Mag.twoMark q32 q66)) _
     (@Tropic.Mag.weak q32 q84 q66 q37 q82 _ (Tropic.spot_intro q32 q84 3 q82 29 rfl rfl) q83 _ (Tropic.spot_intro q32 q84 11 q83 29 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q113) q137 (Tropic.Mag.twoMark q32 q66))))
     (@Tropic.checked q32 q84 _ 29 rfl rfl) :); (Tropic.Mag.finish _ _ q139 :) :); have q141 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q32 q84 11 q83 29 rfl rfl) q140 :); have q143 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) q141 (Tropic.Pack.spot (Nat.pow 29 10)) q142 :); have q171 := (fun (q168 : Tropic.Good q32 true true q82) => have q169 := (Tropic.Step.sign_zero _ q82 (Tropic.Op.maxY q32 q80
     (Tropic.Step.zero q32)) q168 :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q106) q99 q169 :) :); have q173 := (fun (q79 : ¬Tropic.Promo q32 false q82 q77) => have q144 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
     (Tropic.spot_intro q32 q84 0 q77 29 rfl rfl) q79 :); have q166 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 0)) q144 (Tropic.Pack.spot (Nat.pow 29 13)) q165 :); have q167 := (Tropic.Lin.plus _ _ _ _ _ q112 _
     (Tropic.Lin.plus _ _ _ _ _ q143 _ q166) :); (Tropic.Lin.finish q32 q84 true q82 true (Tropic.Pack.spot (Nat.pow 29 3)) (@Tropic.spot_intro q32 _ 3 q82 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot
     (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 29 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 13))))) q167 0
     (@Tropic.checked q32 q84 _ 29 rfl rfl) q171 :) :); have q174 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q173) :); have q175 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q32 q84 1 q33 29 rfl rfl) _ _
     (Tropic.spot_intro q32 q84 2 q81 29 rfl rfl) (Classical.byContradiction q98) (Tropic.Step.cmp_z _ _ _ _ q78) (Tropic.Mag.rootMark q32 q66) :); have q176 := (Tropic.Mag.plus _ _ _ _ q175 _ (@Tropic.Mag.plus q32 q84 q66 _
     (@Tropic.Mag.weak q32 q84 q66 q37 q81 _ (Tropic.spot_intro q32 q84 2 q81 29 rfl rfl) q82 _ (Tropic.spot_intro q32 q84 3 q82 29 rfl rfl) (Classical.byContradiction q106) q99 (Tropic.Mag.twoMark q32 q66)) _
     (@Tropic.Mag.weak q32 q84 q66 q37 q82 _ (Tropic.spot_intro q32 q84 3 q82 29 rfl rfl) q77 _ (Tropic.spot_intro q32 q84 0 q77 29 rfl rfl) q174 q137 (Tropic.Mag.twoMark q32 q66))) :); have q178 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (Tropic.spot_intro q32 q84 0 q77 29 rfl rfl) _ _ (Tropic.spot_intro q32 q84 1 q33 29 rfl rfl) q78 (Tropic.Step.cmp_link _ q37 _ _ q174 q137) _ q176 q177 :); (Tropic.Mag.finish _ _ q178 :)
   exact Classical.byContradiction q179)

set_option maxHeartbeats 4000000 in
theorem high_mix :
    z.mix A ≤ (FD).dim + (pearl G)⁻¹ * z.tray.share := by
  have e : (FD).dim = (FC).dim := by
    simp only [Cut.dim,mean,fixed_val,ravg_const,room_mass]
  have h := z.mix_error A
  rw [← mul_sub] at h
  rw [e]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   let q2 := Cut.dim (E := room T pos) (fixedCut pos A)
   have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
   have q4 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q3
   have q5 := @instHFiniteProdObj _ _ qi2 q4
   have q6 := @testable_prod _ _ instTestableLevel instTestableJog
   have q7 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q6)
   have q8 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
   have q9 := @instNonemptyElProdObj _ _ instNonemptyElThrow q8
   have q10 := @instNonemptyElProdObj _ _ qi4 q9
   let q11 := Tray.share (tray z)
   let q12 := q2 + (pearl G)⁻¹ * q11
   have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q15 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q14 }
   let q16 := Scale.R.val q11
   let q17 := Tropic.Step.zero q15
   have q18 := @Tray.share_pos G κ C (room (Samples T) pos) (tray z)
   let q19 := @Scale.R.val G 0
   have q21 := fun (q13 : Tropic.Good q15 false false q16) => @Iff.mp (q19 < q16) (¬Tropic.Good q15 true true q16) (Tropic.Op.ltNot q15 q17 q16) (Iff.mp (@RTrop.lt G 0 q11) q18) (Tropic.Step.of_zero q15 q16 true q13)
   let q22 := Tropic.Step.one q15
   have q23 := Tropic.Step.cmp_link q15 (Scale.v G) q16 q22 (Tropic.X.G.upper _ _ _ (XRTrop.val G q11) rfl) q21
   have q24 := @Nat.le_of_ble_eq_true (Nat.succ 509600000) 510000000 rfl
   let q25 := Q 509600000
   have q26 := @Iff.mp _ (¬Tropic.Cmp q15 q25 (Q 510000000) q22) (@Iff.refl _) (Q_gap q24)
   let q27 := Q 509100000
   let q28 := Scale.R.val (Scale.res G q27)
   let q29 := q27 - q28
   let q30 := Q 509200000
   let q31 := Q 509300000
   let q32 := (Scale.R.val (pearl G))⁻¹
   let q33 := tread - Scale.R.val (Scale.res G tread)
   let q34 := q30⁻¹
   let q35 := Ray.pair (Cut.bit (fixedCut pos A)) (trim z)
   let q36 := max (Scale.R.val (q35 - 0)) q19
   let q37 := Scale.R.val (pearl G)⁻¹ * q16
   let q38 := Scale.R.val (Scale.res G (hnatCast height))
   let q39 := Scale.R.val (mix z A)
   let q40 := Scale.R.val q2
   let q41 := q39 - q40
   let q42 := Scale.R.val (countR G) * Scale.R.val (mix z A - q2)
   let q43 := Scale.R.val (Bins.ht (bins G))
   let q44 := countR G * (mix z A - q2)
   let q45 := q43 * Scale.R.val q44
   let q46 := (Scale.R.val (countR G))⁻¹
   let q47 := Scale.R.val (Scale.res G q31)
   let q48 := Tropic.Step.cost q15 q47
   let q49 := q31 - q47
   let q50 := Scale.R.val (Bins.err (bins G))
   let q51 := q50 * q40
   let q52 : (Hy ℝ) := hnatCast breadth
   let q53 := Tropic.Op.inv q15 q52
   let q54 := tread / q52
   let q55 := Bins.ht (bins G) * q44
   have q56 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q57 := 2 * q35
   let q58 := Scale.R.val q55 - Scale.R.val q57
   let q59 := |Scale.R.val (q55 - q57)|
   let q60 := Scale.R.val (Scale.res G q54)
   let q61 := q54 - q60
   have q62 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                          (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                          Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                          (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                          (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 1 (Q 510000000) 47 rfl rfl
   have q63 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                          (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                          Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                          (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                          (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 0 q22 47 rfl rfl
   let q64 := Tropic.Step.two q15
   let q65 := Tropic.Mag.join q15 q64 (Scale.v G)
   have q66 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q15 q65)
   have q67 := Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ q63 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q26) q66
   have q68 := @Iff.mp _ (¬Tropic.Cmp q15 q64 (Q 510000000) q22) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q69 := Tropic.checked q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                       (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h => Q 509400000))))
                                       (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25) (Tropic.fork q15 12
                                       (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17 (fun h => q36) fun h =>
                                       q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42)) (Tropic.fork q15 24
     (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49) fun h => q50)
     (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h => q59) fun h =>
     q61))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 1))))) 47 rfl rfl
   have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q62 q68 q23 _ q67 q69
   have q72 := Tropic.Mag.rootMark q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 q64 q27) q30) q31) (Q 509400000)) q25) (Scale.v G))
   have q73 := Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ q63 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rightMark _ _ _ _ q72)
   have q74 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q62 q68 q23 _ q73 q69
   have q75 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q15 _ _ _ (@Tropic.Mag.leftMark q15 _ _ q25 (@Tropic.Mag.leftMark q15 _ _ _ q72)))
   have q76 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                          (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                          Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                          (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                          (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 5 (Tropic.Step.cost q15 q30) 47 rfl rfl
   have q77 := Tropic.Mag.marked _ _ _ _ _ q76 (Tropic.Mag.rightMark _ _ _ _ q75)
   have q78 := @Nat.le_of_ble_eq_true (Nat.succ 509100000) 509200000 rfl
   have q79 := @Iff.mp _ (¬Tropic.Cmp q15 q27 q30 q22) (@Iff.refl _) (Q_gap q78)
   have q80 := Tropic.Mag.weak _ _ _ q64 _ _ (@Tropic.spot_intro q15 _ 4 q30 47 rfl rfl) _ _ q76 (Tropic.Step.cost_lb q15 q30) (Tropic.Step.cmp_z _ _ _ _ q79) (@Tropic.Mag.leftMark q15 _ q64 q27 (@Tropic.Mag.leftMark q15 _ _ q30 q75))
   have q81 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ _ _ (@Tropic.Mag.ofOne q15 _ _ q63)) _ (Tropic.Mag.plus _ _ _ _ q77 _ q80)
   have q82 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                          (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                          Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                          (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                          (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 4 q30 47 rfl rfl
   have q83 := Tropic.checked q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                       (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h => Q 509400000))))
                                       (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25) (Tropic.fork q15 12
                                       (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17 (fun h => q36) fun h =>
                                       q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42)) (Tropic.fork q15 24
     (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49) fun h => q50)
     (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h => q59) fun h =>
     q61))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4))))))) 47 rfl rfl
   have q84 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q82 q79 q23 _ q81 q83
   have q85 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q15 _ _ _ (@Tropic.Mag.leftMark q15 _ _ q25 (@Tropic.Mag.leftMark q15 _ _ _ q72)))
   have q86 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                          (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                          Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                          (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                          (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 7 (Tropic.Step.cost q15 q31) 47 rfl rfl
   have q87 := @Nat.le_of_ble_eq_true (Nat.succ 509200000) 509300000 rfl
   have q88 := @Iff.mp _ (¬Tropic.Cmp q15 q30 q31 q22) (@Iff.refl _) (Q_gap q87)
   have q89 := Tropic.Mag.weak _ _ _ q64 _ _ (@Tropic.spot_intro q15 _ 6 q31 47 rfl rfl) _ _ q86 (Tropic.Step.cost_lb q15 q31) (Tropic.Step.cmp_z _ _ _ _ q88) (@Tropic.Mag.leftMark q15 _ q64 q27 (@Tropic.Mag.leftMark q15 _ _ q30 q75))
   have q90 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q86 q85) _ q89
   have q91 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ _ _ (@Tropic.Mag.ofOne q15 _ _ q63)) _ q90
   have q92 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                          (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                          Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                          (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                          (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 6 q31 47 rfl rfl
   have q93 := Tropic.checked q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                       (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h => Q 509400000))))
                                       (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25) (Tropic.fork q15 12
                                       (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17 (fun h => q36) fun h =>
                                       q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42)) (Tropic.fork q15 24
     (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49) fun h => q50)
     (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h => q59) fun h =>
     q61))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6))))))) 47 rfl rfl
   have q94 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q92 q88 q23 _ q91 q93
   have q95 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q74 q84) q94
   have q96 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                          (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                          Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                          (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                          (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 9 (Tropic.Step.cost q15 (Q 509400000)) 47 rfl rfl
   have q97 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q15 _ _ q25 (@Tropic.Mag.leftMark q15 _ _ _ q72))
   have q98 := @Nat.le_of_ble_eq_true (Nat.succ 509300000) 509400000 rfl
   have q99 := @Iff.mp _ (¬Tropic.Cmp q15 q31 (Q 509400000) q22) (@Iff.refl _) (Q_gap q98)
   have q100 := Tropic.Mag.weak _ _ _ q64 _ _ (@Tropic.spot_intro q15 _ 8 _ 47 rfl rfl) _ _ q96 (Tropic.Step.cost_lb q15 (Q 509400000)) (Tropic.Step.cmp_z _ _ _ _ q99) (@Tropic.Mag.leftMark q15 _ q64 q27
     (@Tropic.Mag.leftMark q15 _ _ q30 q75))
   have q101 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q96 q97) _ q100
   have q102 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ _ _ (@Tropic.Mag.ofOne q15 _ _ q63)) _ q101
   have q103 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 8 (Q 509400000) 47 rfl rfl
   have q104 := Tropic.checked q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                        (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                        Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                        (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                        (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8))))))) 47 rfl rfl
   have q105 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q103 q99 q23 _ q102 q104
   have q106 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 509600000 rfl
   have q107 := @Iff.mp _ (¬Tropic.Cmp q15 (Q 509400000) q25 q22) (@Iff.refl _) (Q_gap q106)
   have q108 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 10 q25 47 rfl rfl
   have q109 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 11 (Tropic.Step.cost q15 q25) 47 rfl rfl
   have q110 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q15 _ _ q30 q75)
   have q111 := Tropic.Mag.weak _ _ _ q64 _ _ q108 _ _ q109 (Tropic.Step.cost_lb q15 q25) (Tropic.Step.cmp_z _ _ _ _ q107) q110
   have q112 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q15 _ _ q25 _ (@Tropic.spot_intro q15 _ 11 _ 47 rfl rfl) (@Tropic.Mag.rightMark q15 _ _ q25 (@Tropic.Mag.leftMark q15 _ _ _ q72))) _ q111
   have q113 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ _ _ (@Tropic.Mag.ofOne q15 _ _ q63)) _ q112
   have q114 := Tropic.checked q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                        (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                        Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                        (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                        (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 10))))))) 47 rfl rfl
   have q115 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q108 q107 q23 _ q113 q114
   have q116 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q95 q105) q115
   have q117 := Tropic.Mag.joinOut _ _ _ _ q116 (@Tropic.Mag.forceOut q15 _ _ q25 q22 _ q63 _ _ q62 q26 q23 _ q73 q69)
   have q120 := fun (q118 : Tropic.Good q15 false false q27) => @Iff.mp (0 < q27) (¬Tropic.Good q15 true true q27) (Tropic.Op.ltNot q15 q17 q27) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q15 q27 true q118)
   have q121 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 3 q27 47 rfl rfl
   have q122 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 12 (Tropic.Step.cost q15 q27) 47 rfl rfl
   have q123 := Tropic.Mag.weak _ _ _ q64 _ _ q121 _ _ q122 (Tropic.Step.cost_lb q15 q27) q120 q110
   have q124 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q15 _ _ q27 _ (@Tropic.spot_intro q15 _ 12 _ 47 rfl rfl) (@Tropic.Mag.rightMark q15 _ q64 q27 (@Tropic.Mag.leftMark q15 _ _ q30 q75))) _ q123
   have q125 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ _ _ (@Tropic.Mag.ofOne q15 _ _ q63)) _ q124
   have q128 := fun (q71 : ¬Tropic.Cmp q15 (Scale.v G) q27 q22) => have q126 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q15 _ 3 q27 47 rfl rfl) q71 q23 _ q125 (@Tropic.checked q15 _ _ 47 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q117 q126) :)
   have q129 := Tropic.Op.impApp _ _ (@Scale.res_approx G q27) (Classical.byContradiction q128)
   have q130 := @Iff.mp _ (¬Tropic.Cmp q15 (Scale.v G) q22 q29) (@Iff.refl _) q129
   have q134 := Tropic.Mag.ofUnit _ _ q65 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofInv q15 _ q30 _ q82 q34 _ (@Tropic.spot_intro q15 _ 16 q34 47 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q79)))
   have q139 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 32 q52 47 rfl rfl
   have q140 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 33 q53 47 rfl rfl
   have q145 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q15 q65)
   have q151 := fun (q133 : ¬Tropic.Cmp q15 (Scale.v G) q54 q22) => have q138 := (fun (q135 : Tropic.Good q15 false false q52) => have q136 := (Iff.mpr (Tropic.Step.inv_good q15 q52 q53 rfl false false) q135 :);
     have q137 := (Tropic.Step.prod_right _ q34 _ q54 (Tropic.Op.divRow q15 q34 q52) q136 :); (Tropic.Step.cmp_z _ _ _ _ q133 q137 :) :); have q141 := (Tropic.Mag.ofInv _ _ _ _ q139 _ _ q140 (@Eq.refl (Hy ℝ) q53) q138 :);
     have q142 := (Tropic.Mag.ofUnit _ _ q65 _ (Tropic.Mag.negUnit _ _ _ q141) :); have q143 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q15 _ q65 _ (@Tropic.Mag.ofUnit q15 _ q65 _ (@Tropic.Mag.ofOne q15 _ _ q63)) 3) _
     (Tropic.Mag.plus _ _ _ _ q134 _ q142) :); have q144 := (Tropic.X.Gap.lower _ _ (Tropic.X.G.gap _ _ _ (XRTrop.hnat breadth) rfl) q138 :); have q146 := (Tropic.Mag.weak _ _ _ q64 _ _ q63 _ _ q139 q144 q23 q145 :);
     have q147 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q15 _ q65 q27 q22 _ q63 q30 _ q82 q79 q23) _ q146 :); have q148 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q65 _ (@Tropic.Mag.ofMul q15 _ q34 _
     (@Tropic.spot_intro q15 _ 16 q34 47 rfl rfl) q53 _ q140 q54 _ (@Tropic.spot_intro q15 _ 34 q54 47 rfl rfl) (Tropic.Op.divRow q15 q34 q52) (@Tropic.Step.cmp_z q15 _ q54 q22 q133))) _ q147 :);
     have q149 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q15 _ 34 q54 47 rfl rfl) q133 q23 _ (Tropic.Mag.plus _ _ _ _ q143 _ q148) (@Tropic.checked q15 _ _ 47 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q149) :)
   have q152 := Tropic.Op.impApp _ _ (@Scale.res_approx G q54) (Classical.byContradiction q151)
   have q153 := @Iff.mp _ (¬Tropic.Cmp q15 (Scale.v G) q22 q61) (@Iff.refl _) q152
   have q159 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q15 q43 _) (@Iff.mp _ _ (@RTrop.eq G _ _) (@ht G qi1)))
   have q160 := Tropic.Op.subRow q15 q43 (Scale.R.val (Scale.res G tread))
   have q161 := Tropic.X.NF.atom q15 (Scale.R.val (Scale.res G tread))
   have q162 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) (Scale.R.val (Scale.res G tread)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q163 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q43 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
   have q164 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q162 q163
   have q165 := Tropic.X.NF.sub _ _ _ _ _ _ _ q160 (Tropic.X.NF.atom q15 q43) q161 q164
   have q167 := Tropic.Mag.rootMark q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 q64 q30) q31) (Q 509400000)) q25) (Scale.v G))
   have q168 := Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ q63 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rightMark _ _ _ _ q167)
   have q169 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q62 q68 q23 _ q168 q69
   have q170 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q15 _ _ _ (@Tropic.Mag.leftMark q15 _ _ q25 (@Tropic.Mag.leftMark q15 _ _ _ q167)))
   have q171 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q15 _ _ _ (@Tropic.Mag.leftMark q15 _ _ q25 (@Tropic.Mag.leftMark q15 _ _ _ q167)))
   have q172 := Tropic.Mag.weak _ _ _ q64 _ _ q92 _ _ q86 (Tropic.Step.cost_lb q15 q31) (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Mag.leftMark _ _ _ _ q171)
   have q173 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q86 q170) _ q172
   have q174 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ _ _ (@Tropic.Mag.ofOne q15 _ _ q63)) _ q173
   have q175 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q92 q88 q23 _ q174 q93
   have q176 := Tropic.Mag.marked _ _ _ _ _ q96 (@Tropic.Mag.rightMark q15 _ _ _ (@Tropic.Mag.leftMark q15 _ _ q25 (@Tropic.Mag.leftMark q15 _ _ _ q167)))
   have q177 := Tropic.Mag.plus _ _ _ _ q176 _ (@Tropic.Mag.weak q15 _ _ q64 _ _ q103 _ _ q96 (Tropic.Step.cost_lb q15 (Q 509400000)) (Tropic.Step.cmp_z _ _ _ _ q99) (Tropic.Mag.leftMark _ _ _ _ q171))
   have q178 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ _ _ (@Tropic.Mag.ofOne q15 _ _ q63)) _ q177
   have q179 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q103 q99 q23 _ q178 q104
   have q180 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q169 q175) q179
   have q181 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q15 _ _ q25 _ q109 (@Tropic.Mag.rightMark q15 _ _ q25 (@Tropic.Mag.leftMark q15 _ _ _ q167))) _ (@Tropic.Mag.weak q15 _ _ q64 q25 _ q108 _ _ q109 (Tropic.Step.cost_lb q15 q25)
     (Tropic.Step.cmp_z _ _ _ _ q107) (Tropic.Mag.leftMark _ _ _ _ q171))
   have q182 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ _ _ (@Tropic.Mag.ofOne q15 _ _ q63)) _ q181
   have q183 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q108 q107 q23 _ q182 q114
   have q184 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q180 q183) (@Tropic.Mag.forceOut q15 _ _ q25 q22 _ q63 _ _ q62 q26 q23 _ q168 q69)
   have q186 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q15 _ q65 _ (@Tropic.Mag.ofUnit q15 _ q65 _ (@Tropic.Mag.ofOne q15 _ _ q63)) 2) _ (@Tropic.Mag.plus q15 _ q65 _ q134 _
     (@Tropic.Mag.strong q15 _ q65 q27 q22 _ q63 q30 _ q82 q79 q23))
   have q189 := fun (q185 : ¬Tropic.Cmp q15 (Scale.v G) q34 q22) => have q187 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ (@Tropic.spot_intro q15 _ 16 q34 47 rfl rfl) q185 q23 _ q186 (@Tropic.checked q15 _ _ 47 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q187) :)
   have q190 := Tropic.Op.impApp _ _ (@Scale.res_approx G tread) (Classical.byContradiction q189)
   have q191 := @Iff.mp _ (¬Tropic.Cmp q15 (Scale.v G) q22 q33) (@Iff.refl _) q190
   have q194 := fun (q192 : Tropic.Good q15 false false q34) => Tropic.Step.cmp_z _ _ _ _ q79 (@Iff.mp _ _ (@Tropic.Step.inv_good q15 q30 q34 rfl _ _) q192)
   have q196 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 q64 q30) q31) (Q 509400000)) q25) (Scale.v G)) _ (@Tropic.Mag.negUnit q15 _ _
     (@Tropic.Mag.ofOne q15 _ _ q63))
   have q197 := Tropic.Mag.ofUnit _ _ (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 q64 q30) q31) (Q 509400000)) q25) (Scale.v G)) _ (@Tropic.Mag.ofInv q15 _ q30 _ q82 q34 _
     (@Tropic.spot_intro q15 _ 16 q34 47 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q79))
   have q202 := fun (q166 : Tropic.Promo q15 true q34 q33) => have q195 := (Tropic.Step.cmp_link _ q64 _ _ (Tropic.Step.promo_cmp _ _ _ _ q166) q194 :); have q198 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q15 _ _ q30 _ q76
     (@Tropic.Mag.rightMark q15 _ q64 q30 q171)) _ (@Tropic.Mag.plus q15 _ _ _ (@Tropic.Mag.weak q15 _ _ q64 q30 _ q82 _ _ q76 (Tropic.Step.cost_lb q15 q30) (Tropic.Step.cmp_z _ _ _ _ q79) (Tropic.Mag.leftMark _ _ _ _ q171)) _
     (@Tropic.Mag.weak q15 _ _ q64 q34 _ (@Tropic.spot_intro q15 _ 16 q34 47 rfl rfl) q33 _ (@Tropic.spot_intro q15 _ 15 q33 47 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q166) q194 (Tropic.Mag.leftMark _ _ _ _ q171))) :);
     have q199 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q196 _ q197) _ q198 :); have q200 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 15 q33 47 rfl rfl) _ _ q63 q191 q195 _ q199
     (@Tropic.checked q15 _ _ 47 rfl rfl) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q184 q200) :)
   have q203 := Tropic.Op.subRow q15 q34 (Scale.R.val (Scale.res G tread))
   have q204 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
   have q205 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q162 q204
   have q206 := Tropic.X.NF.sub _ _ _ _ _ _ _ q203 (Tropic.X.NF.atom q15 q34) q161 q205
   have q207 := Tropic.X.D.lack q15 q34 true q33 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) (Scale.R.val (Scale.res G tread))
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q15))))) q206 q202
   have q208 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q15))
   have q209 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q210 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q162 q209 q208
   have q211 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q43 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
   have q212 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q34 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q43 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))))
   have q213 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q162 q211 q212
   have q214 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q34 _ _ _ q165 q159) (Tropic.X.D.negate _ _ _ _ _ q207 q210) q213
   have q215 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q43 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q217 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q43 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q218 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
   have q219 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q217 q218
   have q220 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q34 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q224 := fun (q158 : ¬Tropic.Promo q15 true q34 q43) => have q216 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q15 q34 _ q43 _ (Tropic.X.NF.atom q15 q43) q158) q215 :); have q221 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q216 q214 q219) (Tropic.X.NF.atom q15 q34) q220 :); have q222 := (Iff.mp (Tropic.Step.inv_good q15 q30 q34 rfl true true) q221 :);
     (@Iff.mp (0 < q30) (¬Tropic.Good q15 true true q30) (Tropic.Op.ltNot q15 q17 q30) (@And.left _ _ (@Q_large _)) q222 :)
   have q225 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q224)
   have q228 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q15 q16 q46) (@Iff.mp _ _ (@RTrop.eq G q11 _) (@share G qi1 T qi2 qi3 qi4 κ C V pos z)))
   have q229 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q46 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q230 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q16 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
   have q231 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q230)
   have q232 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q229 q231
   have q233 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q16 q46) (Tropic.X.NF.atom q15 q16) (Tropic.X.NF.atom q15 q46) q232
   have q234 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q230 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q235 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q234 q229 q208
   have q236 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q16 _ _ _ q233 q228) q235
   have q237 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q46 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q239 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q230)
   have q240 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q229 q239
   have q241 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q230 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q244 := fun (q227 : ¬Tropic.Promo q15 true q16 q46) => have q238 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q15 q16 _ q46 _ (Tropic.X.NF.atom q15 q46) q227) q237 :); have q242 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q238 q236 q240) (Tropic.X.NF.atom q15 q16) q241 :); (@Iff.mp (q19 < q16) (¬Tropic.Good q15 true true q16) (Tropic.Op.ltNot q15 q17 q16) (Iff.mp (@RTrop.lt G 0 q11) q18) q242 :)
   have q245 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q244)
   have q247 := fun (q226 : Tropic.Good q15 false false q38) => have q246 := (Iff.mpr (Tropic.Step.inv_good q15 q38 q46 rfl false false) q226 :); (Tropic.Step.cmp_link _ q64 _ _ q245 q21 q246 :)
   have q257 := fun (q255 : ¬Tropic.Good q15 true false q16) => @Iff.mp (q19 < q16) (¬Tropic.Good q15 true true q16) (Tropic.Op.ltNot q15 q17 q16) (Iff.mp (@RTrop.lt G 0 q11) q18) (Tropic.Step.sign_cover _ _ q255)
   let q259 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q32 (nat_lit 1) q230)
   have q260 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q15) q230
   have q261 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) q32 _ _ _ 1 q260
   have q262 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q261 rfl
   have q263 := Tropic.X.NF.mul q15 q32 q16 q37 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q230) q259 (@Eq.refl (Hy ℝ) q37) (Tropic.X.NF.atom q15 q32) (Tropic.X.NF.atom q15 q16) q262
   let q264 := q40 + Scale.R.val ((pearl G)⁻¹ * q11)
   let q265 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q40 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
   let q266 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q265
   have q267 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q15) q266 q259
   have q268 := Tropic.X.NF.add q15 q40 q37 q264 q266 q259 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) q266 q259) (@Eq.refl (Hy ℝ) q264) (Tropic.X.NF.atom q15 q40) q263 q267
   have q269 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q265 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q270 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q32 (nat_lit 1) q230) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q271 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q39 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
   have q272 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q270 q271
   have q273 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q269 q272 q271
   have q274 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q39 q264) (Tropic.X.NF.atom q15 q39) q268 q273
   let q276 := Tropic.Op.sub q15 q39 q264
   let q280 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q265) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q15) q39 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
   have q281 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q269 q271
   have q282 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q39 q40) (Tropic.X.NF.atom q15 q39) (Tropic.X.NF.atom q15 q40) q281
   have q284 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q39 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q285 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q269 q284 q208
   have q286 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q32 (nat_lit 1) q230))
   have q287 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q284 q286
   have q288 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q32 (nat_lit 1) q230))
   have q289 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q269 q287 q288
   have q298 := fun (q296 : ¬Tropic.Good q15 true false q43) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q224) (Tropic.Step.sign_cover _ _ q296)
   have q301 := fun (q299 : ¬Tropic.Good q15 true false q38) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q244) (@Iff.mpr _ _ (@Tropic.Step.inv_good q15 q38 q46 rfl _ _) (@Tropic.Step.sign_cover q15 q38 q299))
   have q305 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q15) q259 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q39 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q15))))
   have q306 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q15) q266 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) q259 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q39
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))))
   have q307 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q305 q306
   have q309 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q265 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q310 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q39 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q311 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q32 (nat_lit 1) q230) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q312 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q311 q310 q208
   have q313 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q309 q312 q208
   let q320 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q38 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
   have q321 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q15) q320
   have q322 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) q40 _ _ _ 1 q321
   have q323 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q322 (@Eq.refl Bool true)
   have q324 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) q39 _ _ _ 1 q321
   have q325 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q324 rfl
   have q326 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q40 (nat_lit 1) q320)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q39 (nat_lit 1) q320))
   have q327 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q323 q325 q326
   let q328 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q39 (nat_lit 1) q320)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q40 (nat_lit 1) q320))
   have q329 := Tropic.X.NF.mul q15 q38 q41 q42 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q320) q280 q328 rfl (Tropic.X.NF.atom q15 q38) q282 q327
   have q330 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q15) q320
   have q331 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) q43 _ _ _ 1 q330
   have q332 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) q39 _ _ _ 1 q331
   have q333 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q332 (@Eq.refl Bool true)
   have q334 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) q40 _ _ _ 1 q331
   have q335 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q334 (@Eq.refl Bool true)
   let q336 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q43 (nat_lit 1) q320
   let q337 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q39 (nat_lit 1) q336)
   let q338 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q40 (nat_lit 1) q336)
   have q339 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q15) q337 q338
   have q340 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q333 q335 q339
   let q341 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) q338 q337
   have q342 := Tropic.X.NF.mul q15 q43 q42 q45 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q43 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))) q328 q341 rfl
     (Tropic.X.NF.atom q15 q43) q329 q340
   let q343 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) (Scale.R.val q35) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
   let q344 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q343) q338) q337
   have q345 := Tropic.Op.subRow q15 q45 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val q35))
   have q346 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q15) q343
   have q347 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q346 rfl
   have q348 := Tropic.X.NF.scale q15 (Scale.R.val q35) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val q35)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15)
     (⟨1, 0, 0⟩) q343) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q343) 0 2 1 0 rfl (@Tropic.Op.scaleMul q15 _ _ _ 1 2 rfl (@Tropic.Op.castRow q15 2)) (Tropic.X.NF.atom q15 (Scale.R.val q35)) q347
   have q349 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q15) q338 q337
   have q350 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q343 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q351 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) q338
   have q352 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q350 q351
   have q353 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q352 q349
   have q354 := Tropic.X.NF.sub q15 q45 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val q35)) q58 q341 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15)
     (⟨2, 0, 0⟩) q343) q344 q345 q342 q348 q353
   have q355 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q40 (nat_lit 1) q336) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q356 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q350 q355 q208
   have q357 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q39 (nat_lit 1) q336) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q358 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q356 q357 q208
   let q361 := Tropic.Mag.join q15 (Tropic.Mag.join q15 q27 q47) q30
   have q362 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q15 q361)
   have q363 := Tropic.Mag.weak _ _ _ q64 _ _ q82 _ _ q76 (Tropic.Step.cost_lb q15 q30) (Tropic.Step.cmp_z _ _ _ _ q79) (Tropic.Mag.twoMark q15 q361)
   have q364 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q76 q362) _ q363
   have q365 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ _ _ (@Tropic.Mag.ofOne q15 _ _ q63)) _ q364
   have q366 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q82 q79 q23 _ q365 q83
   have q369 := fun (q367 : Tropic.Cmp q15 q47 q22 q36) => Iff.mp (@Iff.refl _) (@trim_pair_le _ qi1 _ _ _ _ qi2 qi3 qi4 pos z A) (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q367)
   have q372 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 14 q32 47 rfl rfl
   have q373 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 18 q16 47 rfl rfl
   have q374 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 19 q37 47 rfl rfl
   have q377 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 20 q38 47 rfl rfl
   have q378 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 21 q41 47 rfl rfl
   have q379 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 22 q42 47 rfl rfl
   have q385 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q361 _ (@Tropic.Mag.ofInv q15 _ q30 _ q82 q34 _ (@Tropic.spot_intro q15 _ 16 q34 47 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q79))) _ (@Tropic.Mag.marked q15 _ q361 q27 _ q122
     (@Tropic.Mag.leftMark q15 q361 q27 q47 (@Tropic.Mag.leftMark q15 q361 _ q30 (Tropic.Mag.rootMark q15 q361))))
   have q387 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q15 _ q361 _ (@Tropic.Mag.weak q15 _ q361 q64 q27 _ q121 _ _ q122 (Tropic.Step.cost_lb q15 q27) q120 (Tropic.Mag.twoMark q15 q361)) _ (Tropic.Mag.marked _ _ _ _ _ q76 q362)) _
     (@Tropic.Mag.plus q15 _ q361 _ q363 _ (@Tropic.Mag.weak q15 _ q361 q64 q34 _ (@Tropic.spot_intro q15 _ 16 q34 47 rfl rfl) q43 _ (@Tropic.spot_intro q15 _ 23 q43 47 rfl rfl) q225 q194 (Tropic.Mag.twoMark q15 q361)))
   have q392 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q65 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofOne q15 _ _ q63))) 2
   have q394 := Tropic.X.G.upper q15 (XRTrop.residue G) q32 (XRTrop.val G ((pearl G)⁻¹)) (@Eq.refl Bool true)
   have q396 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 13 q28 47 rfl rfl
   have q397 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 2 q29 47 rfl rfl
   let q403 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q28 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
   let q404 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q403)
   have q405 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q403 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q406 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
   have q407 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q405 q406
   have q408 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q27 q28) (Tropic.X.NF.atom q15 q27) (Tropic.X.NF.atom q15 q28) q407
   have q409 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q411 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q412 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q403)
   have q413 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q411 q412
   have q419 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q15 q16 q46) (@Iff.mp _ _ (@RTrop.eq G q11 _) (@share G qi1 T qi2 qi3 qi4 κ C V pos z)))
   have q421 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q46 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
   have q422 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q241 q421
   have q426 := fun (q418 : ¬Tropic.Cmp q15 q64 q46 q16) => have q420 := (Tropic.X.D.small q15 true q46 true q16 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q230) (Tropic.X.NF.atom q15 q16) q418 :);
     have q423 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q420 q234) (Tropic.X.D.good _ _ q46 _ _ _ q233 q419) q422 :); have q424 := (Tropic.X.D.doneNeg _ _ _ _ _ q423 (Tropic.X.NF.atom q15 q46) q229 :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q244) q424 :)
   have q427 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 25 q46 47 rfl rfl) _ _ q373 (Classical.byContradiction q426) (Tropic.Step.cmp_link _ q64 _ _ q245 q21) (Tropic.Mag.twoMark q15 q361)
   have q431 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q361 _ (@Tropic.Mag.ofOne q15 _ _ q63)) _ (@Tropic.Mag.marked q15 _ q361 q47 _ (@Tropic.spot_intro q15 _ 26 q48 47 rfl rfl) (@Tropic.Mag.rightMark q15 q361 q27 q47
     (@Tropic.Mag.leftMark q15 q361 _ q30 (Tropic.Mag.rootMark q15 q361))))
   have q434 := Tropic.Mag.rootMark q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 q64 q31) (Q 509400000)) q25) (Scale.v G))
   have q435 := Tropic.Mag.weak _ _ _ _ _ _ q62 _ _ q63 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rightMark _ _ _ _ q434)
   have q436 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q62 q68 q23 _ q435 q69
   have q437 := Tropic.Mag.marked _ _ _ _ _ q96 (@Tropic.Mag.rightMark q15 _ _ _ (@Tropic.Mag.leftMark q15 _ _ q25 (@Tropic.Mag.leftMark q15 _ _ _ q434)))
   have q438 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q15 _ _ _ (@Tropic.Mag.leftMark q15 _ _ q25 (@Tropic.Mag.leftMark q15 _ _ _ q434)))
   have q439 := Tropic.Mag.weak _ _ _ q64 _ _ q103 _ _ q96 (Tropic.Step.cost_lb q15 (Q 509400000)) (Tropic.Step.cmp_z _ _ _ _ q99) q438
   have q440 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ _ _ (@Tropic.Mag.ofOne q15 _ _ q63)) _ (Tropic.Mag.plus _ _ _ _ q437 _ q439)
   have q441 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q103 q99 q23 _ q440 q104
   have q442 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q15 _ _ q25 _ q109 (@Tropic.Mag.rightMark q15 _ _ q25 (@Tropic.Mag.leftMark q15 _ _ _ q434))) _ (@Tropic.Mag.weak q15 _ _ q64 q25 _ q108 _ _ q109 (Tropic.Step.cost_lb q15 q25)
     (Tropic.Step.cmp_z _ _ _ _ q107) q438)
   have q443 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ _ _ (@Tropic.Mag.ofOne q15 _ _ q63)) _ q442
   have q444 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q108 q107 q23 _ q443 q114
   have q445 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q436 q441) q444
   have q446 := Tropic.Mag.joinOut _ _ _ _ q445 (@Tropic.Mag.forceOut q15 _ _ q25 q22 _ q63 _ _ q62 q26 q23 _ q435 q69)
   have q449 := fun (q447 : Tropic.Good q15 false false q48) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q447)
   have q452 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q15 _ _ _ (@Tropic.Mag.leftMark q15 _ _ q25 (@Tropic.Mag.leftMark q15 _ _ _ q434)))
   have q453 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q86 q452) _ (@Tropic.Mag.weak q15 _ _ q64 q31 _ q92 _ _ q86 (Tropic.Step.cost_lb q15 q31) (Tropic.Step.cmp_z _ _ _ _ q88) q438)
   have q462 := @Iff.mp _ (¬Tropic.Cmp q15 q64 q31 q22) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q463 := Tropic.checked q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                        (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                        Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                        (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                        (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 26))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 26)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 27))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6))))))) 47 rfl rfl
   let q466 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q47 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
   have q468 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q466 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q469 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q466)
   have q470 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q466 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q471 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
   have q472 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q470 q471
   have q473 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q31 q47) (Tropic.X.NF.atom q15 q31) (Tropic.X.NF.atom q15 q47) q472
   have q474 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q475 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q474 q470 q208
   have q477 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
   have q478 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q470 q477
   have q480 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q31 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q488 := fun (q432 : Tropic.Cmp q15 q64 q48 q22) => have q450 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 26 q48 47 rfl rfl) _ _ q63 q432 q449 q438 :); have q451 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.scaleLB q15 _ _ q47 _ (@Tropic.spot_intro q15 _ 26 q48 47 rfl rfl)) _ q450 :); have q456 := (fun (q433 : ¬Tropic.Cmp q15 (Scale.v G) q31 q22) => have q454 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q92 q433 q23 _
     (Tropic.Mag.plus _ _ _ _ q451 _ q453) (@Tropic.checked q15 _ _ 47 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q446 q454) :) :); have q457 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q31)
     (Classical.byContradiction q456) :); have q458 := (@Iff.mp _ (¬Tropic.Cmp q15 (Scale.v G) q22 q49) (@Iff.refl _) q457 :); have q465 := (fun (q460 : Tropic.Promo q15 true q31 q47) => have q461 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q15 _ q64 q64 q47 _ (@Tropic.spot_intro q15 _ 27 q47 47 rfl rfl) q48 _ (@Tropic.spot_intro q15 _ 26 q48 47 rfl rfl) (Tropic.Step.cost_lb q15 q47) (@Tropic.Step.cmp_link q15 q64 q31 q47
     (@Tropic.Step.promo_cmp q15 q31 q47 _ q460) (Tropic.Step.cmp_z _ _ _ _ q88)) (@Tropic.Mag.rootMark q15 q64)) _ (@Tropic.Mag.plus q15 _ q64 _ (@Tropic.Mag.weak q15 _ q64 q64 q48 _
     (@Tropic.spot_intro q15 _ 26 q48 47 rfl rfl) q22 _ q63 q432 q449 (@Tropic.Mag.rootMark q15 q64)) _ (@Tropic.Mag.weak q15 _ q64 q64 q31 _ q92 q47 _ (@Tropic.spot_intro q15 _ 27 q47 47 rfl rfl) (@Tropic.Step.promo_cmp q15 q31 q47 _ q460)
     (Tropic.Step.cmp_z _ _ _ _ q88) (@Tropic.Mag.rootMark q15 q64))) :); have q464 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q92 q462 q23 _ q461 q463 :); (Tropic.Mag.finish _ _ q464 :) :); have q467 := (Tropic.X.D.lack q15 q31 true q47
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q466) (Tropic.X.NF.atom q15 q47) q465 :); have q483 := (fun (q459 : ¬Tropic.Promo q15 true q31 q49) => have q476 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.lack q15 q31 true q49 q469 q473 q459) q475 :); have q479 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q467 q468) q476 q478 :); have q481 := (Tropic.X.D.doneNeg _ _ _ _ _ q479
     (Tropic.X.NF.atom q15 q31) q480 :); (@Iff.mp (0 < q31) (¬Tropic.Good q15 true true q31) (Tropic.Op.ltNot q15 q17 q31) (@And.left _ _ (@Q_large _)) q481 :) :); have q484 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q483) :); have q485 := (Tropic.Step.cmp_link _ q64 _ _ q484 (Tropic.Step.cmp_z _ _ _ _ q88) :); have q486 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 28 q49 47 rfl rfl) _ _ q63 q458 q485 _
     (@Tropic.Mag.plus q15 _ q65 _ (@Tropic.Mag.strong q15 _ q65 q30 q22 _ q63 q31 _ q92 q88 q23) _ (@Tropic.Mag.weak q15 _ q65 q64 q31 _ q92 q49 _ (@Tropic.spot_intro q15 _ 28 q49 47 rfl rfl) q484 (Tropic.Step.cmp_z _ _ _ _ q88) q145))
     (@Tropic.checked q15 _ _ 47 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q486) :)
   have q489 := Tropic.Step.cmp_link _ q64 _ _ (Tropic.Step.cost_ub _ _ q488) q449
   have q490 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 27 q47 47 rfl rfl
   have q491 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 26 q48 47 rfl rfl
   have q492 := Tropic.Mag.weak _ _ _ q64 _ _ q490 _ _ q491 (Tropic.Step.cost_lb q15 q47) q489 (Tropic.Mag.twoMark q15 q361)
   have q498 := fun (q495 : ¬Tropic.Cmp q15 (Scale.v G) q31 q22) => have q496 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q92 q495 q23 _ (@Tropic.Mag.plus q15 _ _ _ (@Tropic.Mag.ofUnit q15 _ _ _
     (@Tropic.Mag.ofOne q15 _ _ q63)) _ q453) q93 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q446 q496) :)
   have q499 := Tropic.Op.impApp _ _ (@Scale.res_approx G q31) (Classical.byContradiction q498)
   have q500 := @Iff.mp _ (¬Tropic.Cmp q15 (Scale.v G) q22 q49) (@Iff.refl _) q499
   have q504 := fun (q494 : Tropic.Promo q15 true q31 q49) => have q501 := (Tropic.Step.cmp_link _ q64 _ _ (Tropic.Step.promo_cmp _ _ _ _ q494) (Tropic.Step.cmp_z _ _ _ _ q88) :); have q502 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q15 _ 28 q49 47 rfl rfl) _ _ q63 q500 q501 _ (@Tropic.Mag.plus q15 _ q65 _ (@Tropic.Mag.strong q15 _ q65 q30 q22 _ q63 q31 _ q92 q88 q23) _ (@Tropic.Mag.weak q15 _ q65 q64 q31 _ q92 q49 _
     (@Tropic.spot_intro q15 _ 28 q49 47 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q494) (Tropic.Step.cmp_z _ _ _ _ q88) q145)) (@Tropic.checked q15 _ _ 47 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q502) :)
   have q505 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q473 q504) q475
   have q509 := fun (q493 : ¬Tropic.Promo q15 true q31 q47) => have q506 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q15 _ q31 _ _ (@Tropic.X.D.lack q15 q31 _ q47 _ (Tropic.X.NF.atom q15 q47) q493) q468) q505 q478 :);
     have q507 := (Tropic.X.D.doneNeg _ _ _ _ _ q506 (Tropic.X.NF.atom q15 q31) q480 :); (@Iff.mp (0 < q31) (¬Tropic.Good q15 true true q31) (Tropic.Op.ltNot q15 q17 q31) (@And.left _ _ (@Q_large _)) q507 :)
   have q510 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q509)
   have q511 := Tropic.Mag.weak _ _ _ q64 _ _ q92 _ _ q490 q510 (Tropic.Step.cmp_z _ _ _ _ q88) (Tropic.Mag.twoMark q15 q361)
   have q512 := Tropic.Mag.plus _ _ _ _ q431 _ (Tropic.Mag.plus _ _ _ _ q492 _ q511)
   have q513 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q92 q88 q23 _ q512 (@Tropic.checked q15 _ _ 47 rfl (@Eq.refl Bool true))
   have q517 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))
   have q518 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q517 (@Eq.refl Bool true)
   have q519 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q343)
   have q520 := Tropic.X.NF.sub q15 (Scale.R.val q35) q17 (Scale.R.val q35 - q19) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q343) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q15)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q343) (Tropic.Op.subRow q15 (Scale.R.val q35) q17) (Tropic.X.NF.atom q15 (Scale.R.val q35)) (@Eq.refl (Hy ℝ) q17) q519
   have q521 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q343 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q522 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
   have q523 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q521 q522
   have q524 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q36 (Scale.R.val q35 - q19)) (Tropic.X.NF.atom q15 q36) q520 q523
   have q525 := Tropic.X.D.good _ true q45 false _ _ q524 (Tropic.Op.maxX q15 (Scale.R.val q35 - q19) q17)
   have q526 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 2, 0⟩) q346 rfl
   have q527 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q517 rfl
   have q528 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q343)
   have q529 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ q527 q526 q528
   have q530 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q531 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 2, 0⟩) q343)
   have q532 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q530 q531
   have q534 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q343 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q535 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q40 (nat_lit 1) q336))
   have q536 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q534 q535
   have q537 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q40 (nat_lit 1) q336)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q39 (nat_lit 1) q336))
   have q538 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q536 q537
   have q539 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q40 (nat_lit 1) q336) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q540 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q39 (nat_lit 1) q336) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q541 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q539 q540 q208
   have q545 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q534 q539 q208
   have q546 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
   have q547 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q540 q546
   have q548 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
   have q549 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q545 q547 q548
   have q550 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q59 q58) (Tropic.X.NF.atom q15 q59) q354 q549
   have q551 := Tropic.X.D.good _ true q58 false _ _ q550 (@Tropic.Op.maxX q15 q58 _)
   have q553 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q554 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q555 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q39 (nat_lit 1) q336))
   have q556 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q554 q555
   have q557 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨2, 0, 0⟩) q343) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q40 (nat_lit 1) q336))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q39 (nat_lit 1) q336))
   have q558 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q556 q557
   have q560 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q545 q540 q208
   let q563 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q50 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))
   let q564 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q40 (nat_lit 1) q563)
   have q565 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q15) q563
   have q566 := @Cash.Proof.preR _ (Tropic.X.NF.setup q15) q40 _ _ _ 1 q565
   have q567 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q566 rfl
   have q568 := Tropic.X.NF.mul q15 q50 q40 q51 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q563) q266 q564 (@Eq.refl (Hy ℝ) q51) (Tropic.X.NF.atom q15 q50) (Tropic.X.NF.atom q15 q40) q567
   have q569 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q40 (nat_lit 1) q563)
   have q570 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q569 (@Eq.refl Bool true)
   have q572 := Tropic.Op.subRow q15 q59 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val (Bins.err (bins G) * q2)))
   have q573 := Tropic.Op.scaleMul q15 2 q51 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val (Bins.err (bins G) * q2))) 1 2 rfl (Tropic.Op.castRow q15 2)
   have q574 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q569 rfl
   have q575 := Tropic.X.NF.scale q15 q51 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val (Bins.err (bins G) * q2))) q564 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15)
     (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q40 (nat_lit 1) q563)) 0 2 1 0 (@Eq.refl Bool true) q573 q568 q574
   have q576 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q40 (nat_lit 1) q563) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q577 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q576 q548
   have q578 := Tropic.X.NF.sub _ _ _ _ _ _ _ q572 (Tropic.X.NF.atom q15 q59) q575 q577
   have q579 := @Iff.mp (Scale.R.val |q55 - q57| ≤ Scale.R.val (2 * (Bins.err (bins G) * q2))) (@Tropic.Good q15 true true (@Tropic.Op.sub q15 q59 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
     (@Scale.R.val G 2) (Scale.R.val (Bins.err (bins G) * q2))))) (@Tropic.Op.leSub q15 q59 _) (@Iff.mp _ _ (@RTrop.le G _ _) h)
   have q580 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q576 q553 q208
   have q581 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q59 _ _ _ q578 q579) q580
   have q582 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q59 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
   have q583 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q576 q582
   have q587 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q15 q50 q60) (@Iff.mp _ _ (@RTrop.eq G _ _) (@err G qi1)))
   have q588 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q60 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q589 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q563)
   have q590 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q588 q589
   have q591 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q50 q60) (Tropic.X.NF.atom q15 q50) (Tropic.X.NF.atom q15 q60) q590
   have q592 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q563 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q593 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q588 q592 q208
   have q594 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q50 _ _ _ q591 q587) q593
   have q595 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))
   have q596 := @Cash.Proof.preL _ (Tropic.X.NF.setup q15) q34 _ _ _ 1 q595
   have q597 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q15) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q596 (@Eq.refl Bool true)
   have q598 := Tropic.X.NF.mul _ q34 _ q54 _ _ _ (Tropic.Op.divRow q15 q34 q52) (Tropic.X.NF.atom q15 q34) (Tropic.X.NF.atom q15 q53) q597
   let q600 := Tropic.Mag.join q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 q27 q30) q31) (Q 509400000)
   have q601 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q15 q600)
   have q602 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q601)
   have q603 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q76 q602) _ (@Tropic.Mag.weak q15 _ q600 q64 q30 _ q82 _ _ q76 (Tropic.Step.cost_lb q15 q30) (Tropic.Step.cmp_z _ _ _ _ q79) (@Tropic.Mag.twoMark q15 q600))
   have q604 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ _ _ (@Tropic.Mag.ofOne q15 _ _ q63)) _ q603
   have q605 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q82 q79 q23 _ q604 q83
   have q606 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q600 _ (@Tropic.Mag.ofOne q15 _ _ q63)) _ (@Tropic.Mag.plus q15 _ q600 _ (@Tropic.Mag.marked q15 _ q600 q31 _ q86 (@Tropic.Mag.rightMark q15 q600 _ q31 q601)) _
     (@Tropic.Mag.weak q15 _ q600 q64 q31 _ q92 _ _ q86 (Tropic.Step.cost_lb q15 q31) (Tropic.Step.cmp_z _ _ _ _ q88) (@Tropic.Mag.twoMark q15 q600)))
   have q607 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q92 q88 q23 _ q606 q93
   have q608 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q600 _ (@Tropic.Mag.ofOne q15 _ _ q63)) _ (@Tropic.Mag.plus q15 _ q600 _ (@Tropic.Mag.marked q15 _ q600 _ _ q96 (@Tropic.Mag.rightMark q15 q600 _ _
     (Tropic.Mag.rootMark q15 q600))) _ (@Tropic.Mag.weak q15 _ q600 q64 _ _ q103 _ _ q96 (Tropic.Step.cost_lb q15 (Q 509400000)) (Tropic.Step.cmp_z _ _ _ _ q99) (@Tropic.Mag.twoMark q15 q600)))
   have q609 := Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q103 q99 q23 _ q608 q104
   have q610 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q605 q607) q609
   have q616 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 29 q50 47 rfl rfl
   have q617 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 30 q40 47 rfl rfl
   have q618 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 31 q51 47 rfl rfl
   have q624 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q625 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q52 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
   have q626 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q624 q625
   have q627 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q52 q25) (Tropic.X.NF.atom q15 q52) (Tropic.X.NF.atom q15 q25) q626
   have q628 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q15 q52 q25) (@QN_cast _))
   have q629 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q52 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q631 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q52 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q632 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
   have q633 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q631 q632
   have q637 := fun (q623 : ¬Tropic.Cmp q15 q64 q25 q52) => have q630 := (Tropic.X.D.small q15 true q25 true q52 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q52 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))) (Tropic.X.NF.atom q15 q52) q623 :); have q634 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q630 q629) (Tropic.X.D.good _ _ q25 _ _ _ q627 q628) q633 :);
     have q635 := (Tropic.X.D.doneNeg _ _ _ _ _ q634 (Tropic.X.NF.atom q15 q25) q624 :); (@Iff.mp (0 < q25) (¬Tropic.Good q15 true true q25) (Tropic.Op.ltNot q15 q17 q25) (@And.left _ _ (@Q_large _)) q635 :)
   have q638 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q637) (Tropic.Step.cmp_z _ _ _ _ q107)
   have q639 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q139 _ _ q140 rfl q638)
   have q640 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q600 _ (@Tropic.Mag.ofInv q15 _ q38 _ q377 q46 _ (@Tropic.spot_intro q15 _ 25 q46 47 rfl rfl) rfl q247)) _ (Tropic.Mag.ofUnit _ _ q600 _ q639)
   have q643 := fun (q641 : Tropic.Good q15 false false q53) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q637) (Tropic.Step.cmp_z _ _ _ _ q107) (@Iff.mp _ _ (Tropic.Step.inv_good q15 q52 q53 rfl false false) q641)
   have q644 := Tropic.Step.prod_nz q15 q34 q53 q54 (Tropic.Op.divRow q15 q34 q52) q194 q643
   have q645 := Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q15 _ 16 q34 47 rfl rfl) _ _ q140 _ _ (@Tropic.spot_intro q15 _ 34 q54 47 rfl rfl) (Tropic.Op.divRow q15 q34 q52) q644
   have q646 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q600 _ q645) _ (@Tropic.Mag.plus q15 _ q600 _ (@Tropic.Mag.marked q15 _ q600 q27 _ q122 (@Tropic.Mag.leftMark q15 q600 q27 q30 (Tropic.Mag.leftMark _ _ _ _ q601))) _
     (@Tropic.Mag.weak q15 _ q600 q64 q27 _ q121 _ _ q122 (Tropic.Step.cost_lb q15 q27) q120 (@Tropic.Mag.twoMark q15 q600)))
   let q657 := q19 - q40
   have q665 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q666 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q667 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) q266
   have q668 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q666 q667
   have q669 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q40 q22) (Tropic.X.NF.atom q15 q40) (Tropic.X.NF.one q15) q668
   have q670 := @Iff.mp (@LE.le (NSA.Obj.El (fixed ℝ)) _ q40 (@Scale.R.val G 1)) (Tropic.Good q15 true true (Tropic.Op.sub q15 q40 q22)) (Tropic.Op.leSub q15 q40 q22) (@Iff.mp _ _ (@RTrop.le G q2 _) (@Cut.unit G κ C _ _))
   have q671 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q666 q309 q208
   have q672 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q40 _ _ _ q669 q670) q671
   have q673 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q265)
   have q674 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q666 q673
   have q679 := Tropic.X.D.good q15 true q657 false q40 q266 (Tropic.X.NF.atom q15 q40) (@Iff.mp _ _ (@RTrop.le G _ q2) (@Cut.dim_nonneg G κ C _ _))
   have q680 := Tropic.X.D.doneNeg _ _ _ _ _ q679 (@Tropic.X.NF.sub q15 q17 q40 q657 _ q266 _ (@Tropic.Op.subRow q15 q17 q40) (@Eq.refl (Hy ℝ) q17) (Tropic.X.NF.atom q15 q40) q269) q309
   let q693 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q34 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q15))))
   have q695 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q34 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q15)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q696 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) q693
   have q697 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q588 q696
   have q698 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q15 q54 q60) q598 (Tropic.X.NF.atom q15 q60) q697
   have q700 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q34 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q15)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q701 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q60 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
   have q702 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q700 q701
   have q704 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q60 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q705 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) q563)
   have q706 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q704 q705
   have q707 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q563 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q714 := Tropic.spot_intro q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h => q27))
                                           (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                           Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                           (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                           (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) 36 q59 47 rfl rfl
   have q723 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q15) q403 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q724 := @Cash.Proof.both _ (Tropic.X.NF.setup q15) _ _ _ _ _ _ _ q409 q405 q208
   have q726 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
   have q727 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q15) _ _ _ _ _ q405 q726
   have q733 := Tropic.Mag.strong _ _ q65 _ _ _ q63 _ _ q121 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q23
   have q737 := fun (q1 : ¬mix z A ≤ q12) => have q278 := (fun (q275 : ¬Tropic.Good q15 true false q276) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q12) (@Iff.mpr _ _ (@Tropic.Op.leSub q15 q39 q264) (@Tropic.Step.sign_cover q15 q276 q275))) :);
     have q279 := (Tropic.X.D.good _ _ q37 _ _ _ q274 (Classical.byContradiction q278) :); have q721 := (fun (q132 : Tropic.Promo q15 true q27 q28) => have q251 := (fun (q249 : Tropic.Good q15 false false q32) =>
     Tropic.Step.cmp_link _ q64 _ _ (Tropic.Step.promo_cmp _ _ _ _ q132) q120 (@Iff.mp _ _ (@Tropic.Step.inv_good q15 q28 q32 rfl _ _) q249) :); have q254 := (fun (q252 : ¬Tropic.Good q15 true false q32) =>
     Tropic.Step.promo_sign _ _ _ _ q132 (@Iff.mp _ _ (@Tropic.Step.inv_good q15 q28 q32 rfl _ _) (@Tropic.Step.sign_cover q15 q32 q252)) :); have q258 := (Tropic.Step.prod_sign q15 q32 q16 q37 rfl false false
     (Classical.byContradiction q254) (Classical.byContradiction q257) :); have q293 := (fun (q248 : ¬Tropic.Cmp q15 q64 q37 q41) => have q283 := (Tropic.X.D.small q15 true q37 true q41 q280 q282 q248 :);
     have q290 := (Tropic.X.D.plus _ _ _ _ _ _ q279 (Tropic.X.D.negate _ _ _ _ _ q283 q285) q289 :); have q291 := (Tropic.Step.sign_zero _ _ q258 (Tropic.X.D.doneNeg _ _ _ _ _ q290 q263 q270) :);
     (Tropic.Step.prod_nz q15 q32 q16 q37 rfl q251 q21 q291 :) :); have q294 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q293) (Tropic.Step.prod_nz q15 q32 q16 q37 rfl q251 q21) :);
     have q295 := (Tropic.Step.prod_nz q15 q38 q41 q42 rfl q247 q294 :); have q315 := (fun (q303 : ¬Tropic.Promo q15 true q276 q41) => have q304 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q282 q303) q285 :);
     have q308 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q276 false _ q259 q263 q258) q304 q307 :); have q314 := (@Iff.mpr (q39 ≤ Scale.R.val q12) (Tropic.Good q15 true true q276) (Tropic.Op.leSub q15 q39 q264)
     (Tropic.X.D.doneNeg _ _ _ _ _ q308 q274 q313) :); (q1 (Iff.mpr (@RTrop.le G (mix z A) q12) q314) :) :); have q317 := (fun (q302 : ¬Tropic.Good q15 true false q41) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q315)
     (Tropic.Step.sign_cover _ _ q302) :); have q318 := (Tropic.Step.prod_sign q15 q38 q41 q42 rfl false false (Classical.byContradiction q301) (Classical.byContradiction q317) :);
     have q319 := (Tropic.Step.prod_sign q15 q43 q42 q45 rfl false false (Classical.byContradiction q298) q318 :); have q370 := (Tropic.Step.prod_nz q15 q43 q42 q45 rfl (Tropic.Step.cmp_link _ q64 _ _ q225 q194) q295 :);
     have q371 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q361 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofOne q15 _ _ q63))) _ (@Tropic.Mag.ofUnit q15 _ q361 _ (@Tropic.Mag.ofInv q15 _ q28 _
     (@Tropic.spot_intro q15 _ 13 q28 47 rfl rfl) q32 _ (@Tropic.spot_intro q15 _ 14 q32 47 rfl rfl) rfl (@Tropic.Step.cmp_link q15 q64 q27 q28 (Tropic.Step.promo_cmp _ _ _ _ q132) q120))) :);
     have q375 := (Tropic.Mag.ofMul _ _ _ _ q372 _ _ q373 _ _ q374 (@Eq.refl (Hy ℝ) q37) (Tropic.Step.prod_nz q15 q32 q16 q37 rfl q251 q21) :); have q376 := (Tropic.Mag.ofUnit _ _ q361 _ (Tropic.Mag.negUnit _ _ _ q375) :);
     have q380 := (Tropic.Mag.ofMul _ _ _ _ q377 _ _ q378 _ _ q379 (@Eq.refl (Hy ℝ) q42) q295 :); have q381 := (Tropic.Mag.ofUnit _ _ q361 _ (Tropic.Mag.negUnit _ _ _ q380) :); have q382 := (Tropic.Mag.plus _ _ _ _ q371 _
     (Tropic.Mag.plus _ _ _ _ q376 _ q381) :); have q383 := (Tropic.Mag.ofUnit _ _ q361 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofMul q15 _ q43 _ (@Tropic.spot_intro q15 _ 23 q43 47 rfl rfl) q42 _ q379 q45 _
     (@Tropic.spot_intro q15 _ 24 q45 47 rfl rfl) rfl q370)) :); have q384 := (Tropic.Mag.plus _ _ _ _ q383 _ (@Tropic.Mag.ofUnit q15 _ q361 _ (@Tropic.Mag.ofInv q15 _ q38 _ q377 q46 _
     (@Tropic.spot_intro q15 _ 25 q46 47 rfl rfl) rfl q247)) :); have q386 := (Tropic.Mag.plus _ _ _ _ q382 _ (Tropic.Mag.plus _ _ _ _ q384 _ q385) :); have q390 := (Tropic.Step.cmp_link _ q64 _ _
     (Tropic.Step.promo_cmp _ _ _ _ q132) q120 :); have q393 := (Tropic.Mag.plus _ _ _ _ q392 _ (@Tropic.Mag.ofUnit q15 _ q65 _ (@Tropic.Mag.ofInv q15 _ q28 _ (@Tropic.spot_intro q15 _ 13 q28 47 rfl rfl) q32 _ q372 rfl q390)) :);
     have q395 := (Tropic.Mag.weak q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000) (Tropic.fork q15 2 (fun h => q29) fun h =>
                                            q27)) (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h => q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h =>
                                            Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h => Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25)
                                            (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27) fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17
                                            (fun h => q36) fun h => q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h => q42))
     (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h => q49)
     fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36 (fun h =>
     q59) fun h => q61))))) }) q65 (Scale.v G) q32 (Tropic.Pack.spot (Nat.pow 47 14)) q372 q22 (Tropic.Pack.spot (Nat.pow 47 0)) q63 q394 q251 q66 :); have q402 := (fun (q389 : Tropic.Promo q15 false q28 q29) =>
     have q391 := (Tropic.Step.cmp_link _ q64 _ _ (Tropic.Step.promo_cmp _ _ _ _ q389) q390 :); have q398 := (Tropic.Mag.weak _ _ _ q64 _ _ q396 _ _ q397 (Tropic.Step.promo_cmp _ _ _ _ q389) q390 q145 :);
     have q399 := (Tropic.Mag.plus _ _ _ _ q393 _ (Tropic.Mag.plus _ _ _ _ q395 _ q398) :); have q400 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 2 q29 47 rfl rfl) _ _ q63 q130 q391 _ q399 (@Tropic.checked q15 _ _ 47 rfl
     (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q400) :) :); have q416 := (fun (q388 : ¬Tropic.Cmp q15 q64 q28 q27) => have q410 := (Tropic.X.D.small q15 true q28 true q27 (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q27 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15)))) (Tropic.X.NF.atom q15 q27) q388 :); have q414 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q410 q409) (Tropic.X.D.lack q15 q28 false q29 q404 q408 q402) q413 :); have q415 := (Tropic.X.D.doneNeg _ _ _ _ _ q414 (Tropic.X.NF.atom q15 q28) q405 :); (Tropic.Step.promo_sign _ _ _ _ q132 q415 :) :);
     have q417 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 13 q28 47 rfl rfl) _ _ q121 (Classical.byContradiction q416) q390 (Tropic.Mag.twoMark q15 q361) :); have q515 := (fun (q360 : Tropic.Cmp q15 q64 q45 q36) =>
     have q428 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q15 _ q361 _ (@Tropic.Mag.weak q15 _ q361 q64 q45 _ (@Tropic.spot_intro q15 _ 24 q45 47 rfl rfl) q36 _ (@Tropic.spot_intro q15 _ 17 q36 47 rfl rfl) q360 q370
     (Tropic.Mag.twoMark q15 q361)) _ (@Tropic.Mag.weak q15 _ q361 q64 q37 _ q374 q41 _ q378 (Classical.byContradiction q293) (Tropic.Step.prod_nz q15 q32 q16 q37 rfl q251 q21) (Tropic.Mag.twoMark q15 q361))) _
     (Tropic.Mag.plus _ _ _ _ q417 _ q427) :); have q429 := (Tropic.Mag.plus _ _ _ _ q386 _ (Tropic.Mag.plus _ _ _ _ q387 _ q428) :); have q430 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 17 q36 47 rfl rfl) _ _ q63 q369
     (Tropic.Step.cmp_link _ _ _ _ q360 q370) _ q429 (@Tropic.checked q15 _ _ 47 rfl (@Eq.refl Bool true)) :); have q514 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q366 q430) q513 :); (Tropic.Mag.finish _ _ q514 :) :);
     have q516 := (Tropic.X.D.small q15 true q45 true q36 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q15))))
     (Tropic.X.NF.atom q15 q36) q515 :); have q533 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.scale _ _ _ _ _ _ _ _ q516 q518) (Tropic.X.D.scale _ _ _ _ _ _ _ _ q525 q529) q532 :); have q544 := (fun
     (q157 : ¬Tropic.Promo q15 true q45 q58) => have q359 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack q15 q45 true q58 q344 q354 q157) q358 :); have q542 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q359 q533 q538) q342 q541 :); (Tropic.Step.prod_nz q15 q43 q42 q45 rfl (Tropic.Step.cmp_link _ q64 _ _ q225 q194) q295 (Tropic.Step.sign_zero _ _ q319 q542) :) :); have q562 := (fun
     (q156 : ¬Tropic.Promo q15 true q58 q59) => have q552 := (Tropic.X.D.lack q15 q58 true q59 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q59 (nat_lit 1) (@Cash.Proof.eps
     (Hy ℝ) (Tropic.X.NF.setup q15)))) (Tropic.X.NF.atom q15 q59) q156 :); have q559 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q552 q553) q551 q558 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q544)
     (Tropic.X.D.doneNeg _ _ _ _ _ q559 q354 q560) :) :); have q586 := (fun (q155 : ¬Tropic.Promo q15 true q59 q51) => have q571 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.lack q15 q59 true q51 q564 q568 q155) q570 :);
     have q584 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q571 q581 q583) (Tropic.X.NF.atom q15 q59) q554 :); (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q562) q584 :) :);
     have q611 := (Tropic.Mag.ofUnit _ _ q600 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofMul q15 _ q43 _ (@Tropic.spot_intro q15 _ 23 q43 47 rfl rfl) q42 _ q379 q45 _ (@Tropic.spot_intro q15 _ 24 q45 47 rfl rfl) rfl q370)) :);
     have q612 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q586) :); have q613 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q562) :); have q614 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q544) :); have q615 := (Tropic.Step.cmp_link _ q64 _ _ q613 (Tropic.Step.cmp_link _ q64 _ _ q614 q370) :); have q619 := (Tropic.Mag.ofMul _ _ _ _ q616 _ _ q617 _ _ q618 (@Eq.refl (Hy ℝ) q51)
     (Tropic.Step.cmp_link _ q64 _ _ q612 q615) :); have q620 := (Tropic.Mag.plus _ _ _ _ q611 _ (Tropic.Mag.ofUnit _ _ q600 _ q619) :); have q621 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q600 _
     (Tropic.Mag.negUnit _ _ _ q380)) _ q620 :); have q622 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q15 _ q600 _ (@Tropic.Mag.ofUnit q15 _ q600 _ (@Tropic.Mag.ofInv q15 _ q28 _ q396 q32 _ q372 rfl q390)) _
     (@Tropic.Mag.ofUnit q15 _ q600 _ (Tropic.Mag.negUnit _ _ _ q375))) _ q621 :); have q647 := (Tropic.Mag.plus _ _ _ _ q622 _ (Tropic.Mag.plus _ _ _ _ q640 _ q646) :); have q650 := (fun (q648 : Tropic.Good q15 false false q50) =>
     Tropic.Step.cmp_link _ q64 _ _ q612 q615 (Tropic.Step.prod_left q15 q50 q40 q51 rfl q648) :); have q660 := (fun (q658 : q19 = q40) => have q659 := (Tropic.Step.prod_right q15 q50 q40 q51 rfl (@Iff.mp _ _
     (@Tropic.Op.eqZero q15 q40) q658) :); (Tropic.Step.cmp_link _ q64 _ _ q612 q615 q659 :) :); have q661 := (Tropic.Op.impApp _ _ (@Scale.R.gap G 0 q2) (Iff.mpr (@Iff.refl _) q660) :); have q663 := (fun (q656 : ¬Tropic.Cmp q15
     (Scale.v G) q22 q657) => @Iff.mp _ (¬¬Grow (Scale.v G) 1 q657) (@Iff.refl _) q661 (@Iff.mpr _ _ (@Iff.refl _) q656) :); have q682 := (fun (q655 : ¬Tropic.Cmp q15 q64 q40 q22) => have q664 := (Tropic.X.D.small _ true _ true q22 _
     (Tropic.X.NF.one q15) q655 :); have q675 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q664 q665) q672 q674 :); have q676 := (Tropic.X.D.doneNeg _ _ _ _ _ q675 (Tropic.X.NF.atom q15 q40) q269 :);
     have q677 := (Tropic.X.D.good q15 true q657 true q40 q266 (Tropic.X.NF.atom q15 q40) q676 :); have q678 := (Tropic.X.D.donePos _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q677 q309) (@Tropic.X.NF.sub q15 q17 q40 q657 _ q266 _
     (@Tropic.Op.subRow q15 q17 q40) (@Eq.refl (Hy ℝ) q17) (Tropic.X.NF.atom q15 q40) q269) :); (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q663) q23 (Tropic.Step.sign_zero _ _ q678 q680) :) :); have q685 := (fun
     (q683 : Tropic.Good q15 false false q40) => Tropic.Step.cmp_link _ q64 _ _ q612 q615 (Tropic.Step.prod_right q15 q50 q40 q51 rfl q683) :); have q686 := (Tropic.Mag.weak _ _ _ _ _ _ q617 _ _ q63 (Classical.byContradiction q682) q685
     (Tropic.Mag.twoMark q15 q600) :); have q687 := (Tropic.Mag.plus _ _ _ _ q686 _ (@Tropic.Mag.plus q15 _ q600 _ (@Tropic.Mag.weak q15 _ q600 q64 q28 _ q396 q27 _ q121 (Classical.byContradiction q416) q390 (Tropic.Mag.twoMark q15 q600)) _
     (@Tropic.Mag.weak q15 _ q600 q64 q46 _ (@Tropic.spot_intro q15 _ 25 q46 47 rfl rfl) q16 _ q373 (Classical.byContradiction q426) (Tropic.Step.cmp_link _ q64 _ _ q245 q21) (Tropic.Mag.twoMark q15 q600))) :);
     have q688 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q15 _ q600 _ (@Tropic.Mag.weak q15 _ q600 q64 q25 _ q108 q52 _ q139 (Classical.byContradiction q637) (Tropic.Step.cmp_z _ _ _ _ q107) (Tropic.Mag.twoMark q15 q600)) _
     (@Tropic.Mag.weak q15 _ q600 q64 q37 _ q374 q41 _ q378 (Classical.byContradiction q293) (Tropic.Step.prod_nz q15 q32 q16 q37 rfl q251 q21) (Tropic.Mag.twoMark q15 q600))) _ q687 :); have q692 := (fun
     (q599 : Tropic.Cmp q15 q64 q50 q54) => have q651 := (Tropic.Mag.weak _ _ _ _ _ _ q616 _ _ (@Tropic.spot_intro q15 _ 34 q54 47 rfl rfl) q599 q650 (Tropic.Mag.twoMark q15 q600) :); have q652 := (Tropic.Mag.plus _ _ _ _ q651 _
     (@Tropic.Mag.weak q15 _ q600 q64 q58 _ (@Tropic.spot_intro q15 _ 35 q58 47 rfl rfl) q59 _ (@Tropic.spot_intro q15 _ 36 q59 47 rfl rfl) q613 (Tropic.Step.cmp_link _ q64 _ _ q614 q370) (Tropic.Mag.twoMark q15 q600)) :);
     have q653 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q15 _ q600 q64 q59 _ (@Tropic.spot_intro q15 _ 36 q59 47 rfl rfl) q51 _ q618 q612 q615 (@Tropic.Mag.twoMark q15 q600)) _ q652 :); have q654 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q15 _ q600 _ (@Tropic.Mag.weak q15 _ q600 q64 q34 _ (@Tropic.spot_intro q15 _ 16 q34 47 rfl rfl) q43 _ (@Tropic.spot_intro q15 _ 23 q43 47 rfl rfl) q225 q194 (@Tropic.Mag.twoMark q15 q600)) _
     (@Tropic.Mag.weak q15 _ q600 q64 q45 _ (@Tropic.spot_intro q15 _ 24 q45 47 rfl rfl) q58 _ (@Tropic.spot_intro q15 _ 35 q58 47 rfl rfl) q614 q370 (@Tropic.Mag.twoMark q15 q600))) _ q653 :); have q689 := (Tropic.Mag.plus _ _ _ _ q647 _
     (Tropic.Mag.plus _ _ _ _ q654 _ q688) :); have q690 := (Tropic.Mag.forceOut _ _ _ _ _ _ q63 _ _ q108 q107 q23 _ q689 (@Tropic.checked q15 _ _ 47 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _
     (Tropic.Mag.joinOut _ _ _ _ q610 q690) :) :); have q694 := (Tropic.X.D.small q15 true q50 true q54 q693 q598 q692 :); have q711 := (fun (q154 : ¬Tropic.Promo q15 false q50 q61) => have q699 := (Tropic.X.D.lack q15 q50 false q61
     (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q15) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q15) q60 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q15)))) q693) q698 q154 :); have q703 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q694 q695) q699 q702 :); have q708 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q594 q703 q706)
     (Tropic.X.NF.atom q15 q50) q707 :); have q709 := (Tropic.Step.prod_sign q15 q50 q40 q51 rfl true false q708 (@Iff.mp _ _ (@RTrop.le G _ q2) (@Cut.dim_nonneg G κ C _ _)) :); (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q586) q709 :) :); have q712 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q711) :); have q713 := (Tropic.X.G.lower q15 (XRTrop.residue G) q59 (XRTrop.val G (|q55 - q57|))
     (@Eq.refl Bool true) q615 :); have q715 := (Tropic.Mag.weak q15 ({ base := 47, env := Tropic.fork q15 18 (Tropic.fork q15 8 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q22) fun h => Q 510000000)
                                                                          (Tropic.fork q15 2 (fun h => q29) fun h => q27)) (Tropic.fork q15 5 (Tropic.fork q15 4 (fun h => q30) fun h => Tropic.Step.cost q15 q30) (Tropic.fork q15 6 (fun h =>
                                                                          q31) (Tropic.fork q15 7 (fun h => Tropic.Step.cost q15 q31) fun h => Q 509400000)))) (Tropic.fork q15 13 (Tropic.fork q15 10 (Tropic.fork q15 9 (fun h =>
                                                                          Tropic.Step.cost q15 (Q 509400000)) fun h => q25) (Tropic.fork q15 11 (fun h => Tropic.Step.cost q15 q25) (Tropic.fork q15 12 (fun h => Tropic.Step.cost q15 q27)
                                                                          fun h => q28))) (Tropic.fork q15 15 (Tropic.fork q15 14 (fun h => q32) fun h => q33) (Tropic.fork q15 16 (fun h => q34) (Tropic.fork q15 17 (fun h => q36) fun h =>
                                                                          q16))))) (Tropic.fork q15 27 (Tropic.fork q15 22 (Tropic.fork q15 20 (Tropic.fork q15 19 (fun h => q37) fun h => q38) (Tropic.fork q15 21 (fun h => q41) fun h =>
     q42)) (Tropic.fork q15 24 (Tropic.fork q15 23 (fun h => q43) fun h => q45) (Tropic.fork q15 25 (fun h => q46) (Tropic.fork q15 26 (fun h => q48) fun h => q47)))) (Tropic.fork q15 32 (Tropic.fork q15 29 (Tropic.fork q15 28 (fun h =>
     q49) fun h => q50) (Tropic.fork q15 30 (fun h => q40) (Tropic.fork q15 31 (fun h => q51) fun h => q52))) (Tropic.fork q15 34 (Tropic.fork q15 33 (fun h => q53) fun h => q54) (Tropic.fork q15 35 (fun h => q58) (Tropic.fork q15 36
     (fun h => q59) fun h => q61))))) }) q65 (Scale.v G) q22 (Tropic.Pack.spot (Nat.pow 47 0)) q63 q59 (Tropic.Pack.spot (Nat.pow 47 36)) q714 q713 q23 q66 :); have q716 := (Tropic.Mag.plus _ _ _ _
     (Tropic.Mag.ofUnit _ _ q65 _ q619) _ q715 :); have q717 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 _ q65 _ (@Tropic.Mag.negUnit q15 _ _ (@Tropic.Mag.ofOne q15 _ _ q63))) _ q716 :); have q718 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q15 _ q65 q64 q59 _ q714 q51 _ q618 q612 q615 q145) _ (@Tropic.Mag.plus q15 _ q65 _ (@Tropic.Mag.weak q15 _ q65 q64 q50 _ q616 q61 _ (@Tropic.spot_intro q15 _ 37 q61 47 rfl rfl) q712 q650 q145) _
     (@Tropic.Mag.weak q15 _ q65 q64 q40 _ q617 q22 _ q63 (Classical.byContradiction q682) q685 q145)) :); have q719 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q15 _ 37 q61 47 rfl rfl) _ _ q63 q153
     (Tropic.Step.cmp_link _ q64 _ _ q712 q650) _ (Tropic.Mag.plus _ _ _ _ q717 _ q718) (@Tropic.checked q15 _ _ 47 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q719) :) :);
     have q722 := (Tropic.X.D.lack q15 q27 true q28 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q15) (⟨1, 0, 0⟩) q403) (Tropic.X.NF.atom q15 q28) q721 :); have q731 := (fun (q131 : ¬Tropic.Promo q15 true q27 q29) =>
     have q725 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q408 q131) q724 :); have q728 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q722 q723) q725 q727 :); have q729 := (Tropic.X.D.doneNeg _ _ _ _ _ q728
     (Tropic.X.NF.atom q15 q27) q411 :); (@Iff.mp (0 < q27) (¬Tropic.Good q15 true true q27) (Tropic.Op.ltNot q15 q17 q27) (@And.left _ _ (@Q_large _)) q729 :) :); have q732 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q731) :); have q734 := (Tropic.Mag.plus _ _ _ _ q733 _ (@Tropic.Mag.weak q15 _ q65 q64 q27 _ q121 q29 _ q397 q732 q120 q145) :); have q735 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q15 _ 2 q29 47 rfl rfl) _ _ q63 q130 (Tropic.Step.cmp_link _ q64 _ _ q732 q120) _ q734 (@Tropic.checked q15 _ _ 47 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q735) :)
   exact Classical.byContradiction q737)

set_option maxHeartbeats 4000000 in
theorem low_mix :
    1 - (pearl G)⁻¹ * z.tray.share ≤ z.tray.lo.dim + z.tray.hi.dim := by
  have e : z.mix ⊤ = z.tray.lo.dim + z.tray.hi.dim := by
    unfold mix; (suffices q0 : ∀ (w : NSA.Obj.El (Samples T)), Sub.dim ((piece z w).lo ⊓ ⊤) + Sub.dim ((piece z w).hi ⊓ ⊤) = Sub.dim (piece z w).lo + Sub.dim (piece z w).hi from (by
                    set_option backward.isDefEq.respectTransparency false in
                    rename_i qi1 qi2 qi3 qi4
                    have q1 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
                    have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q1
                    have q3 := @instHFiniteProdObj _ _ qi2 q2
                    have q4 := @testable_prod _ _ instTestableLevel instTestableJog
                    have q5 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q4)
                    have q6 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
                    have q7 := @instNonemptyElProdObj _ _ instNonemptyElThrow q6
                    have q8 := @instNonemptyElProdObj _ _ qi4 q7
                    have q9 := @Cut.stat_dim G κ C (room (Samples T) pos) (Tray.lo (tray z))
                    have q10 := @Cut.stat_dim G κ C (room (Samples T) pos) (Tray.hi (tray z))
                    have q11 := @id (∀ (w : NSA.Obj.El (room (Samples T) pos).Ω), Sub.dim ((Tray.lo (tray z) ⊓ fixedCut pos ⊤).val w) + Sub.dim ((Tray.hi (tray z) ⊓ fixedCut pos ⊤).val w) = Sub.dim ((Tray.lo (tray z)).val w) + Sub.dim
                      ((Tray.hi (tray z)).val w)) q0
                    exact Stat.same (@Stat.add G κ C _ _ _ _ _ (@Cut.stat_dim G κ C _ _) (@Cut.stat_dim G κ C _ _)) (Stat.add q9 q10) q11)); intro; rw [inf_top_eq,inf_top_eq]
  have d : (fixedCut (Ω:=T) pos ⊤).dim = 1 := by
    (suffices q0 : ∀ (w : NSA.Obj.El T), Sub.dim (kx := κ) (C := C) (X := V) ⊤ = dim V from (by
        set_option backward.isDefEq.respectTransparency false in
        rename_i qi1 qi2 qi3
        have q1 := @Cut.stat_dim G κ C (room T pos) (fixedCut pos ⊤)
        have q2 := @id (∀ (w : NSA.Obj.El (room T pos).Ω), Sub.dim ((fixedCut pos ⊤).val w) = dim ((room T pos).V w)) q0
        exact Stat.same q1 (@stat_one G κ C (room T pos)) q2)); intro; exact Sub.dim_top
  have h := z.mix_error ⊤
  rw [←mul_sub,d,e] at h
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3 qi4
   have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
   have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
   have q4 := @instHFiniteProdObj _ _ qi2 q3
   have q5 := @testable_prod _ _ instTestableLevel instTestableJog
   have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
   have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
   have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
   have q9 := @instNonemptyElProdObj _ _ qi4 q8
   let q10 := Tray.share (tray z)
   let q11 := Cut.dim (Tray.lo (tray z)) + Cut.dim (Tray.hi (tray z))
   have q13 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
   let q14 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q13 }
   let q15 := Scale.R.val q10
   let q16 := Tropic.Step.zero q14
   have q17 := @Tray.share_pos G κ C (room (Samples T) pos) (tray z)
   have q19 := fun (q12 : Tropic.Good q14 false false q15) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q15) (¬Tropic.Good q14 true true q15) (Tropic.Op.ltNot q14 q16 q15) (Iff.mp (@RTrop.lt G 0 q10) q17)
     (Tropic.Step.of_zero q14 q15 true q12)
   let q20 := Tropic.Step.one q14
   have q21 := Tropic.Step.cmp_link q14 (Scale.v G) q15 q20 (Tropic.X.G.upper _ _ _ (XRTrop.val G q10) rfl) q19
   have q22 := @Nat.le_of_ble_eq_true (Nat.succ 509600000) 510000000 rfl
   let q23 := Q 509600000
   have q24 := @Iff.mp _ (¬Tropic.Cmp q14 q23 (Q 510000000) q20) (@Iff.refl _) (Q_gap q22)
   let q25 := Q 509100000
   let q26 := Scale.R.val (Scale.res G q25)
   let q27 := q25 - q26
   let q28 := Q 509200000
   let q29 := Q 509300000
   let q30 := (Scale.R.val (pearl G))⁻¹
   let q31 := Scale.R.val (pearl G)⁻¹ * q15
   let q32 := Scale.R.val (Scale.res G (hnatCast height))
   let q33 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val q11) (@Scale.R.val G 1)
   let q34 := q11 - 1
   let q35 := Scale.R.val (countR G) * Scale.R.val q34
   let q36 := Scale.R.val (Bins.ht (bins G))
   let q37 := countR G * q34
   let q38 := q36 * Scale.R.val q37
   let q39 := (Scale.R.val (countR G))⁻¹
   let q40 : (Hy ℝ) := hnatCast breadth
   let q41 := Tropic.Op.inv q14 q40
   let q42 := q28⁻¹
   let q43 := tread / q40
   let q44 := Bins.ht (bins G) * q37
   have q45 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q46 := Ray.pair (Cut.bit (fixedCut pos ⊤)) (trim z)
   let q47 := 2 * q46
   let q48 := Scale.R.val q44 - Scale.R.val q47
   let q49 := |Scale.R.val (q44 - q47)|
   let q50 := Scale.R.val (Bins.err (bins G))
   let q51 := Scale.R.val (Scale.res G q43)
   let q52 := q43 - q51
   let q53 := @max (NSA.Obj.El (fixed ℝ)) _ (Scale.R.val (0 - q46)) (@Scale.R.val G 0)
   let q54 := Scale.R.val q46
   let q55 := Scale.R.val (Scale.res G q29)
   let q56 := Tropic.Step.cost q14 q55
   let q57 := q29 - q55
   let q58 := tread - Scale.R.val (Scale.res G tread)
   have q59 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                          (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                          Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                          fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                          (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23 (Tropic.fork q14 22
     (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49) (Tropic.fork q14 29 (fun h =>
     q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h => q58))))) }) 1
     (Q 510000000) 43 rfl rfl
   have q60 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                          (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                          Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                          fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                          (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23 (Tropic.fork q14 22
     (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49) (Tropic.fork q14 29 (fun h =>
     q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h => q58))))) }) 0 q20 43 rfl rfl
   let q61 := Tropic.Step.two q14
   let q62 := Tropic.Mag.join q14 q61 (Scale.v G)
   have q63 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q14 q62)
   have q64 := Tropic.Mag.weak _ _ _ _ _ _ q59 _ _ q60 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q24) q63
   have q65 := @Iff.mp _ (¬Tropic.Cmp q14 q61 (Q 510000000) q20) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q66 := Tropic.checked q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                       (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h => Q 509400000))))
                                       (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23) fun h =>
                                       Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                       (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23 (Tropic.fork q14 22
     (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49) (Tropic.fork q14 29 (fun h =>
     q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h => q58))))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))))) 43 rfl rfl
   have q67 := Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q59 q65 q21 _ q64 q66
   have q69 := Tropic.Mag.rootMark q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 q61 q25) q28) q29) (Q 509400000)) q23) (Scale.v G))
   have q70 := Tropic.Mag.weak _ _ _ _ _ _ q59 _ _ q60 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rightMark _ _ _ _ q69)
   have q71 := Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q59 q65 q21 _ q70 q66
   have q72 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q14 _ _ _ (@Tropic.Mag.leftMark q14 _ _ q23 (@Tropic.Mag.leftMark q14 _ _ _ q69)))
   have q73 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                          (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                          Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                          fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                          (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23 (Tropic.fork q14 22
     (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49) (Tropic.fork q14 29 (fun h =>
     q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h => q58))))) }) 5
     (Tropic.Step.cost q14 q28) 43 rfl rfl
   have q74 := Tropic.Mag.marked _ _ _ _ _ q73 (Tropic.Mag.rightMark _ _ _ _ q72)
   have q75 := @Nat.le_of_ble_eq_true (Nat.succ 509100000) 509200000 rfl
   have q76 := @Iff.mp _ (¬Tropic.Cmp q14 q25 q28 q20) (@Iff.refl _) (Q_gap q75)
   have q77 := Tropic.Mag.weak _ _ _ q61 _ _ (@Tropic.spot_intro q14 _ 4 q28 43 rfl rfl) _ _ q73 (Tropic.Step.cost_lb q14 q28) (Tropic.Step.cmp_z _ _ _ _ q76) (@Tropic.Mag.leftMark q14 _ q61 q25 (@Tropic.Mag.leftMark q14 _ _ q28 q72))
   have q78 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ _ _ (@Tropic.Mag.ofOne q14 _ _ q60)) _ (Tropic.Mag.plus _ _ _ _ q74 _ q77)
   have q79 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                          (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                          Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                          fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                          (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23 (Tropic.fork q14 22
     (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49) (Tropic.fork q14 29 (fun h =>
     q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h => q58))))) }) 4 q28 43 rfl rfl
   have q80 := Tropic.checked q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                       (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h => Q 509400000))))
                                       (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23) fun h =>
                                       Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                       (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23 (Tropic.fork q14 22
     (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49) (Tropic.fork q14 29 (fun h =>
     q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h => q58))))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 5)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))))))) 43 rfl rfl
   have q81 := Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q79 q76 q21 _ q78 q80
   have q82 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q14 _ _ _ (@Tropic.Mag.leftMark q14 _ _ q23 (@Tropic.Mag.leftMark q14 _ _ _ q69)))
   have q83 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                          (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                          Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                          fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                          (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23 (Tropic.fork q14 22
     (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49) (Tropic.fork q14 29 (fun h =>
     q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h => q58))))) }) 7
     (Tropic.Step.cost q14 q29) 43 rfl rfl
   have q84 := @Nat.le_of_ble_eq_true (Nat.succ 509200000) 509300000 rfl
   have q85 := @Iff.mp _ (¬Tropic.Cmp q14 q28 q29 q20) (@Iff.refl _) (Q_gap q84)
   have q86 := Tropic.Mag.weak _ _ _ q61 _ _ (@Tropic.spot_intro q14 _ 6 q29 43 rfl rfl) _ _ q83 (Tropic.Step.cost_lb q14 q29) (Tropic.Step.cmp_z _ _ _ _ q85) (@Tropic.Mag.leftMark q14 _ q61 q25 (@Tropic.Mag.leftMark q14 _ _ q28 q72))
   have q87 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q83 q82) _ q86
   have q88 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ _ _ (@Tropic.Mag.ofOne q14 _ _ q60)) _ q87
   have q89 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                          (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                          Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                          fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                          (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23 (Tropic.fork q14 22
     (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49) (Tropic.fork q14 29 (fun h =>
     q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h => q58))))) }) 6 q29 43 rfl rfl
   have q90 := Tropic.checked q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                       (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h => Q 509400000))))
                                       (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23) fun h =>
                                       Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                       (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23 (Tropic.fork q14 22
     (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49) (Tropic.fork q14 29 (fun h =>
     q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h => q58))))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6))))))) 43 rfl rfl
   have q91 := Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q89 q85 q21 _ q88 q90
   have q92 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q71 q81) q91
   have q93 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                          (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                          Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                          fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                          (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23 (Tropic.fork q14 22
     (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49) (Tropic.fork q14 29 (fun h =>
     q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h => q58))))) }) 9
     (Tropic.Step.cost q14 (Q 509400000)) 43 rfl rfl
   have q94 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q14 _ _ q23 (@Tropic.Mag.leftMark q14 _ _ _ q69))
   have q95 := @Nat.le_of_ble_eq_true (Nat.succ 509300000) 509400000 rfl
   have q96 := @Iff.mp _ (¬Tropic.Cmp q14 q29 (Q 509400000) q20) (@Iff.refl _) (Q_gap q95)
   have q97 := Tropic.Mag.weak _ _ _ q61 _ _ (@Tropic.spot_intro q14 _ 8 _ 43 rfl rfl) _ _ q93 (Tropic.Step.cost_lb q14 (Q 509400000)) (Tropic.Step.cmp_z _ _ _ _ q96) (@Tropic.Mag.leftMark q14 _ q61 q25
     (@Tropic.Mag.leftMark q14 _ _ q28 q72))
   have q98 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q93 q94) _ q97
   have q99 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ _ _ (@Tropic.Mag.ofOne q14 _ _ q60)) _ q98
   have q100 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 8 (Q 509400000) 43 rfl rfl
   have q101 := Tropic.checked q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                        (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                        Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23) fun h =>
                                        Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                        (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23 (Tropic.fork q14 22
     (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49) (Tropic.fork q14 29 (fun h =>
     q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h => q58))))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 9)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 8))))))) 43 rfl rfl
   have q102 := Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q100 q96 q21 _ q99 q101
   have q103 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 509600000 rfl
   have q104 := @Iff.mp _ (¬Tropic.Cmp q14 (Q 509400000) q23 q20) (@Iff.refl _) (Q_gap q103)
   have q105 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 10 q23 43 rfl rfl
   have q106 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 11 (Tropic.Step.cost q14 q23) 43 rfl rfl
   have q107 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q14 _ _ q28 q72)
   have q108 := Tropic.Mag.weak _ _ _ q61 _ _ q105 _ _ q106 (Tropic.Step.cost_lb q14 q23) (Tropic.Step.cmp_z _ _ _ _ q104) q107
   have q109 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q14 _ _ q23 _ (@Tropic.spot_intro q14 _ 11 _ 43 rfl rfl) (@Tropic.Mag.rightMark q14 _ _ q23 (@Tropic.Mag.leftMark q14 _ _ _ q69))) _ q108
   have q110 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ _ _ (@Tropic.Mag.ofOne q14 _ _ q60)) _ q109
   have q111 := Tropic.checked q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                        (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                        Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23) fun h =>
                                        Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                        (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23 (Tropic.fork q14 22
     (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49) (Tropic.fork q14 29 (fun h =>
     q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h => q58))))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11)))
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))))) 43 rfl rfl
   have q112 := Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q105 q104 q21 _ q110 q111
   have q113 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q92 q102) q112
   have q114 := Tropic.Mag.joinOut _ _ _ _ q113 (@Tropic.Mag.forceOut q14 _ _ q23 q20 _ q60 _ _ q59 q24 q21 _ q70 q66)
   have q117 := fun (q115 : Tropic.Good q14 false false q25) => @Iff.mp (0 < q25) (¬Tropic.Good q14 true true q25) (Tropic.Op.ltNot q14 q16 q25) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q14 q25 true q115)
   have q118 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 3 q25 43 rfl rfl
   have q119 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 12 (Tropic.Step.cost q14 q25) 43 rfl rfl
   have q120 := Tropic.Mag.weak _ _ _ q61 _ _ q118 _ _ q119 (Tropic.Step.cost_lb q14 q25) q117 q107
   have q121 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q14 _ _ q25 _ (@Tropic.spot_intro q14 _ 12 _ 43 rfl rfl) (@Tropic.Mag.rightMark q14 _ q61 q25 (@Tropic.Mag.leftMark q14 _ _ q28 q72))) _ q120
   have q122 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ _ _ (@Tropic.Mag.ofOne q14 _ _ q60)) _ q121
   have q125 := fun (q68 : ¬Tropic.Cmp q14 (Scale.v G) q25 q20) => have q123 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ (@Tropic.spot_intro q14 _ 3 q25 43 rfl rfl) q68 q21 _ q122 (@Tropic.checked q14 _ _ 43 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q114 q123) :)
   have q126 := Tropic.Op.impApp _ _ (@Scale.res_approx G q25) (Classical.byContradiction q125)
   have q127 := @Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q20 q27) (@Iff.refl _) q126
   have q133 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q14 q36 _) (@Iff.mp _ _ (@RTrop.eq G _ _) (@ht G qi1)))
   have q134 := Tropic.Op.subRow q14 q36 (Scale.R.val (Scale.res G tread))
   have q135 := Tropic.X.NF.atom q14 (Scale.R.val (Scale.res G tread))
   have q136 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) (Scale.R.val (Scale.res G tread)) (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q137 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q138 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q136 q137
   have q139 := Tropic.X.NF.sub _ _ _ _ _ _ _ q134 (Tropic.X.NF.atom q14 q36) q135 q138
   let q141 := Tropic.Mag.join q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 q61 q28) q29) (Q 509400000)) q23) (Scale.v G)
   have q142 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q14 q141)
   have q143 := Tropic.Mag.weak _ _ _ _ _ _ q59 _ _ q60 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q24) q142
   have q144 := Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q59 q65 q21 _ q143 q66
   have q145 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q14 q141 _ _ (@Tropic.Mag.leftMark q14 q141 _ q23 (@Tropic.Mag.leftMark q14 q141 _ _ (Tropic.Mag.rootMark q14 q141))))
   have q146 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q14 q141 _ _ (@Tropic.Mag.leftMark q14 q141 _ q23 (@Tropic.Mag.leftMark q14 q141 _ _ (Tropic.Mag.rootMark q14 q141))))
   have q147 := Tropic.Mag.weak _ _ _ q61 _ _ q89 _ _ q83 (Tropic.Step.cost_lb q14 q29) (Tropic.Step.cmp_z _ _ _ _ q85) (Tropic.Mag.leftMark _ _ _ _ q146)
   have q148 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q83 q145) _ q147
   have q149 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q141 _ (@Tropic.Mag.ofOne q14 _ _ q60)) _ q148
   have q150 := Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q89 q85 q21 _ q149 q90
   have q151 := Tropic.Mag.marked _ _ _ _ _ q93 (@Tropic.Mag.rightMark q14 q141 _ _ (@Tropic.Mag.leftMark q14 q141 _ q23 (@Tropic.Mag.leftMark q14 q141 _ _ (Tropic.Mag.rootMark q14 q141))))
   have q152 := Tropic.Mag.plus _ _ _ _ q151 _ (@Tropic.Mag.weak q14 _ q141 q61 _ _ q100 _ _ q93 (Tropic.Step.cost_lb q14 (Q 509400000)) (Tropic.Step.cmp_z _ _ _ _ q96) (Tropic.Mag.leftMark _ _ _ _ q146))
   have q153 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q141 _ (@Tropic.Mag.ofOne q14 _ _ q60)) _ q152
   have q154 := Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q100 q96 q21 _ q153 q101
   have q155 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q144 q150) q154
   have q156 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q14 _ q141 q23 _ q106 (@Tropic.Mag.rightMark q14 q141 _ q23 (@Tropic.Mag.leftMark q14 q141 _ _ (Tropic.Mag.rootMark q14 q141)))) _
     (@Tropic.Mag.weak q14 _ q141 q61 q23 _ q105 _ _ q106 (Tropic.Step.cost_lb q14 q23) (Tropic.Step.cmp_z _ _ _ _ q104) (Tropic.Mag.leftMark _ _ _ _ q146))
   have q157 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q141 _ (@Tropic.Mag.ofOne q14 _ _ q60)) _ q156
   have q158 := Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q105 q104 q21 _ q157 q111
   have q159 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q155 q158) (@Tropic.Mag.forceOut q14 _ q141 q23 q20 _ q60 _ _ q59 q24 q21 _ q143 q66)
   have q161 := Tropic.Mag.ofUnit _ _ q62 _ (@Tropic.Mag.negUnit q14 _ _ (@Tropic.Mag.ofInv q14 _ q28 _ q79 q42 _ (@Tropic.spot_intro q14 _ 25 q42 43 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q76)))
   have q162 := Tropic.Mag.plus _ _ _ _ q161 _ (@Tropic.Mag.strong q14 _ q62 q25 q20 _ q60 q28 _ q79 q76 q21)
   have q163 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 _ q62 _ (@Tropic.Mag.ofUnit q14 _ q62 _ (@Tropic.Mag.ofOne q14 _ _ q60)) 2) _ q162
   have q166 := fun (q160 : ¬Tropic.Cmp q14 (Scale.v G) q42 q20) => have q164 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ (@Tropic.spot_intro q14 _ 25 q42 43 rfl rfl) q160 q21 _ q163 (@Tropic.checked q14 _ _ 43 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q164) :)
   have q167 := Tropic.Op.impApp _ _ (@Scale.res_approx G tread) (Classical.byContradiction q166)
   have q168 := @Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q20 q58) (@Iff.refl _) q167
   have q171 := fun (q169 : Tropic.Good q14 false false q42) => Tropic.Step.cmp_z _ _ _ _ q76 (@Iff.mp _ _ (@Tropic.Step.inv_good q14 q28 q42 rfl _ _) q169)
   have q173 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q141 _ (@Tropic.Mag.negUnit q14 _ _ (@Tropic.Mag.ofOne q14 _ _ q60))) _ (@Tropic.Mag.ofUnit q14 _ q141 _ (@Tropic.Mag.ofInv q14 _ q28 _ q79 q42 _
     (@Tropic.spot_intro q14 _ 25 q42 43 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q76)))
   have q177 := fun (q140 : Tropic.Promo q14 true q42 q58) => have q172 := (Tropic.Step.cmp_link _ q61 _ _ (Tropic.Step.promo_cmp _ _ _ _ q140) q171 :); have q174 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q14 _ q141 q28 _ q73
     (@Tropic.Mag.rightMark q14 q141 q61 q28 q146)) _ (@Tropic.Mag.plus q14 _ q141 _ (@Tropic.Mag.weak q14 _ q141 q61 q28 _ q79 _ _ q73 (Tropic.Step.cost_lb q14 q28) (Tropic.Step.cmp_z _ _ _ _ q76) (Tropic.Mag.leftMark _ _ _ _ q146)) _
     (@Tropic.Mag.weak q14 _ q141 q61 q42 _ (@Tropic.spot_intro q14 _ 25 q42 43 rfl rfl) q58 _ (@Tropic.spot_intro q14 _ 36 q58 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q140) q171 (Tropic.Mag.leftMark _ _ _ _ q146))) :);
     have q175 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 36 q58 43 rfl rfl) _ _ q60 q168 q172 _ (Tropic.Mag.plus _ _ _ _ q173 _ q174) (@Tropic.checked q14 _ _ 43 rfl rfl) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q159 q175) :)
   have q178 := Tropic.Op.subRow q14 q42 (Scale.R.val (Scale.res G tread))
   have q179 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q42 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q180 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q136 q179
   have q181 := Tropic.X.NF.sub _ _ _ _ _ _ _ q178 (Tropic.X.NF.atom q14 q42) q135 q180
   have q182 := Tropic.X.D.lack q14 q42 true q58 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) (Scale.R.val (Scale.res G tread))
     (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q42 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q14))))) q181 q177
   have q183 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14))
   have q184 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q42 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q185 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q136 q184 q183
   have q186 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q42 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q187 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q42 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))))
   have q188 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q136 q186 q187
   have q189 := Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.good _ _ q42 _ _ _ q139 q133) (Tropic.X.D.negate _ _ _ _ _ q182 q185) q188
   have q190 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q192 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q193 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q42 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q194 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q192 q193
   have q195 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q42 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q199 := fun (q132 : ¬Tropic.Promo q14 true q42 q36) => have q191 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q14 q42 _ q36 _ (Tropic.X.NF.atom q14 q36) q132) q190 :); have q196 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q191 q189 q194) (Tropic.X.NF.atom q14 q42) q195 :); have q197 := (Iff.mp (Tropic.Step.inv_good q14 q28 q42 rfl true true) q196 :);
     (@Iff.mp (0 < q28) (¬Tropic.Good q14 true true q28) (Tropic.Op.ltNot q14 q16 q28) (@And.left _ _ (@Q_large _)) q197 :)
   have q200 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q199)
   have q203 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q14 q15 q39) (@Iff.mp _ _ (@RTrop.eq G q10 _) (@share G qi1 T qi2 qi3 qi4 κ C V pos z)))
   have q204 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q39 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   let q205 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q15 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   have q206 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q205)
   have q207 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q204 q206
   have q208 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q15 q39) (Tropic.X.NF.atom q14 q15) (Tropic.X.NF.atom q14 q39) q207
   have q209 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q205 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q210 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q204 q209 q183
   have q211 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q15 _ _ _ q208 q203) q210
   have q212 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q39 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q214 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q205)
   have q215 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q204 q214
   have q216 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q205 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q219 := fun (q202 : ¬Tropic.Promo q14 true q15 q39) => have q213 := (Tropic.X.D.negate _ _ _ _ _ (@Tropic.X.D.lack q14 q15 _ q39 _ (Tropic.X.NF.atom q14 q39) q202) q212 :); have q217 := (Tropic.X.D.doneNeg _ _ _ _ _
     (Tropic.X.D.plus _ _ _ _ _ _ q213 q211 q215) (Tropic.X.NF.atom q14 q15) q216 :); (@Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q15) (¬Tropic.Good q14 true true q15) (Tropic.Op.ltNot q14 q16 q15) (Iff.mp
                                                                                         (@RTrop.lt G 0 q10) q17) q217 :)
   have q220 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q219)
   have q222 := fun (q201 : Tropic.Good q14 false false q32) => have q221 := (Iff.mpr (Tropic.Step.inv_good q14 q32 q39 rfl false false) q201 :); (Tropic.Step.cmp_link _ q61 _ _ q220 q19 q221 :)
   have q232 := fun (q230 : ¬Tropic.Good q14 true false q15) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q15) (¬Tropic.Good q14 true true q15) (Tropic.Op.ltNot q14 q16 q15) (Iff.mp (@RTrop.lt G 0 q10) q17)
     (Tropic.Step.sign_cover _ _ q230)
   have q234 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) q205
   have q235 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q30 _ _ _ 1 q234
   have q236 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q235 rfl
   have q237 := Tropic.X.NF.mul q14 q30 q15 q31 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q30 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q205) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q30 (nat_lit 1) q205)) (@Eq.refl (Hy ℝ) q31)
     (Tropic.X.NF.atom q14 q30) (Tropic.X.NF.atom q14 q15) q236
   let q238 := @HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 1) (Scale.R.val ((pearl G)⁻¹ * q10))
   have q239 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))
   have q240 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q30 (nat_lit 1) q205) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q241 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q240 q239
   have q242 := Tropic.X.NF.sub _ q20 _ q238 _ _ _ (Tropic.Op.subRow q14 q20 q31) (Tropic.X.NF.one q14) q237 q241
   let q243 := Scale.R.val (Cut.dim (Tray.lo (tray z)))
   let q244 := Scale.R.val (Cut.dim (Tray.hi (tray z)))
   have q245 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q243 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q244 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q246 := Tropic.X.NF.add q14 q243 q244 (q243 + q244) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q243 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q244 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14)
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q244 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14)
     (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q243 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))) (@Eq.refl (Hy ℝ) (q243 + q244)) (Tropic.X.NF.atom q14 q243) (Tropic.X.NF.atom q14 q244) q245
   have q247 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q244 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q248 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q247 q239
   have q249 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q243 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q250 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q30 (nat_lit 1) q205))
   have q251 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q249 q250
   have q252 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q30 (nat_lit 1) q205))
   have q253 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q248 q251 q252
   have q254 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q238 (q243 + q244)) q242 q246 q253
   have q259 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q260 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q244 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q261 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q259 q260
   have q262 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q244 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q243 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q263 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q261 q262
   have q264 := Tropic.X.NF.sub _ _ _ q33 _ _ _ (Tropic.Op.subRow q14 (q243 + q244) q20) q246 (Tropic.X.NF.one q14) q263
   let q265 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (@Cash.Proof.leaf
     (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q244 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q243 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q266 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q267 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q266 q247 q183
   have q268 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q30 (nat_lit 1) q205))
   have q269 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q267 q251 q268
   let q277 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q32 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   have q278 := @Cash.Proof.epsR (Hy ℝ) (Tropic.X.NF.setup q14) q277
   have q279 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q278 (@Eq.refl Bool true)
   have q280 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) q244 _ _ _ 1 q278
   have q281 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q280 rfl
   have q282 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q277) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q14) q244 (nat_lit 1) q277))
   have q283 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q279 q281 q282
   have q284 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) q243 _ _ _ 1 q278
   have q285 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q284 rfl
   have q286 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q277) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q244 (nat_lit 1) q277))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q243 (nat_lit 1) q277))
   have q287 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q283 q285 q286
   let q288 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q243 (nat_lit 1) q277)) (@Cash.Proof.node (Hy ℝ)
     (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q277) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q244 (nat_lit 1) q277)))
   have q289 := Tropic.X.NF.mul q14 q32 q33 q35 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q277) q265 q288 rfl (Tropic.X.NF.atom q14 q32) q264 q287
   have q290 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) q277
   have q291 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q36 _ _ _ 1 q290
   have q292 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) q243 _ _ _ 1 q291
   have q293 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q292 (@Eq.refl Bool true)
   have q294 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) (⟨0, 1, 0⟩) q291 rfl
   have q295 := @Cash.Proof.preR _ (Tropic.X.NF.setup q14) q244 _ _ _ 1 q291
   have q296 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q295 (@Eq.refl Bool true)
   let q297 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q36 (nat_lit 1) q277
   let q298 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q297
   let q299 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q244 (nat_lit 1) q297)
   have q300 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q14) q298 q299
   have q301 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q294 q296 q300
   let q302 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q243 (nat_lit 1) q297)
   have q303 := @Cash.Proof.ajs (Hy ℝ) (Tropic.X.NF.setup q14) q302 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q299 q298)
   have q304 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q293 q301 q303
   let q305 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q299 q298) q302
   have q306 := Tropic.X.NF.mul q14 q36 q35 q38 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q36 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))) q288 q305 rfl
     (Tropic.X.NF.atom q14 q36) q289 q304
   have q307 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) q299 q298
   have q308 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q298
   let q309 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q54 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   have q310 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q309 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q311 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q310 q308
   have q312 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q311 q307
   have q313 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q299 q298) q302
   have q314 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q312 q313
   have q315 := Tropic.Op.subRow q14 q38 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q54)
   have q316 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) q309
   have q317 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q316 rfl
   have q318 := Tropic.X.NF.scale q14 q54 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q54) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q309) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q309) 0 2 1 0 rfl (@Tropic.Op.scaleMul q14 _ q54 _ 1 2 rfl (@Tropic.Op.castRow q14 2)) (Tropic.X.NF.atom q14 q54) q317
   have q319 := Tropic.X.NF.sub _ q38 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) q54) q48 _ _ _ q315 q306 q318 q314
   have q326 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 23 q40 43 rfl rfl
   have q327 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 24 q41 43 rfl rfl
   have q332 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q62)
   have q338 := fun (q321 : ¬Tropic.Cmp q14 (Scale.v G) q43 q20) => have q325 := (fun (q322 : Tropic.Good q14 false false q40) => have q323 := (Iff.mpr (Tropic.Step.inv_good q14 q40 q41 rfl false false) q322 :);
     have q324 := (Tropic.Step.prod_right _ q42 _ q43 (Tropic.Op.divRow q14 q42 q40) q323 :); (Tropic.Step.cmp_z _ _ _ _ q321 q324 :) :); have q328 := (Tropic.Mag.ofInv _ _ _ _ q326 _ _ q327 (@Eq.refl (Hy ℝ) q41) q325 :);
     have q329 := (Tropic.Mag.ofUnit _ _ q62 _ (Tropic.Mag.negUnit _ _ _ q328) :); have q330 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q14 _ q62 _ (@Tropic.Mag.ofUnit q14 _ q62 _ (@Tropic.Mag.ofOne q14 _ _ q60)) 3) _
     (Tropic.Mag.plus _ _ _ _ q161 _ q329) :); have q331 := (Tropic.X.Gap.lower _ _ (Tropic.X.G.gap _ _ _ (XRTrop.hnat breadth) rfl) q325 :); have q333 := (Tropic.Mag.weak _ _ _ q61 _ _ q60 _ _ q326 q331 q21 q332 :);
     have q334 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.strong q14 _ q62 q25 q20 _ q60 q28 _ q79 q76 q21) _ q333 :); have q335 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q62 _ (@Tropic.Mag.ofMul q14 _ q42 _
     (@Tropic.spot_intro q14 _ 25 q42 43 rfl rfl) q41 _ q327 q43 _ (@Tropic.spot_intro q14 _ 26 q43 43 rfl rfl) (Tropic.Op.divRow q14 q42 q40) (@Tropic.Step.cmp_z q14 _ q43 q20 q321))) _ q334 :);
     have q336 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ (@Tropic.spot_intro q14 _ 26 q43 43 rfl rfl) q321 q21 _ (Tropic.Mag.plus _ _ _ _ q330 _ q335) (@Tropic.checked q14 _ _ 43 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q336) :)
   have q339 := Tropic.Op.impApp _ _ (@Scale.res_approx G q43) (Classical.byContradiction q338)
   have q340 := @Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q20 q52) (@Iff.refl _) q339
   have q344 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q244 (nat_lit 1) q297) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q345 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q309 (⟨2, 0, 0⟩) (⟨0, 2, 0⟩) rfl
   have q346 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q297 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q347 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q345 q346 q183
   have q348 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q344 q347 q183
   have q349 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q243 (nat_lit 1) q297) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q350 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q348 q349 q183
   have q351 := Tropic.X.NF.sub _ q16 _ _ (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) _ _ (Tropic.Op.negRow q14 q48) rfl q319 q350
   have q352 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q244 (nat_lit 1) q297) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q353 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q297 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q354 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q310 q353 q183
   have q355 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q352 q354 q183
   have q356 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q243 (nat_lit 1) q297) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q357 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q49 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q358 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q356 q357
   have q359 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q49 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q360 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q355 q358 q359
   have q361 := Tropic.X.NF.sub _ _ _ _ _ _ _ (@Tropic.Op.subRow q14 q49 _) (Tropic.X.NF.atom q14 q49) q351 q360
   have q362 := Tropic.X.D.good _ true q48 false _ _ q361 (@Tropic.Op.maxY q14 q48 _)
   have q364 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q49 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q365 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q302
   have q366 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q49 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q367 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q366 q365
   have q368 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q299 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14)
     (⟨0, 2, 0⟩) q309) q298)) q302
   have q369 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q367 q368
   let q373 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q50 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   have q374 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) q373
   have q375 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q374 rfl
   have q376 := Tropic.Op.scaleMul q14 2 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q50 (@Scale.R.val G 1)) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
     (@Scale.R.val G 2) (Scale.R.val (Bins.err (bins G) * 1))) 1 2 rfl (Tropic.Op.castRow q14 2)
   have q377 := Tropic.Op.flipMul q14 q50 q20 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q50 (@Scale.R.val G 1)) rfl
   have q378 := Tropic.Op.scaleMul _ _ _ _ _ _ q377 (Tropic.Op.oneRow q14)
   have q379 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q374 rfl
   have q380 := Tropic.X.NF.scale q14 q50 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q50 (@Scale.R.val G 1)) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q373) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q373) 0 1 0 0 rfl q378 (Tropic.X.NF.atom q14 q50) q379
   have q381 := Tropic.X.NF.scale q14 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ q50 (@Scale.R.val G 1)) (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
     (@Scale.R.val G 2) (Scale.R.val (Bins.err (bins G) * 1))) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q373) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q373) 0 2 1 0 (@Eq.refl Bool true) q376 q380 q375
   have q382 := Tropic.Op.subRow q14 q49 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 2) (Scale.R.val (Bins.err (bins G) * 1)))
   have q383 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q373 (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q384 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q383 q359
   have q385 := Tropic.X.NF.sub _ _ _ _ _ _ _ q382 (Tropic.X.NF.atom q14 q49) q381 q384
   have q386 := @Iff.mp (Scale.R.val |q44 - q47| ≤ Scale.R.val (2 * (Bins.err (bins G) * 1))) (@Tropic.Good q14 true true (@Tropic.Op.sub q14 q49 (@HMul.hMul (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _
     (@Scale.R.val G 2) (Scale.R.val (Bins.err (bins G) * 1))))) (@Tropic.Op.leSub q14 q49 _) (@Iff.mp _ _ (@RTrop.le G _ _) h)
   have q387 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q383 q364 q183
   have q388 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q49 _ _ _ q385 q386) q387
   have q389 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q374 rfl
   have q391 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q49 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q392 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q383 q391
   have q396 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q14 q50 q51) (@Iff.mp _ _ (@RTrop.eq G _ _) (@err G qi1)))
   have q397 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q51 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q398 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q373)
   have q399 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q397 q398
   have q400 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q50 q51) (Tropic.X.NF.atom q14 q50) (Tropic.X.NF.atom q14 q51) q399
   have q401 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q373 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q402 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q397 q401 q183
   have q403 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.good _ _ q50 _ _ _ q400 q396) q402
   have q404 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q41 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))
   have q405 := @Cash.Proof.preL _ (Tropic.X.NF.setup q14) q42 _ _ _ 1 q404
   have q406 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) (⟨1, 0, 0⟩) q405 (@Eq.refl Bool true)
   have q407 := Tropic.X.NF.mul _ q42 _ q43 _ _ _ (Tropic.Op.divRow q14 q42 q40) (Tropic.X.NF.atom q14 q42) (Tropic.X.NF.atom q14 q41) q406
   let q409 := Tropic.Mag.join q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 q25 q28) q29) (Q 509400000)
   have q410 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q14 q409)
   have q411 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q410)
   have q412 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q73 q411) _ (@Tropic.Mag.weak q14 _ q409 q61 q28 _ q79 _ _ q73 (Tropic.Step.cost_lb q14 q28) (Tropic.Step.cmp_z _ _ _ _ q76) (@Tropic.Mag.twoMark q14 q409))
   have q413 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ _ _ (@Tropic.Mag.ofOne q14 _ _ q60)) _ q412
   have q414 := Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q79 q76 q21 _ q413 q80
   have q415 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q409 _ (@Tropic.Mag.ofOne q14 _ _ q60)) _ (@Tropic.Mag.plus q14 _ q409 _ (@Tropic.Mag.marked q14 _ q409 q29 _ q83 (@Tropic.Mag.rightMark q14 q409 _ q29 q410)) _
     (@Tropic.Mag.weak q14 _ q409 q61 q29 _ q89 _ _ q83 (Tropic.Step.cost_lb q14 q29) (Tropic.Step.cmp_z _ _ _ _ q85) (@Tropic.Mag.twoMark q14 q409)))
   have q416 := Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q89 q85 q21 _ q415 q90
   have q417 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q409 _ (@Tropic.Mag.ofOne q14 _ _ q60)) _ (@Tropic.Mag.plus q14 _ q409 _ (@Tropic.Mag.marked q14 _ q409 _ _ q93 (@Tropic.Mag.rightMark q14 q409 _ _
     (Tropic.Mag.rootMark q14 q409))) _ (@Tropic.Mag.weak q14 _ q409 q61 _ _ q100 _ _ q93 (Tropic.Step.cost_lb q14 (Q 509400000)) (Tropic.Step.cmp_z _ _ _ _ q96) (@Tropic.Mag.twoMark q14 q409)))
   have q418 := Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q100 q96 q21 _ q417 q101
   have q419 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q414 q416) q418
   have q421 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 14 q30 43 rfl rfl
   have q422 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 15 q15 43 rfl rfl
   have q423 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 16 q31 43 rfl rfl
   have q426 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 17 q32 43 rfl rfl
   have q427 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 18 q33 43 rfl rfl
   have q428 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 19 q35 43 rfl rfl
   have q435 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q436 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q40 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q437 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q435 q436
   have q438 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q40 q23) (Tropic.X.NF.atom q14 q40) (Tropic.X.NF.atom q14 q23) q437
   have q439 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q14 q40 q23) (@QN_cast _))
   have q440 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q40 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q442 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q40 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q443 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q23 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q444 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q442 q443
   have q448 := fun (q434 : ¬Tropic.Cmp q14 q61 q23 q40) => have q441 := (Tropic.X.D.small q14 true q23 true q40 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q40 (nat_lit 1)
     (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))) (Tropic.X.NF.atom q14 q40) q434 :); have q445 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q441 q440) (Tropic.X.D.good _ _ q23 _ _ _ q438 q439) q444 :);
     have q446 := (Tropic.X.D.doneNeg _ _ _ _ _ q445 (Tropic.X.NF.atom q14 q23) q435 :); (@Iff.mp (0 < q23) (¬Tropic.Good q14 true true q23) (Tropic.Op.ltNot q14 q16 q23) (@And.left _ _ (@Q_large _)) q446 :)
   have q449 := Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q448) (Tropic.Step.cmp_z _ _ _ _ q104)
   have q450 := Tropic.Mag.negUnit _ _ _ (Tropic.Mag.ofInv _ _ _ _ q326 _ _ q327 rfl q449)
   have q453 := fun (q451 : Tropic.Good q14 false false q41) => Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q448) (Tropic.Step.cmp_z _ _ _ _ q104) (@Iff.mp _ _ (Tropic.Step.inv_good q14 q40 q41 rfl false false) q451)
   have q454 := Tropic.Step.prod_nz q14 q42 q41 q43 (Tropic.Op.divRow q14 q42 q40) q171 q453
   have q455 := Tropic.Mag.ofMul _ _ _ _ (@Tropic.spot_intro q14 _ 25 q42 43 rfl rfl) _ _ q327 _ _ (@Tropic.spot_intro q14 _ 26 q43 43 rfl rfl) (Tropic.Op.divRow q14 q42 q40) q454
   have q456 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q409 _ q455) _ (@Tropic.Mag.marked q14 _ q409 q25 _ q119 (@Tropic.Mag.leftMark q14 q409 q25 q28 (Tropic.Mag.leftMark _ _ _ _ q410)))
   have q457 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q409 _ q450) _ q456
   have q460 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 21 q38 43 rfl rfl
   have q461 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 27 q48 43 rfl rfl
   have q469 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 28 q49 43 rfl rfl
   have q470 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 29 q50 43 rfl rfl
   have q475 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q14 q15 q39) (@Iff.mp _ _ (@RTrop.eq G q10 _) (@share G qi1 T qi2 qi3 qi4 κ C V pos z)))
   have q477 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q39 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q478 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q216 q477
   have q482 := fun (q474 : ¬Tropic.Cmp q14 q61 q39 q15) => have q476 := (Tropic.X.D.small q14 true q39 true q15 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q205) (Tropic.X.NF.atom q14 q15) q474 :);
     have q479 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q476 q209) (Tropic.X.D.good _ _ q39 _ _ _ q208 q475) q478 :); have q480 := (Tropic.X.D.doneNeg _ _ _ _ _ q479 (Tropic.X.NF.atom q14 q39) q204 :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q219) q480 :)
   have q483 := Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 22 q39 43 rfl rfl) _ _ q422 (Classical.byContradiction q482) (Tropic.Step.cmp_link _ q61 _ _ q220 q19) (Tropic.Mag.twoMark q14 q409)
   have q484 := Tropic.Mag.plus _ _ _ _ q483 _ (@Tropic.Mag.weak q14 _ q409 q61 q23 _ q105 q40 _ q326 (Classical.byContradiction q448) (Tropic.Step.cmp_z _ _ _ _ q104) (Tropic.Mag.twoMark q14 q409))
   let q491 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q42 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q41 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q14))))
   have q493 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q42 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q41 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q14)))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q494 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q491
   have q495 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q397 q494
   have q496 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q43 q51) q407 (Tropic.X.NF.atom q14 q51) q495
   have q498 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q42 (nat_lit 1) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q41 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ)
     (Tropic.X.NF.setup q14)))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q499 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q51 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q500 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q498 q499
   have q502 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q51 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q503 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q373)
   have q504 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q502 q503
   have q505 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q373 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q510 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q141 _ (@Tropic.Mag.negUnit q14 _ _ (@Tropic.Mag.ofOne q14 _ _ q60))) 2
   let q524 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) q299 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14)
     (⟨0, 2, 0⟩) q309) q298)) q302
   have q526 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q345 q308
   have q527 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q526 q307
   have q528 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q527 q313
   have q532 := fun (q530 : ¬Tropic.Good q14 true false q36) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q199) (Tropic.Step.sign_cover _ _ q530)
   have q535 := fun (q533 : ¬Tropic.Good q14 true false q32) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q219) (@Iff.mpr _ _ (@Tropic.Step.inv_good q14 q32 q39 rfl _ _) (@Tropic.Step.sign_cover q14 q32 q533))
   let q543 := Tropic.Mag.join q14 (Tropic.Mag.join q14 q25 q55) q28
   have q544 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q14 q543)
   have q545 := Tropic.Mag.weak _ _ _ q61 _ _ q79 _ _ q73 (Tropic.Step.cost_lb q14 q28) (Tropic.Step.cmp_z _ _ _ _ q76) (Tropic.Mag.twoMark q14 q543)
   have q546 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q73 q544) _ q545
   have q547 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ _ _ (@Tropic.Mag.ofOne q14 _ _ q60)) _ q546
   have q548 := Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q79 q76 q21 _ q547 q80
   have q550 := @trim_pair_ge _ qi1 _ _ _ _ qi2 qi3 qi4 pos z _ (@rfl (Obj.Sub V) ⊤)
   have q552 := fun (q549 : Tropic.Cmp q14 q55 q20 q53) => Iff.mp (@Iff.refl _) q550 (@Iff.mpr _ _ (@RTrop.grow G _ _ _) q549)
   have q554 := Tropic.Op.subRow q14 q53 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q54)
   have q555 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q309 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q556 := Tropic.X.NF.sub q14 q16 q54 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q54) (@Cash.Proof.z (Hy ℝ) (Tropic.X.NF.setup q14)) (@Cash.Proof.leaf (Hy ℝ)
     (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q309) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q309) (Tropic.Op.subRow q14 q16 q54) rfl (Tropic.X.NF.atom q14 q54) q555
   have q557 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q309 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q558 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q559 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q557 q558
   have q560 := Tropic.X.NF.sub _ _ _ _ _ _ _ q554 (Tropic.X.NF.atom q14 q53) q556 q559
   have q561 := Tropic.Op.maxX q14 (@HSub.hSub (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q54) q16
   have q562 := @Cash.Proof.epsL (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))
   have q563 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨2, 0, 0⟩) (⟨1, 0, 0⟩) (⟨2, 0, 0⟩) q562 (@Eq.refl Bool true)
   have q564 := @Cash.Proof.aj (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q309)
   have q565 := @Cash.Proof.mulR _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ q563 q317 q564
   have q566 := Tropic.X.D.scale _ _ _ _ _ _ _ _ (Tropic.X.D.good _ true q38 false _ _ q560 q561) q565
   have q568 := @Cash.Proof.mLeaf _ (Tropic.X.NF.setup q14) _ _ _ (⟨0, 2, 0⟩) (⟨1, 0, 0⟩) (⟨0, 2, 0⟩) q562 rfl
   have q569 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨0, 2, 0⟩) (⟨2, 0, 0⟩) rfl
   have q570 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨2, 0, 0⟩) q309)
   have q571 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q569 q570
   have q582 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q543 _ (@Tropic.Mag.ofInv q14 _ q28 _ q79 q42 _ (@Tropic.spot_intro q14 _ 25 q42 43 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q76))) _ (@Tropic.Mag.marked q14 _ q543 q25 _ q119
     (@Tropic.Mag.leftMark q14 q543 q25 q55 (@Tropic.Mag.leftMark q14 q543 _ q28 (Tropic.Mag.rootMark q14 q543))))
   have q584 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 _ q543 _ (@Tropic.Mag.weak q14 _ q543 q61 q25 _ q118 _ _ q119 (Tropic.Step.cost_lb q14 q25) q117 (Tropic.Mag.twoMark q14 q543)) _ (Tropic.Mag.marked _ _ _ _ _ q73 q544)) _
     (@Tropic.Mag.plus q14 _ q543 _ q545 _ (@Tropic.Mag.weak q14 _ q543 q61 q42 _ (@Tropic.spot_intro q14 _ 25 q42 43 rfl rfl) q36 _ (@Tropic.spot_intro q14 _ 20 q36 43 rfl rfl) q200 q171 (Tropic.Mag.twoMark q14 q543)))
   have q589 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q543 _ (@Tropic.Mag.ofOne q14 _ _ q60)) _ (@Tropic.Mag.marked q14 _ q543 q55 _ (@Tropic.spot_intro q14 _ 33 q56 43 rfl rfl) (@Tropic.Mag.rightMark q14 q543 q25 q55
     (@Tropic.Mag.leftMark q14 q543 _ q28 (Tropic.Mag.rootMark q14 q543))))
   have q592 := Tropic.Mag.rootMark q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 (Tropic.Mag.join q14 q61 q29) (Q 509400000)) q23) (Scale.v G))
   have q593 := Tropic.Mag.weak _ _ _ _ _ _ q59 _ _ q60 (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q24) (Tropic.Mag.rightMark _ _ _ _ q592)
   have q594 := Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q59 q65 q21 _ q593 q66
   have q595 := Tropic.Mag.marked _ _ _ _ _ q93 (@Tropic.Mag.rightMark q14 _ _ _ (@Tropic.Mag.leftMark q14 _ _ q23 (@Tropic.Mag.leftMark q14 _ _ _ q592)))
   have q596 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q14 _ _ _ (@Tropic.Mag.leftMark q14 _ _ q23 (@Tropic.Mag.leftMark q14 _ _ _ q592)))
   have q597 := Tropic.Mag.weak _ _ _ q61 _ _ q100 _ _ q93 (Tropic.Step.cost_lb q14 (Q 509400000)) (Tropic.Step.cmp_z _ _ _ _ q96) q596
   have q598 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ _ _ (@Tropic.Mag.ofOne q14 _ _ q60)) _ (Tropic.Mag.plus _ _ _ _ q595 _ q597)
   have q599 := Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q100 q96 q21 _ q598 q101
   have q600 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.marked q14 _ _ q23 _ q106 (@Tropic.Mag.rightMark q14 _ _ q23 (@Tropic.Mag.leftMark q14 _ _ _ q592))) _ (@Tropic.Mag.weak q14 _ _ q61 q23 _ q105 _ _ q106 (Tropic.Step.cost_lb q14 q23)
     (Tropic.Step.cmp_z _ _ _ _ q104) q596)
   have q601 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ _ _ (@Tropic.Mag.ofOne q14 _ _ q60)) _ q600
   have q602 := Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q105 q104 q21 _ q601 q111
   have q603 := Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q594 q599) q602
   have q604 := Tropic.Mag.joinOut _ _ _ _ q603 (@Tropic.Mag.forceOut q14 _ _ q23 q20 _ q60 _ _ q59 q24 q21 _ q593 q66)
   have q607 := fun (q605 : Tropic.Good q14 false false q56) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q605)
   have q610 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q14 _ _ _ (@Tropic.Mag.leftMark q14 _ _ q23 (@Tropic.Mag.leftMark q14 _ _ _ q592)))
   have q611 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.marked _ _ _ _ _ q83 q610) _ (@Tropic.Mag.weak q14 _ _ q61 q29 _ q89 _ _ q83 (Tropic.Step.cost_lb q14 q29) (Tropic.Step.cmp_z _ _ _ _ q85) q596)
   have q620 := @Iff.mp _ (¬Tropic.Cmp q14 q61 q29 q20) (@Iff.refl _) (@And.right _ _ (@Q_large _))
   have q621 := Tropic.checked q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                        (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                        Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23) fun h =>
                                        Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                        (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23 (Tropic.fork q14 22
     (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49) (Tropic.fork q14 29 (fun h =>
     q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h => q58))))) }) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 34))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 33)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 34)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 43 6))))))) 43 rfl rfl
   let q624 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q55 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   have q626 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q624 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   let q627 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q29 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q624)
   have q628 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q624 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q629 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q29 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q630 := @Cash.Proof.left1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q628 q629
   have q631 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q29 q55) (Tropic.X.NF.atom q14 q29) (Tropic.X.NF.atom q14 q55) q630
   have q632 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q29 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q633 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q632 q628 q183
   have q635 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q29 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))))
   have q636 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q628 q635
   have q638 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q29 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q646 := fun (q590 : Tropic.Cmp q14 q61 q56 q20) => have q608 := (Tropic.Mag.weak _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 33 q56 43 rfl rfl) _ _ q60 q590 q607 q596 :); have q609 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.scaleLB q14 _ _ q55 _ (@Tropic.spot_intro q14 _ 33 q56 43 rfl rfl)) _ q608 :); have q614 := (fun (q591 : ¬Tropic.Cmp q14 (Scale.v G) q29 q20) => have q612 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q89 q591 q21 _
     (Tropic.Mag.plus _ _ _ _ q609 _ q611) (@Tropic.checked q14 _ _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q604 q612) :) :); have q615 := (Tropic.Op.impApp _ _ (@Scale.res_approx G q29)
     (Classical.byContradiction q614) :); have q616 := (@Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q20 q57) (@Iff.refl _) q615 :); have q623 := (fun (q618 : Tropic.Promo q14 true q29 q55) => have q619 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q14 _ q61 q61 q55 _ (@Tropic.spot_intro q14 _ 34 q55 43 rfl rfl) q56 _ (@Tropic.spot_intro q14 _ 33 q56 43 rfl rfl) (Tropic.Step.cost_lb q14 q55) (@Tropic.Step.cmp_link q14 q61 q29 q55
     (@Tropic.Step.promo_cmp q14 q29 q55 _ q618) (Tropic.Step.cmp_z _ _ _ _ q85)) (@Tropic.Mag.rootMark q14 q61)) _ (@Tropic.Mag.plus q14 _ q61 _ (@Tropic.Mag.weak q14 _ q61 q61 q56 _
     (@Tropic.spot_intro q14 _ 33 q56 43 rfl rfl) q20 _ q60 q590 q607 (@Tropic.Mag.rootMark q14 q61)) _ (@Tropic.Mag.weak q14 _ q61 q61 q29 _ q89 q55 _ (@Tropic.spot_intro q14 _ 34 q55 43 rfl rfl) (@Tropic.Step.promo_cmp q14 q29 q55 _ q618)
     (Tropic.Step.cmp_z _ _ _ _ q85) (@Tropic.Mag.rootMark q14 q61))) :); have q622 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q89 q620 q21 _ q619 q621 :); (Tropic.Mag.finish _ _ q622 :) :); have q625 := (Tropic.X.D.lack q14 q29 true q55
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q624) (Tropic.X.NF.atom q14 q55) q623 :); have q641 := (fun (q617 : ¬Tropic.Promo q14 true q29 q57) => have q634 := (Tropic.X.D.negate _ _ _ _ _
     (Tropic.X.D.lack q14 q29 true q57 q627 q631 q617) q633 :); have q637 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q625 q626) q634 q636 :); have q639 := (Tropic.X.D.doneNeg _ _ _ _ _ q637
     (Tropic.X.NF.atom q14 q29) q638 :); (@Iff.mp (0 < q29) (¬Tropic.Good q14 true true q29) (Tropic.Op.ltNot q14 q16 q29) (@And.left _ _ (@Q_large _)) q639 :) :); have q642 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q641) :); have q643 := (Tropic.Step.cmp_link _ q61 _ _ q642 (Tropic.Step.cmp_z _ _ _ _ q85) :); have q644 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 35 q57 43 rfl rfl) _ _ q60 q616 q643 _
     (@Tropic.Mag.plus q14 _ q62 _ (@Tropic.Mag.strong q14 _ q62 q28 q20 _ q60 q29 _ q89 q85 q21) _ (@Tropic.Mag.weak q14 _ q62 q61 q29 _ q89 q57 _ (@Tropic.spot_intro q14 _ 35 q57 43 rfl rfl) q642 (Tropic.Step.cmp_z _ _ _ _ q85) q332))
     (@Tropic.checked q14 _ _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q644) :)
   have q647 := Tropic.Step.cmp_link _ q61 _ _ (Tropic.Step.cost_ub _ _ q646) q607
   have q648 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 34 q55 43 rfl rfl
   have q649 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 33 q56 43 rfl rfl
   have q650 := Tropic.Mag.weak _ _ _ q61 _ _ q648 _ _ q649 (Tropic.Step.cost_lb q14 q55) q647 (Tropic.Mag.twoMark q14 q543)
   have q656 := fun (q653 : ¬Tropic.Cmp q14 (Scale.v G) q29 q20) => have q654 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q89 q653 q21 _ (@Tropic.Mag.plus q14 _ _ _ (@Tropic.Mag.ofUnit q14 _ _ _
     (@Tropic.Mag.ofOne q14 _ _ q60)) _ q611) q90 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q604 q654) :)
   have q657 := Tropic.Op.impApp _ _ (@Scale.res_approx G q29) (Classical.byContradiction q656)
   have q658 := @Iff.mp _ (¬Tropic.Cmp q14 (Scale.v G) q20 q57) (@Iff.refl _) q657
   have q662 := fun (q652 : Tropic.Promo q14 true q29 q57) => have q659 := (Tropic.Step.cmp_link _ q61 _ _ (Tropic.Step.promo_cmp _ _ _ _ q652) (Tropic.Step.cmp_z _ _ _ _ q85) :); have q660 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q14 _ 35 q57 43 rfl rfl) _ _ q60 q658 q659 _ (@Tropic.Mag.plus q14 _ q62 _ (@Tropic.Mag.strong q14 _ q62 q28 q20 _ q60 q29 _ q89 q85 q21) _ (@Tropic.Mag.weak q14 _ q62 q61 q29 _ q89 q57 _
     (@Tropic.spot_intro q14 _ 35 q57 43 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q652) (Tropic.Step.cmp_z _ _ _ _ q85) q332)) (@Tropic.checked q14 _ _ 43 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q660) :)
   have q663 := Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q631 q662) q633
   have q667 := fun (q651 : ¬Tropic.Promo q14 true q29 q55) => have q664 := (Tropic.X.D.plus _ _ _ _ _ _ (@Tropic.X.D.negate q14 _ q29 _ _ (@Tropic.X.D.lack q14 q29 _ q55 _ (Tropic.X.NF.atom q14 q55) q651) q626) q663 q636 :);
     have q665 := (Tropic.X.D.doneNeg _ _ _ _ _ q664 (Tropic.X.NF.atom q14 q29) q638 :); (@Iff.mp (0 < q29) (¬Tropic.Good q14 true true q29) (Tropic.Op.ltNot q14 q16 q29) (@And.left _ _ (@Q_large _)) q665 :)
   have q668 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q667)
   have q669 := Tropic.Mag.weak _ _ _ q61 _ _ q89 _ _ q648 q668 (Tropic.Step.cmp_z _ _ _ _ q85) (Tropic.Mag.twoMark q14 q543)
   have q670 := Tropic.Mag.plus _ _ _ _ q589 _ (Tropic.Mag.plus _ _ _ _ q650 _ q669)
   have q671 := Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q89 q85 q21 _ q670 (@Tropic.checked q14 _ _ 43 rfl (@Eq.refl Bool true))
   have q675 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q676 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))) (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q677 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q309)
   have q678 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q676 q677
   let q683 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q25 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   let q684 := @Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q683
   have q686 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q683 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q690 := Tropic.Mag.times _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q62 _ (@Tropic.Mag.negUnit q14 _ _ (@Tropic.Mag.ofOne q14 _ _ q60))) 2
   have q692 := Tropic.X.G.upper q14 (XRTrop.residue G) q30 (XRTrop.val G ((pearl G)⁻¹)) (@Eq.refl Bool true)
   have q694 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 13 q26 43 rfl rfl
   have q695 := Tropic.spot_intro q14 ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25))
                                           (Tropic.fork q14 5 (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h =>
                                           Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10 (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23)
                                           fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26) fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32)))))
                                           (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20 (fun h => q36) fun h => q38)) (Tropic.fork q14 23
     (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28 (Tropic.fork q14 27 (fun h => q48) fun h => q49)
     (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h => q55) (Tropic.fork q14 35 (fun h => q57) fun h =>
     q58))))) }) 2 q27 43 rfl rfl
   let q701 := @Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q26 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14))
   let q702 := @Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q701) q684
   have q703 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q701 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q704 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) q684
   have q705 := @Cash.Proof.left0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q703 q704
   have q706 := Tropic.X.NF.sub _ _ _ _ _ _ _ (Tropic.Op.subRow q14 q25 q26) (Tropic.X.NF.atom q14 q25) (Tropic.X.NF.atom q14 q26) q705
   have q707 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q683 (⟨0, 1, 0⟩) (⟨1, 0, 0⟩) rfl
   have q708 := @Cash.Proof.azr (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q701)
   have q709 := @Cash.Proof.right1 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q707 q708
   have q714 := @Cash.Proof.cLeaf (Hy ℝ) (Tropic.X.NF.setup q14) q701 (⟨1, 0, 0⟩) (⟨0, 1, 0⟩) rfl
   have q715 := @Cash.Proof.both _ (Tropic.X.NF.setup q14) _ _ _ _ _ _ _ q703 q686 q183
   have q717 := @Cash.Proof.azl (Hy ℝ) (Tropic.X.NF.setup q14) (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) q683)
   have q718 := @Cash.Proof.right0 _ (Tropic.X.NF.setup q14) _ _ _ _ _ q703 q717
   have q724 := Tropic.Mag.strong _ _ q62 _ _ _ q60 _ _ q118 (@Iff.mp _ _ (@Iff.refl _) (@And.right _ _ (@Q_large _))) q21
   have q728 := fun (q1 : ¬1 - (pearl G)⁻¹ * q10 ≤ q11) => have q257 := (fun (q255 : ¬Tropic.Good q14 true false (Tropic.Op.sub q14 q238 (q243 + q244))) => q1 (@Iff.mpr _ _ (@RTrop.le G _ q11) (@Iff.mpr _ _ (@Tropic.Op.leSub q14 q238 _)
     (@Tropic.Step.sign_cover q14 _ q255))) :); have q258 := (Tropic.X.D.good _ _ q31 _ _ _ q254 (Classical.byContradiction q257) :); have q712 := (fun (q129 : Tropic.Promo q14 true q25 q26) => have q226 := (fun
     (q224 : Tropic.Good q14 false false q30) => Tropic.Step.cmp_link _ q61 _ _ (Tropic.Step.promo_cmp _ _ _ _ q129) q117 (@Iff.mp _ _ (@Tropic.Step.inv_good q14 q26 q30 rfl _ _) q224) :); have q229 := (fun
     (q227 : ¬Tropic.Good q14 true false q30) => Tropic.Step.promo_sign _ _ _ _ q129 (@Iff.mp _ _ (@Tropic.Step.inv_good q14 q26 q30 rfl _ _) (@Tropic.Step.sign_cover q14 q30 q227)) :);
     have q233 := (Tropic.Step.prod_sign q14 q30 q15 q31 rfl false false (Classical.byContradiction q229) (Classical.byContradiction q232) :); have q273 := (fun (q223 : ¬Tropic.Promo q14 false q31 q33) =>
     have q270 := (Tropic.X.D.plus _ _ _ _ _ _ q258 (Tropic.X.D.lack q14 q31 false q33 q265 q264 q223) q269 :); have q271 := (Tropic.Step.sign_zero _ _ q233 (Tropic.X.D.doneNeg _ _ _ _ _ q270 q237 q240) :);
     (Tropic.Step.prod_nz q14 q30 q15 q31 rfl q226 q19 q271 :) :); have q274 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q273) :); have q275 := (Tropic.Step.cmp_link _ q61 _ _ q274
     (Tropic.Step.prod_nz q14 q30 q15 q31 rfl q226 q19) :); have q276 := (Tropic.Step.prod_nz q14 q32 q33 q35 rfl q222 q275 :); have q420 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q409 _ (@Tropic.Mag.ofOne q14 _ _ q60)) _
     (@Tropic.Mag.ofUnit q14 _ q409 _ (@Tropic.Mag.ofInv q14 _ q26 _ (@Tropic.spot_intro q14 _ 13 q26 43 rfl rfl) q30 _ (@Tropic.spot_intro q14 _ 14 q30 43 rfl rfl) rfl (@Tropic.Step.cmp_link q14 q61 q25 q26
     (Tropic.Step.promo_cmp _ _ _ _ q129) q117))) :); have q424 := (Tropic.Mag.ofMul _ _ _ _ q421 _ _ q422 _ _ q423 (@Eq.refl (Hy ℝ) q31) (Tropic.Step.prod_nz q14 q30 q15 q31 rfl q226 q19) :); have q425 := (Tropic.Mag.ofUnit _ _ q409 _
     (Tropic.Mag.negUnit _ _ _ q424) :); have q429 := (Tropic.Mag.ofMul _ _ _ _ q426 _ _ q427 _ _ q428 (@Eq.refl (Hy ℝ) q35) q276 :); have q430 := (Tropic.Mag.ofUnit _ _ q409 _ (Tropic.Mag.negUnit _ _ _ q429) :);
     have q431 := (Tropic.Mag.plus _ _ _ _ q420 _ (Tropic.Mag.plus _ _ _ _ q425 _ q430) :); have q432 := (Tropic.Mag.ofUnit _ _ q409 _ (@Tropic.Mag.negUnit q14 _ _ (@Tropic.Mag.ofMul q14 _ q36 _
     (@Tropic.spot_intro q14 _ 20 q36 43 rfl rfl) q35 _ q428 q38 _ (@Tropic.spot_intro q14 _ 21 q38 43 rfl rfl) rfl (@Tropic.Step.prod_nz q14 q36 q35 q38 rfl (Tropic.Step.cmp_link _ q61 _ _ q200 q171) q276))) :);
     have q433 := (Tropic.Mag.plus _ _ _ _ q432 _ (@Tropic.Mag.ofUnit q14 _ q409 _ (@Tropic.Mag.ofInv q14 _ q32 _ q426 q39 _ (@Tropic.spot_intro q14 _ 22 q39 43 rfl rfl) rfl q222)) :); have q458 := (Tropic.Mag.plus _ _ _ _ q431 _
     (Tropic.Mag.plus _ _ _ _ q433 _ q457) :); have q459 := (Tropic.Step.prod_nz q14 q36 q35 q38 rfl (Tropic.Step.cmp_link _ q61 _ _ q200 q171) q276 :); have q511 := (Tropic.Mag.plus _ _ _ _ q510 _ (@Tropic.Mag.ofUnit q14 _ q141 _
     (@Tropic.Mag.ofInv q14 _ q26 _ (@Tropic.spot_intro q14 _ 13 q26 43 rfl rfl) q30 _ q421 rfl (@Tropic.Step.cmp_link q14 q61 q25 q26 (Tropic.Step.promo_cmp _ _ _ _ q129) q117))) :); have q512 := (Tropic.Mag.plus _ _ _ _ q511 _
     (@Tropic.Mag.plus q14 _ q141 _ (@Tropic.Mag.ofUnit q14 _ q141 _ (Tropic.Mag.negUnit _ _ _ q424)) _ (@Tropic.Mag.ofUnit q14 _ q141 _ (Tropic.Mag.negUnit _ _ _ q429))) :); have q513 := (Tropic.Mag.ofUnit _ _ q141 _
     (@Tropic.Mag.negUnit q14 _ _ (@Tropic.Mag.ofMul q14 _ q36 _ (@Tropic.spot_intro q14 _ 20 q36 43 rfl rfl) q35 _ q428 q38 _ q460 rfl q459)) :); have q514 := (Tropic.Mag.plus _ _ _ _ q513 _ (@Tropic.Mag.ofUnit q14 _ q141 _
     (@Tropic.Mag.ofInv q14 _ q32 _ q426 q39 _ (@Tropic.spot_intro q14 _ 22 q39 43 rfl rfl) rfl q222)) :); have q515 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 _ q141 _ q26 _ (@Tropic.spot_intro q14 _ 13 q26 43 rfl rfl) q20 _ q60
     (@Tropic.X.G.upper q14 _ q26 (@XRTrop.val G _) (@Eq.refl Bool true)) (@Tropic.Step.cmp_link q14 q61 q25 q26 (Tropic.Step.promo_cmp _ _ _ _ q129) q117) q142) _ (@Tropic.Mag.ofUnit q14 _ q141 _ (@Tropic.Mag.ofInv q14 _ q28 _ q79 q42 _
     (@Tropic.spot_intro q14 _ 25 q42 43 rfl rfl) rfl (Tropic.Step.cmp_z _ _ _ _ q76))) :); have q516 := (Tropic.Mag.plus _ _ _ _ q512 _ (Tropic.Mag.plus _ _ _ _ q514 _ q515) :); have q517 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.plus q14 _ q141 _ (@Tropic.Mag.marked q14 _ q141 q28 _ q73 (@Tropic.Mag.rightMark q14 q141 q61 q28 q146)) _ (@Tropic.Mag.weak q14 _ q141 q61 q28 _ q79 _ _ q73 (Tropic.Step.cost_lb q14 q28) (Tropic.Step.cmp_z _ _ _ _ q76)
     (Tropic.Mag.leftMark _ _ _ _ q146))) _ (@Tropic.Mag.plus q14 _ q141 _ (@Tropic.Mag.weak q14 _ q141 q61 q42 _ (@Tropic.spot_intro q14 _ 25 q42 43 rfl rfl) q36 _ (@Tropic.spot_intro q14 _ 20 q36 43 rfl rfl) q200 q171
     (Tropic.Mag.leftMark _ _ _ _ q146)) _ (@Tropic.Mag.weak q14 _ q141 q61 q31 _ q423 q33 _ q427 q274 (Tropic.Step.prod_nz q14 q30 q15 q31 rfl q226 q19) (Tropic.Mag.leftMark _ _ _ _ q146))) :); have q536 := (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q273) :); have q537 := (Tropic.Step.prod_sign q14 q32 q33 q35 rfl false true (Classical.byContradiction q535) (Tropic.Step.sign_cover _ _ q536) :);
     have q538 := (Tropic.Step.prod_sign q14 q36 q35 q38 rfl false true (Classical.byContradiction q532) q537 :); have q578 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q14 _ q543 _ (@Tropic.Mag.negUnit q14 _ _
     (@Tropic.Mag.ofOne q14 _ _ q60))) _ (@Tropic.Mag.ofUnit q14 _ q543 _ (@Tropic.Mag.ofInv q14 _ q26 _ (@Tropic.spot_intro q14 _ 13 q26 43 rfl rfl) q30 _ q421 rfl (@Tropic.Step.cmp_link q14 q61 q25 q26
     (Tropic.Step.promo_cmp _ _ _ _ q129) q117))) :); have q579 := (Tropic.Mag.plus _ _ _ _ q578 _ (@Tropic.Mag.plus q14 _ q543 _ (@Tropic.Mag.ofUnit q14 _ q543 _ (Tropic.Mag.negUnit _ _ _ q424)) _ (@Tropic.Mag.ofUnit q14 _ q543 _
     (Tropic.Mag.negUnit _ _ _ q429))) :); have q580 := (Tropic.Mag.ofUnit _ _ q543 _ (@Tropic.Mag.negUnit q14 _ _ (@Tropic.Mag.ofMul q14 _ q36 _ (@Tropic.spot_intro q14 _ 20 q36 43 rfl rfl) q35 _ q428 q38 _ q460 rfl q459)) :);
     have q581 := (Tropic.Mag.plus _ _ _ _ q580 _ (@Tropic.Mag.ofUnit q14 _ q543 _ (@Tropic.Mag.ofInv q14 _ q32 _ q426 q39 _ (@Tropic.spot_intro q14 _ 22 q39 43 rfl rfl) rfl q222)) :); have q583 := (Tropic.Mag.plus _ _ _ _ q579 _
     (Tropic.Mag.plus _ _ _ _ q581 _ q582) :); have q682 := (fun (q130 : Tropic.Cmp q14 q61 q26 q25) => have q485 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 _ q409 q61 q26 _
     (@Tropic.spot_intro q14 _ 13 q26 43 rfl rfl) q25 _ q118 q130 (@Tropic.Step.cmp_link q14 q61 q25 q26 (Tropic.Step.promo_cmp _ _ _ _ q129) q117) (Tropic.Mag.twoMark q14 q409)) _ q484 :); have q523 := (fun
     (q320 : Tropic.Promo q14 false q38 q48) => have q372 := (fun (q343 : ¬Tropic.Promo q14 true q48 q49) => have q363 := (Tropic.X.D.lack q14 q48 true q49 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ)
     (Tropic.X.NF.setup q14) q49 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))) (Tropic.X.NF.atom q14 q49) q343 :); have q370 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q363 q364) q362 q369 :);
     (Tropic.Step.promo_sign _ _ _ _ q320 (Tropic.X.D.donePos _ _ _ _ q370 q319) :) :); have q395 := (fun (q342 : ¬Tropic.Promo q14 true q49 q50) => have q390 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (@Tropic.X.D.lack q14 q49 _ q50 _
     (Tropic.X.NF.atom q14 q50) q342) q389 :); have q393 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q390 q388 q392) (Tropic.X.NF.atom q14 q49) q366 :); (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q372) q393 :) :); have q462 := (Tropic.Mag.weak _ _ _ q61 _ _ q460 _ _ q461 (Tropic.Step.promo_cmp _ _ _ _ q320) q459 (Tropic.Mag.twoMark q14 q409) :); have q463 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q372) :); have q464 := (Tropic.Step.cmp_link _ q61 _ _ (Tropic.Step.promo_cmp _ _ _ _ q320) q459 :); have q465 := (Tropic.Mag.weak _ _ _ q61 _ _ q461 _ _ (@Tropic.spot_intro q14 _ 28 q49 43 rfl rfl) q463 q464
     (Tropic.Mag.twoMark q14 q409) :); have q466 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 _ q409 q61 q31 _ q423 q33 _ q427 q274 (Tropic.Step.prod_nz q14 q30 q15 q31 rfl q226 q19) (@Tropic.Mag.twoMark q14 q409)) _
     (Tropic.Mag.plus _ _ _ _ q462 _ q465) :); have q467 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 _ q409 _ (@Tropic.Mag.weak q14 _ q409 q61 q25 _ q118 _ _ q119 (Tropic.Step.cost_lb q14 q25) q117 (@Tropic.Mag.twoMark q14 q409)) _
     (@Tropic.Mag.weak q14 _ q409 q61 q42 _ (@Tropic.spot_intro q14 _ 25 q42 43 rfl rfl) q36 _ (@Tropic.spot_intro q14 _ 20 q36 43 rfl rfl) q200 q171 (@Tropic.Mag.twoMark q14 q409))) _ q466 :); have q468 := (Tropic.Step.promo_cmp _ _ _ _
     (Classical.byContradiction q395) :); have q471 := (Tropic.Mag.weak _ _ _ q61 _ _ q469 _ _ q470 q468 (Tropic.Step.cmp_link _ q61 _ _ q463 q464) (Tropic.Mag.twoMark q14 q409) :); have q472 := (Tropic.Step.cmp_link _ q61 _ _ q468
     (Tropic.Step.cmp_link _ q61 _ _ q463 q464) :); have q490 := (fun (q408 : Tropic.Cmp q14 q61 q50 q43) => have q473 := (Tropic.Mag.weak _ _ _ _ _ _ q470 _ _ (@Tropic.spot_intro q14 _ 26 q43 43 rfl rfl) q408 q472
     (Tropic.Mag.twoMark q14 q409) :); have q486 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q471 _ q473) _ q485 :); have q487 := (Tropic.Mag.plus _ _ _ _ q458 _ (Tropic.Mag.plus _ _ _ _ q467 _ q486) :);
     have q488 := (Tropic.Mag.forceOut _ _ _ _ _ _ q60 _ _ q105 q104 q21 _ q487 (@Tropic.checked q14 _ _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q419 q488) :) :);
     have q492 := (Tropic.X.D.small q14 true q50 true q43 q491 q407 q490 :); have q508 := (fun (q341 : ¬Tropic.Promo q14 false q50 q52) => have q497 := (Tropic.X.D.lack q14 q50 false q52 (@Cash.Proof.node (Hy ℝ) (Tropic.X.NF.setup q14)
     (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨0, 1, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q51 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))) q491) q496 q341 :);
     have q501 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q492 q493) q497 q500 :); have q506 := (Tropic.X.D.doneNeg _ _ _ _ _ (Tropic.X.D.plus _ _ _ _ _ _ q403 q501 q504) (Tropic.X.NF.atom q14 q50) q505 :);
     (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q395) q506 :) :); have q509 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q508) :); have q518 := (Tropic.Mag.plus _ _ _ _
     (@Tropic.Mag.weak q14 _ q141 q61 q49 _ q469 q50 _ q470 q468 (Tropic.Step.cmp_link _ q61 _ _ q463 q464) (Tropic.Mag.leftMark _ _ _ _ q146)) _ (@Tropic.Mag.plus q14 _ q141 _ (@Tropic.Mag.weak q14 _ q141 q61 q50 _ q470 q52 _
     (@Tropic.spot_intro q14 _ 30 q52 43 rfl rfl) q509 q472 (Tropic.Mag.leftMark _ _ _ _ q146)) _ (@Tropic.Mag.weak q14 _ q141 q61 q39 _ (@Tropic.spot_intro q14 _ 22 q39 43 rfl rfl) q15 _ q422 (Classical.byContradiction q482)
     (Tropic.Step.cmp_link _ q61 _ _ q220 q19) (Tropic.Mag.leftMark _ _ _ _ q146))) :); have q519 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 _ q141 _ (@Tropic.Mag.weak q14 _ q141 q61 q38 _ q460 q48 _ q461
     (Tropic.Step.promo_cmp _ _ _ _ q320) q459 (Tropic.Mag.leftMark _ _ _ _ q146)) _ (@Tropic.Mag.weak q14 _ q141 q61 q48 _ q461 q49 _ q469 q463 q464 (Tropic.Mag.leftMark _ _ _ _ q146))) _ q518 :);
     have q520 := (Tropic.Mag.plus _ _ _ _ q516 _ (Tropic.Mag.plus _ _ _ _ q517 _ q519) :); have q521 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 30 q52 43 rfl rfl) _ _ q60 q340
     (Tropic.Step.cmp_link _ q61 _ _ q509 q472) _ q520 (@Tropic.checked q14 _ _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q159 q521) :) :); have q541 := (fun
     (q131 : ¬Tropic.Promo q14 false q38 q54) => have q525 := (Tropic.X.D.scale _ _ _ _ _ _ _ _ (@Tropic.X.D.lack q14 q38 _ q54 _ (Tropic.X.NF.atom q14 q54) q131) q317 :); have q529 := (Tropic.X.D.plus _ _ _ _ _ _ q525
     (Tropic.X.D.lack q14 q38 false q48 q524 q319 q523) q528 :); have q539 := (Tropic.Step.sign_zero _ _ (Tropic.X.D.donePos _ _ _ _ q529 q306) q538 :); (Tropic.Step.prod_nz q14 q36 q35 q38 rfl
     (Tropic.Step.cmp_link _ q61 _ _ q200 q171) q276 q539 :) :); have q576 := (fun (q553 : ¬Tropic.Cmp q14 q61 q38 q53) => have q567 := (Tropic.X.D.small q14 true q38 true q53 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩)
     (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))) (Tropic.X.NF.atom q14 q53) q553 :); have q572 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.scale _ _ _ _ _ _ _ _ q567 q568) q566 q571 :); have q573 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.lack q14 q38 false q48 q524 q319 q523) q572 q314 :); have q574 := (Tropic.Step.sign_zero _ _
     (Tropic.X.D.donePos _ _ _ _ q573 q306) q538 :); (Tropic.Step.prod_nz q14 q36 q35 q38 rfl (Tropic.Step.cmp_link _ q61 _ _ q200 q171) q276 q574 :) :); have q577 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q576) q459 :);
     have q673 := (fun (q542 : Tropic.Cmp q14 q61 q54 q53) => have q585 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.weak q14 _ q543 q61 q54 _ (@Tropic.spot_intro q14 _ 32 q54 43 rfl rfl) q53 _ (@Tropic.spot_intro q14 _ 31 q53 43 rfl rfl) q542
     (@Tropic.Step.cmp_link q14 q61 q38 q54 (@Tropic.Step.promo_cmp q14 q38 q54 _ (Classical.byContradiction q541)) q459) (Tropic.Mag.twoMark q14 q543)) _ (@Tropic.Mag.plus q14 _ q543 _ (@Tropic.Mag.weak q14 _ q543 q61 q26 _
     (@Tropic.spot_intro q14 _ 13 q26 43 rfl rfl) q25 _ q118 q130 (@Tropic.Step.cmp_link q14 q61 q25 q26 (Tropic.Step.promo_cmp _ _ _ _ q129) q117) (Tropic.Mag.twoMark q14 q543)) _ (@Tropic.Mag.weak q14 _ q543 q61 q39 _
     (@Tropic.spot_intro q14 _ 22 q39 43 rfl rfl) q15 _ q422 (Classical.byContradiction q482) (Tropic.Step.cmp_link _ q61 _ _ q220 q19) (Tropic.Mag.twoMark q14 q543))) :); have q586 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q14 _ q543 _
     (@Tropic.Mag.weak q14 _ q543 q61 q31 _ q423 q33 _ q427 q274 (Tropic.Step.prod_nz q14 q30 q15 q31 rfl q226 q19) (Tropic.Mag.twoMark q14 q543)) _ (@Tropic.Mag.weak q14 _ q543 q61 q38 _ q460 q54 _
     (@Tropic.spot_intro q14 _ 32 q54 43 rfl rfl) (@Tropic.Step.promo_cmp q14 q38 q54 _ (Classical.byContradiction q541)) q459 (Tropic.Mag.twoMark q14 q543))) _ q585 :); have q587 := (Tropic.Mag.plus _ _ _ _ q583 _
     (Tropic.Mag.plus _ _ _ _ q584 _ q586) :); have q588 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 31 q53 43 rfl rfl) _ _ q60 q552 q577 _ q587 (@Tropic.checked q14 _ _ 43 rfl (@Eq.refl Bool true)) :);
     have q672 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q548 q588) q671 :); (Tropic.Mag.finish _ _ q672 :) :); have q674 := (Tropic.X.D.small q14 true q54 true q53 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14)
     (⟨1, 0, 0⟩) (@Cash.Proof.pre (Hy ℝ) (Tropic.X.NF.setup q14) q53 (nat_lit 1) (@Cash.Proof.eps (Hy ℝ) (Tropic.X.NF.setup q14)))) (Tropic.X.NF.atom q14 q53) q673 :); have q679 := (Tropic.X.D.plus _ _ _ _ _ _
     (Tropic.X.D.negate _ _ _ _ _ q674 q675) (Tropic.X.D.good _ true q54 false _ _ q560 q561) q678 :); have q680 := (Tropic.X.D.donePos _ _ _ _ q679 (Tropic.X.NF.atom q14 q54) :); (Tropic.Step.promo_sign _ _ _ _
     (Classical.byContradiction q541) q680 :) :); have q685 := (Tropic.X.D.small q14 true q26 true q25 q684 (Tropic.X.NF.atom q14 q25) q682 :); have q688 := (Tropic.Step.cmp_link _ q61 _ _ (Tropic.Step.promo_cmp _ _ _ _ q129) q117 :);
     have q691 := (Tropic.Mag.plus _ _ _ _ q690 _ (@Tropic.Mag.ofUnit q14 _ q62 _ (@Tropic.Mag.ofInv q14 _ q26 _ (@Tropic.spot_intro q14 _ 13 q26 43 rfl rfl) q30 _ q421 rfl q688)) :); have q693 := (Tropic.Mag.weak q14
     ({ base := 43, env := Tropic.fork q14 17 (Tropic.fork q14 8 (Tropic.fork q14 3 (Tropic.fork q14 1 (Tropic.fork q14 0 (fun h => q20) fun h => Q 510000000) (Tropic.fork q14 2 (fun h => q27) fun h => q25)) (Tropic.fork q14 5
          (Tropic.fork q14 4 (fun h => q28) fun h => Tropic.Step.cost q14 q28) (Tropic.fork q14 6 (fun h => q29) (Tropic.fork q14 7 (fun h => Tropic.Step.cost q14 q29) fun h => Q 509400000)))) (Tropic.fork q14 12 (Tropic.fork q14 10
          (Tropic.fork q14 9 (fun h => Tropic.Step.cost q14 (Q 509400000)) fun h => q23) (Tropic.fork q14 11 (fun h => Tropic.Step.cost q14 q23) fun h => Tropic.Step.cost q14 q25)) (Tropic.fork q14 14 (Tropic.fork q14 13 (fun h => q26)
          fun h => q30) (Tropic.fork q14 15 (fun h => q15) (Tropic.fork q14 16 (fun h => q31) fun h => q32))))) (Tropic.fork q14 26 (Tropic.fork q14 21 (Tropic.fork q14 19 (Tropic.fork q14 18 (fun h => q33) fun h => q35) (Tropic.fork q14 20
     (fun h => q36) fun h => q38)) (Tropic.fork q14 23 (Tropic.fork q14 22 (fun h => q39) fun h => q40) (Tropic.fork q14 24 (fun h => q41) (Tropic.fork q14 25 (fun h => q42) fun h => q43)))) (Tropic.fork q14 31 (Tropic.fork q14 28
     (Tropic.fork q14 27 (fun h => q48) fun h => q49) (Tropic.fork q14 29 (fun h => q50) (Tropic.fork q14 30 (fun h => q52) fun h => q53))) (Tropic.fork q14 33 (Tropic.fork q14 32 (fun h => q54) fun h => q56) (Tropic.fork q14 34 (fun h =>
     q55) (Tropic.fork q14 35 (fun h => q57) fun h => q58))))) }) q62 (Scale.v G) q30 (Tropic.Pack.spot (Nat.pow 43 14)) q421 q20 (Tropic.Pack.spot (Nat.pow 43 0)) q60 q692 q226 q63 :); have q700 := (fun
     (q687 : Tropic.Promo q14 false q26 q27) => have q689 := (Tropic.Step.cmp_link _ q61 _ _ (Tropic.Step.promo_cmp _ _ _ _ q687) q688 :); have q696 := (Tropic.Mag.weak _ _ _ q61 _ _ q694 _ _ q695
     (Tropic.Step.promo_cmp _ _ _ _ q687) q688 q332 :); have q697 := (Tropic.Mag.plus _ _ _ _ q691 _ (Tropic.Mag.plus _ _ _ _ q693 _ q696) :); have q698 := (Tropic.Mag.forceOut _ _ _ _ _ _
     (@Tropic.spot_intro q14 _ 2 q27 43 rfl rfl) _ _ q60 q127 q689 _ q697 (@Tropic.checked q14 _ _ 43 rfl (@Eq.refl Bool true)) :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q698) :) :);
     have q710 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q685 q686) (Tropic.X.D.lack q14 q26 false q27 q702 q706 q700) q709 :); have q711 := (Tropic.X.D.doneNeg _ _ _ _ _ q710 (Tropic.X.NF.atom q14 q26) q703 :);
     (Tropic.Step.promo_sign _ _ _ _ q129 q711 :) :); have q713 := (Tropic.X.D.lack q14 q25 true q26 (@Cash.Proof.leaf (Hy ℝ) (Tropic.X.NF.setup q14) (⟨1, 0, 0⟩) q701) (Tropic.X.NF.atom q14 q26) q712 :); have q722 := (fun
     (q128 : ¬Tropic.Promo q14 true q25 q27) => have q716 := (Tropic.X.D.negate _ _ _ _ _ (Tropic.X.D.lack _ _ _ _ _ q706 q128) q715 :); have q719 := (Tropic.X.D.plus _ _ _ _ _ _ (Tropic.X.D.negate _ _ _ _ _ q713 q714) q716 q718 :);
     have q720 := (Tropic.X.D.doneNeg _ _ _ _ _ q719 (Tropic.X.NF.atom q14 q25) q707 :); (@Iff.mp (0 < q25) (¬Tropic.Good q14 true true q25) (Tropic.Op.ltNot q14 q16 q25) (@And.left _ _ (@Q_large _)) q720 :) :);
     have q723 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q722) :); have q725 := (Tropic.Mag.plus _ _ _ _ q724 _ (@Tropic.Mag.weak q14 _ q62 q61 q25 _ q118 q27 _ q695 q723 q117 q332) :);
     have q726 := (Tropic.Mag.forceOut _ _ _ _ _ _ (@Tropic.spot_intro q14 _ 2 q27 43 rfl rfl) _ _ q60 q127 (Tropic.Step.cmp_link _ q61 _ _ q723 q117) _ q725 (@Tropic.checked q14 _ _ 43 rfl (@Eq.refl Bool true)) :);
     (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q67 q726) :)
   exact Classical.byContradiction q728)

/-- Pad with same endpoints. -/
theorem packed : z.tray.Packed (peak G) := by
  refine ⟨z.tray.lo,z.tray.hi,_,?_,fun w => (z.piece w).le,
    ?_, ⟨z.low_mix,z.high_mix⟩⟩
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     have q2 := @instHFiniteProdObj _ _ (instHFiniteHFin (courses + 1)) (instHFiniteHFin skips)
     have q3 := @instHFiniteProdObj _ _ (instHFiniteHFin breadth) q2
     have q4 := @instHFiniteProdObj _ _ qi2 q3
     have q5 := @testable_prod _ _ instTestableLevel instTestableJog
     have q6 := @testable_prod _ _ qi3 (@testable_prod _ _ instTestableThrow q5)
     have q7 := @instNonemptyElProdObj _ _ instNonemptyElLevel instNonemptyElJog
     have q8 := @instNonemptyElProdObj _ _ instNonemptyElThrow q7
     have q9 := @instNonemptyElProdObj _ _ qi4 q8
     let q10 := Tray.share (tray z)
     let q11 := (pearl G)⁻¹ * q10
     let q12 := Q 509100000
     have q14 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q15 : Tropic.Kit := { K := Hy ℝ, field := instFieldHy, order := instLinearOrderHy, strict := q14 }
     let q16 := Tropic.Step.one q15
     let q18 := Q 509000000
     let q19 := Tropic.Step.zero q15
     have q21 := fun (q17 : Tropic.Good q15 false false q18) => @Iff.mp (0 < q18) (¬Tropic.Good q15 true true q18) (Tropic.Op.ltNot q15 q19 q18) (@And.left _ _ (@Q_large _)) (Tropic.Step.of_zero q15 q18 true q17)
     let q22 := Scale.v polish
     have q23 := Tropic.Step.cmp_link q15 q22 q18 q16 (@And.right _ _ (@QS_cmp _)) q21
     have q24 := @Nat.le_of_ble_eq_true (Nat.succ 509400000) 510000000 rfl
     let q25 := Q 509400000
     have q26 := @Iff.mp _ (¬Tropic.Cmp q15 q25 (Q 510000000) q16) (@Iff.refl _) (Q_gap q24)
     let q27 := Scale.R.val (Scale.res G q12)
     let q28 := q12 - q27
     let q29 := Scale.R.val (Scale.res G q22)
     let q30 := Tropic.Step.cost q15 q29
     let q31 := Scale.R.val q10
     let q32 := Scale.R.val (pearl G)⁻¹ * q31
     let q33 := Tropic.Step.cost q15 q22
     let q34 := q22 - q29
     let q35 : (Tropic.Basis q15) := { base := 13, env := Tropic.fork q15 7 (Tropic.fork q15 3 (Tropic.fork q15 1 (Tropic.fork q15 0 (fun h => q28) fun h => q16) (Tropic.fork q15 2 (fun h => q12) fun h => Q 510000000)) (Tropic.fork q15 5
                                         (Tropic.fork q15 4 (fun h => Tropic.Step.cost q15 q12) fun h => q25) (Tropic.fork q15 6 (fun h => Tropic.Step.cost q15 q25) fun h => q27))) (Tropic.fork q15 11 (Tropic.fork q15 9 (Tropic.fork q15 8
       (fun h => q30) fun h => (Scale.R.val (pearl G))⁻¹) (Tropic.fork q15 10 (fun h => q31) fun h => q32)) (Tropic.fork q15 13 (Tropic.fork q15 12 (fun h => q29) fun h => q22) (Tropic.fork q15 14 (fun h => q33) (Tropic.fork q15 15
       (fun h => q18) fun h => q34)))) }
     have q36 := Tropic.spot_intro q15 q35 3 (Q 510000000) 13 rfl rfl
     let q37 := Tropic.Mag.join q15 q25 (Scale.v G)
     let q38 := Tropic.Mag.join q15 q37 q12
     have q39 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.rootMark q15 q38)
     have q40 := Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rightMark _ _ _ _ q39)
     have q41 := Tropic.checked q15 q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 3))))) 13 rfl rfl
     have q42 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) _ _ q36 q26 q23 _ q40 q41
     have q43 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl)
     have q44 := Tropic.Mag.rightMark _ _ _ _ (Tropic.Mag.rootMark q15 q38)
     have q45 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q15 q35 4 _ 13 rfl rfl) q44
     have q46 := @Nat.le_of_ble_eq_true (Nat.succ 509000000) 509100000 rfl
     have q47 := @Iff.mp _ (¬Tropic.Cmp q15 q18 q12 q16) (@Iff.refl _) (Q_gap q46)
     have q48 := Tropic.spot_intro q15 q35 4 (Tropic.Step.cost q15 q12) 13 rfl rfl
     let q49 := Tropic.Step.two q15
     have q50 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q15 q35 2 q12 13 rfl rfl) _ _ q48 (Tropic.Step.cost_lb q15 q12) (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q15 q38)
     have q51 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q43) _ (Tropic.Mag.plus _ _ _ _ q45 _ q50)
     have q53 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q15 q35 6 _ 13 rfl rfl) (Tropic.Mag.leftMark _ _ _ _ q39)
     have q54 := @Nat.le_of_ble_eq_true (Nat.succ 509100000) 509400000 rfl
     have q55 := @Iff.mp _ (¬Tropic.Cmp q15 q12 q25 q16) (@Iff.refl _) (Q_gap q54)
     have q56 := Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q15 q35 5 q25 13 rfl rfl) _ _ (@Tropic.spot_intro q15 q35 6 _ 13 rfl rfl) (Tropic.Step.cost_lb q15 q25) (Tropic.Step.cmp_z _ _ _ _ q55) (Tropic.Mag.twoMark q15 q38)
     have q57 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q38 _ q43) _ (Tropic.Mag.plus _ _ _ _ q53 _ q56)
     have q58 := Tropic.checked q15 q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 6))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 5))))))) 13 rfl rfl
     have q59 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) _ _ (Tropic.spot_intro q15 q35 5 q25 13 rfl rfl) q55 q23 _ q57 q58
     have q61 := fun (q13 : ¬Tropic.Cmp q15 (Scale.v G) q12 q16) => have q52 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) _ _ (Tropic.spot_intro q15 q35 2 q12 13 rfl rfl) q13 q23 _ q51
       (@Tropic.checked q15 q35 _ 13 rfl rfl) :); have q60 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q42 q52) q59 :); (Tropic.Mag.finish _ _ q60 :)
     have q62 := Tropic.Op.impApp _ _ (@Scale.res_approx G q12) (Classical.byContradiction q61)
     have q63 := @Iff.mp _ (¬Tropic.Cmp q15 (Scale.v G) q16 q28) (@Iff.refl _) q62
     have q67 := Tropic.Mag.rootMark q15 (Tropic.Mag.join q15 (Tropic.Mag.join q15 q37 q18) q12)
     have q68 := Tropic.Mag.leftMark _ _ _ _ (Tropic.Mag.leftMark _ _ _ _ q67)
     have q69 := Tropic.Mag.weak _ _ _ _ _ _ q36 _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) (@tall _ qi1) (Tropic.Step.cmp_z _ _ _ _ q26) (Tropic.Mag.rightMark _ _ _ _ q68)
     have q70 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) _ _ q36 q26 q23 _ q69 q41
     have q72 := Tropic.Mag.ofUnit _ _ q49 _ (Tropic.Mag.negUnit _ _ _ q43)
     have q75 := fun (q73 : Tropic.Good q15 false false q33) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q73)
     have q79 := @Iff.mp _ (¬Tropic.Cmp q15 q49 q18 q16) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q80 := Tropic.checked q15 q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 13 15))))) 13 rfl rfl
     have q82 := fun (q71 : Tropic.Cmp q15 q49 q33 q16) => have q76 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q35 14 q33 13 rfl rfl) _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) q71 q75 (Tropic.Mag.rootMark q15 q49) :);
       have q77 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q15 q35 14 q33 13 rfl rfl) _ (Tropic.Mag.plus _ _ _ _ q72 _ q76) (@Tropic.checked q15 q35 _ 13 rfl rfl) :); have q78 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q15 q35 15 q18 13 rfl rfl) _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) (@And.right _ _ (@QS_cmp _)) q21 q77 :); have q81 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) _ _
       (Tropic.spot_intro q15 q35 15 q18 13 rfl rfl) q79 q23 _ q78 q80 :); (Tropic.Mag.finish _ _ q81 :)
     have q83 := Tropic.Step.cmp_link _ q49 _ _ (Tropic.Step.cost_ub _ _ q82) q75
     have q84 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q35 13 q22 13 rfl rfl) _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) (@And.left _ _ (@QS_cmp _)) q83 (@Tropic.Mag.rightMark q15 _ q37 q18
       (Tropic.Mag.leftMark _ _ _ _ q67))
     have q86 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q35 _ _ q43) _ (@Tropic.Mag.plus q15 q35 _ _ (@Tropic.Mag.marked q15 q35 _ q12 _ q48 (@Tropic.Mag.rightMark q15 _ _ q12 q67)) _ (@Tropic.Mag.weak q15 q35 _ q49 q12 _
       (Tropic.spot_intro q15 q35 2 q12 13 rfl rfl) _ _ q48 (Tropic.Step.cost_lb q15 q12) (Tropic.Step.cmp_z _ _ _ _ q47) (@Tropic.Mag.twoMark q15 _)))
     have q87 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) _ _ (Tropic.spot_intro q15 q35 2 q12 13 rfl rfl) q47 q23 _ q86 (@Tropic.checked q15 q35 _ 13 rfl rfl)
     have q89 := Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q35 _ _ q43) _ (@Tropic.Mag.plus q15 q35 _ _ (@Tropic.Mag.marked q15 q35 _ q25 _ (@Tropic.spot_intro q15 q35 6 _ 13 rfl rfl) (@Tropic.Mag.leftMark q15 _ q25 _ q68)) _
       (@Tropic.Mag.weak q15 q35 _ q49 q25 _ (Tropic.spot_intro q15 q35 5 q25 13 rfl rfl) _ _ (@Tropic.spot_intro q15 q35 6 _ 13 rfl rfl) (Tropic.Step.cost_lb q15 q25) (Tropic.Step.cmp_z _ _ _ _ q55) (@Tropic.Mag.twoMark q15 _)))
     have q90 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) _ _ (Tropic.spot_intro q15 q35 5 q25 13 rfl rfl) q55 q23 _ q89 q58
     have q92 := fun (q66 : ¬Tropic.Cmp q15 (Scale.v G) q22 q16) => have q85 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) _ _ (Tropic.spot_intro q15 q35 13 q22 13 rfl rfl) q66 q23 _ q84
       (@Tropic.checked q15 q35 _ 13 rfl rfl) :); have q88 := (Tropic.Mag.joinOut _ _ _ _ (Tropic.Mag.joinOut _ _ _ _ q70 q85) q87 :); (Tropic.Mag.finish _ _ (Tropic.Mag.joinOut _ _ _ _ q88 q90) :)
     have q93 := Tropic.Op.impApp _ _ (@Scale.res_approx G q22) (Classical.byContradiction q92)
     have q94 := @Iff.mp _ (¬Tropic.Cmp q15 (Scale.v G) q16 q34) (@Iff.refl _) q93
     have q96 := Tropic.Lin.ofZero _ _ false q29 _ (@Tropic.Lin.rzNeg q15 q35 _ (@Tropic.Lin.radd q15 q35 q34 _ (Tropic.spot_intro q15 q35 16 q34 13 rfl rfl) q29 _ (Tropic.spot_intro q15 q35 12 q29 13 rfl rfl) q22 _
       (Tropic.spot_intro q15 q35 13 q22 13 rfl rfl) (@Tropic.Op.subRow q15 q22 q29)))
     have q98 := Tropic.spot_intro q15 q35 9 ((Scale.R.val (pearl G))⁻¹) 13 rfl rfl
     have q104 := @Tray.share_pos G κ C (room (Samples T) pos) (tray z)
     have q106 := fun (q103 : Tropic.Good q15 false false q31) => @Iff.mp (@LT.lt (NSA.Obj.El (fixed ℝ)) _ (@Scale.R.val G 0) q31) (¬Tropic.Good q15 true true q31) (Tropic.Op.ltNot q15 q19 q31) (Iff.mp (@RTrop.lt G 0 q10) q104)
       (Tropic.Step.of_zero q15 q31 true q103)
     have q107 := Tropic.Step.inv_good q15 q27 ((Scale.R.val (pearl G))⁻¹) rfl false false
     have q113 := Tropic.Mag.ofUnit _ _ q18 _ q43
     have q114 := Tropic.Mag.ofUnit _ _ q18 _ (Tropic.Mag.negUnit _ _ _ q43)
     have q118 := fun (q116 : Tropic.Good q15 false false q30) => Tropic.Step.cost_pos _ _ (Tropic.Step.of_zero _ _ true q116)
     have q125 := @Iff.mp _ (¬Tropic.Cmp q15 q49 q12 q16) (@Iff.refl _) (@And.right _ _ (@Q_large _))
     have q126 := Tropic.checked q15 q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7)) (Tropic.Pack.spot (Nat.pow 13 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 9)) (Tropic.Pack.spot (Nat.pow 13 10)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 7))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))))) 13 rfl rfl
     have q130 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q35 13 q22 13 rfl rfl) _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) (@And.left _ _ (@QS_cmp _)) q83 (Tropic.Mag.rootMark q15 q18)
     have q147 := Tropic.Mag.ofUnit _ _ (Scale.v G) _ (Tropic.Mag.negUnit _ _ _ q43)
     have q148 := Tropic.Mag.scaleLB _ _ (Scale.v G) _ _ (Tropic.spot_intro q15 q35 8 q30 13 rfl rfl)
     have q160 := Tropic.Mag.strong _ _ (Scale.v G) _ _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) _ _ (Tropic.spot_intro q15 q35 2 q12 13 rfl rfl) q47 q23
     have q162 := Tropic.checked q15 q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))))) 13 rfl rfl
     have q164 := fun (q1 : ¬Much (peak G) q11 q10) => have q101 := (fun (q100 : ¬Grow (peak G) q10 q11) => q1 (@Iff.mpr _ _ (@Iff.refl _) q100) :); have q102 := (@Iff.mp _ (Tropic.Cmp q15 q29 q31 q32) (@RTrop.grow G (peak G) q10 q11)
       (Classical.byContradiction q101) :); have q110 := (fun (q99 : Tropic.Good q15 false false q27) => have q108 := (Tropic.Step.prod_left q15 ((Scale.R.val (pearl G))⁻¹) q31 q32 (@Eq.refl (Hy ℝ) q32) (Iff.mpr q107 q99) :);
       (Tropic.Step.cmp_link q15 q29 q31 q32 q102 q106 q108 :) :); have q111 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q15 q35 7 q27 13 rfl rfl) _ _ q98 rfl q110 :); have q112 := (Tropic.Mag.ofUnit _ _ q18 _
       (Tropic.Mag.negUnit _ _ _ q111) :); have q151 := (fun (q65 : Tropic.Promo q15 true q12 q27) => have q122 := (Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q15 q35 2 q12 13 rfl rfl) _ _ (Tropic.spot_intro q15 q35 7 q27 13 rfl rfl)
       (Tropic.Step.promo_cmp _ _ _ _ q65) (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.rootMark q15 q49) :); have q128 := (fun (q115 : Tropic.Cmp q15 q49 q30 q16) => have q119 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q15 q35 8 q30 13 rfl rfl) _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) q115 q118 (Tropic.Mag.rootMark q15 q49) :); have q120 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q15 q35 8 q30 13 rfl rfl) _
       (Tropic.Mag.plus _ _ _ _ q72 _ q119) (@Tropic.checked q15 q35 _ 13 rfl rfl) :); have q121 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q35 10 q31 13 rfl rfl) _ _
       (Tropic.spot_intro q15 q35 11 q32 13 rfl rfl) q102 q106 q120 :); have q123 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q35 q49 _ (@Tropic.Mag.ofMul q15 q35 _ _ q98 q31 _ (Tropic.spot_intro q15 q35 10 q31 13 rfl rfl) q32 _
       (Tropic.spot_intro q15 q35 11 q32 13 rfl rfl) (@Eq.refl (Hy ℝ) q32) (@Tropic.Step.cmp_link q15 q29 q31 q32 q102 q106))) _ (Tropic.Mag.plus _ _ _ _ q121 _ q122) :); have q124 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.plus q15 q35 q49 _
       (@Tropic.Mag.ofUnit q15 q35 q49 _ q43) _ (@Tropic.Mag.ofUnit q15 q35 q49 _ (Tropic.Mag.negUnit _ _ _ q111))) _ q123 :); have q127 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) _ _
       (Tropic.spot_intro q15 q35 2 q12 13 rfl rfl) q125 q23 _ q124 q126 :); (Tropic.Mag.finish _ _ q127 :) :); have q129 := (Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q15 q35 8 q30 13 rfl rfl) _ _
       (Tropic.spot_intro q15 q35 12 q29 13 rfl rfl) (Tropic.Step.cost_ub _ _ q128) q118 (Tropic.Mag.twoMark q15 q18) :); have q131 := (Tropic.Step.cmp_link _ q49 _ _ (Tropic.Step.cost_ub _ _ q128) q118 :);
       have q136 := (Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q15 q35 2 q12 13 rfl rfl) _ _ (Tropic.spot_intro q15 q35 7 q27 13 rfl rfl) (Tropic.Step.promo_cmp _ _ _ _ q65) (Tropic.Step.cmp_z _ _ _ _ q47)
       (Tropic.Mag.twoMark q15 q18) :); have q140 := (fun (q97 : Tropic.Cmp q15 q49 q29 q22) => have q132 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q35 12 q29 13 rfl rfl) _ _
       (Tropic.spot_intro q15 q35 13 q22 13 rfl rfl) q97 q131 (Tropic.Mag.twoMark q15 q18) :); have q133 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q114 _ q129) _ (Tropic.Mag.plus _ _ _ _ q130 _ q132) :);
       have q134 := (Tropic.Mag.forceMark _ _ _ _ _ (Tropic.spot_intro q15 q35 8 q30 13 rfl rfl) _ q133 (@Tropic.checked q15 q35 _ 13 rfl rfl) :); have q135 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q15 q35 10 q31 13 rfl rfl) _ _
       (Tropic.spot_intro q15 q35 11 q32 13 rfl rfl) q102 q106 q134 :); have q137 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.ofUnit q15 q35 q18 _ (@Tropic.Mag.ofMul q15 q35 _ _ q98 q31 _ (@Tropic.spot_intro q15 q35 10 q31 13 rfl rfl) q32 _
       (@Tropic.spot_intro q15 q35 11 q32 13 (@Eq.refl (Hy ℝ) q32) rfl) (@Eq.refl (Hy ℝ) q32) (@Tropic.Step.cmp_link q15 q29 q31 q32 q102 q106))) _ (Tropic.Mag.plus _ _ _ _ q135 _ q136) :); have q138 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q113 _ q112) _ q137 :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) _ _ (Tropic.spot_intro q15 q35 2 q12 13 rfl rfl) q47 q23 _ q138 q126 :);
       (Tropic.Mag.finish _ _ q139 :) :); have q141 := (Tropic.Lin.ofSmall _ _ false _ true _ _ (Tropic.spot_intro q15 q35 13 q22 13 rfl rfl) q140 :); have q145 := (fun (q95 : ¬Tropic.Cmp q15 q49 q29 q34) =>
       have q142 := (Tropic.Lin.ofSmall _ _ false _ false _ _ (Tropic.spot_intro q15 q35 16 q34 13 rfl rfl) q95 :); have q143 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 13))) q141 (Tropic.Pack.spot
       (Nat.pow 13 16)) q142 :); (Tropic.Lin.finish q15 q35 false q29 true (Tropic.Pack.spot (Nat.pow 13 12)) (Tropic.spot_intro q15 q35 12 q29 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 13 16)) (Tropic.Pack.spot (Nat.pow 13 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 13))) (Tropic.Pack.spot
       (Nat.pow 13 16)))) (Tropic.Lin.plus _ _ _ _ _ q96 _ q143) 0 (@Tropic.checked q15 q35 _ 13 rfl rfl) q131 :) :); have q146 := (Tropic.Step.cmp_link _ _ _ _ (Classical.byContradiction q145) q131 :); have q149 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q147 _ q148) _ (@Tropic.Mag.plus q15 q35 _ _ (@Tropic.Mag.weak q15 q35 _ q49 q30 _ (Tropic.spot_intro q15 q35 8 q30 13 rfl rfl) q29 _ (Tropic.spot_intro q15 q35 12 q29 13 rfl rfl)
       (Tropic.Step.cost_ub _ _ q128) q118 (@Tropic.Mag.twoMark q15 _)) _ (@Tropic.Mag.weak q15 q35 _ q49 q29 _ (Tropic.spot_intro q15 q35 12 q29 13 rfl rfl) q34 _ (Tropic.spot_intro q15 q35 16 q34 13 rfl rfl)
       (Classical.byContradiction q145) q131 (@Tropic.Mag.twoMark q15 _))) :); have q150 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q35 16 q34 13 rfl rfl) _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) q94 q146 _ q149
       (@Tropic.checked q15 q35 _ 13 rfl rfl) :); (Tropic.Mag.finish _ _ q150 :) :); have q152 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q35 7 q27 13 rfl rfl) q151 :); have q157 := (fun
       (q64 : ¬Tropic.Promo q15 true q12 q28) => have q153 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q15 q35 0 q28 13 rfl rfl) q64 :); have q154 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 13 7))) q152 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))) q153 :); have q155 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q15 q35 _ q12 _ (@Tropic.Lin.radd q15 q35 q28 _
       (@Tropic.spot_intro q15 q35 0 q28 13 rfl rfl) q27 _ (@Tropic.spot_intro q15 q35 7 q27 13 rfl rfl) q12 _ (Tropic.spot_intro q15 q35 2 q12 13 rfl rfl) (@Tropic.Op.subRow q15 q12 q27))) _ q154 :);
       (Tropic.Lin.finish q15 q35 true q12 true (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.spot_intro q15 q35 2 q12 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 0)) (Tropic.Pack.spot
       (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 0))))) q155 0
       (@Tropic.checked q15 q35 _ 13 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q15 q19 q12) (@And.left _ _ (@Q_large _))) :) :); have q158 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q157) :);
       have q159 := (Tropic.Step.cmp_link _ q49 _ _ q158 (Tropic.Step.cmp_z _ _ _ _ q47) :); have q161 := (Tropic.Mag.weak _ _ _ q49 _ _ (Tropic.spot_intro q15 q35 2 q12 13 rfl rfl) _ _ (Tropic.spot_intro q15 q35 0 q28 13 rfl rfl) q158
       (Tropic.Step.cmp_z _ _ _ _ q47) (Tropic.Mag.twoMark q15 (Scale.v G)) :); have q163 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q15 q35 0 q28 13 rfl rfl) _ _ (Tropic.spot_intro q15 q35 1 q16 13 rfl rfl) q63 q159 _
       (Tropic.Mag.plus _ _ _ _ q160 _ q161) q162 :); (Tropic.Mag.finish _ _ q163 :)
     exact Classical.byContradiction q164)
  · exact ⟨by rw [add_comm z.tray.hi.dim]; exact z.low_mix, fun A => by
      intro; rw [add_comm]; exact z.high_mix A⟩
