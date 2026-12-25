-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.EllipticRank.Ambient.Radio.DepthChart
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Box

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits Square

open Gate Gems FQ NSA Growth HX ScaleSeq
open scoped Performance
set_option synthInstance.maxSize 4096
attribute [local implicit_reducible] HX.Knobs.prod HX.Knobs.pi

namespace Run
variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook] [z.Starry]
    {p : HPrime} (hp : z.cfg.Has p)
include hp

lemma clears_exact {x} (hx : z.Size x) {j : ℕˢ} (hj : j ≤ z.cfg.countMaster p)
    (l : x ≤ z.cfg.fare p j) :
    z.base.red₂ p (z.axis x) ⊓ z.raft (z.cfg.crates (p := p) j) = ⊥ := by
  have low : z.cfg.sea ≤ (z.cfg.crates j : z.cfg.soil p) := by
    rw [← z.cfg.wall_8]; exact z.cfg.sea_wall hj le_rfl
  refine bot_unique ?_
  intro o i h
  obtain ⟨m,n⟩ := Zone.mem_inf.mp h
  rw [z.sonar_raft hp (z.aboard_fleet p hx m) low] at n
  obtain ⟨a,ha,rfl⟩ := (z.sail_iso p hx).lift m
  have b : z.rangeLog x + 2 ≤ z.n * z.cfg.fare p j := by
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
     rename_i qi1 _
     let q2 : (Hy ℝ) := hnatCast (Playhouse.n z.toPlayhouse)
     let q3 := Playhouse.fold z.toPlayhouse
     let q4 := q2 * q3
     have q5 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q6 := q2 * x - q4 + 2
     have q7 := @Nat.le_of_ble_eq_true (Nat.succ 300000000) 400000000 rfl
     have q8 := @instIsStrictOrderedRingHy _ _ _ Real.instIsStrictOrderedRing
     let q9 : Tropic.Kit := { K := NSA.Obj.El (fixed ℝ), field := instFieldHy, order := instLinearOrderHy, strict := q8 }
     let q10 := Tropic.Step.one q9
     have q11 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 300000000) (Q 400000000) q10) (@Iff.refl _) (Q_gap q7)
     have q12 := Tropic.Step.cmp_link q9 (Scale.v (Playhouse.high z.toPlayhouse).h) (Q 400000000) q10 (@And.right _ _ (@QS_cmp _)) (Tropic.Step.cmp_z _ _ _ _ q11)
     let q13 := Ej 75
     let q14 := Q 510000000
     let q15 := Tropic.Op.sub q9 (Ej 0) q13
     let q16 := Playhouse.fader z.toPlayhouse
     let q17 := q16⁻¹
     let q18 := q17 ^ 10
     let q19 := Q 1000000000
     let q20 : (Tropic.Basis q9) := { base := 93, env := Tropic.fork q9 14 (Tropic.fork q9 6 (Tropic.fork q9 2 (Tropic.fork q9 0 (fun h => q10) (Tropic.fork q9 1 (fun h => q13) fun h => Tropic.Step.cost q9 (Ej 55))) (Tropic.fork q9 4
                                        (Tropic.fork q9 3 (fun h => Ej 55) fun h => q14) (Tropic.fork q9 5 (fun h => q15) fun h => Ej 0))) (Tropic.fork q9 10 (Tropic.fork q9 8 (Tropic.fork q9 7 (fun h => Tropic.Op.sub q9 (Ej 0) q14)
                                        fun h => Tropic.Op.sub q9 q16 q13) (Tropic.fork q9 9 (fun h => q16) fun h => Tropic.Op.sub q9 q3 q18)) (Tropic.fork q9 12 (Tropic.fork q9 11 (fun h => q18) fun h => q3) (Tropic.fork q9 13 (fun h =>
                                        q2 * x - q4) fun h => q4)))) (Tropic.fork q9 22 (Tropic.fork q9 18 (Tropic.fork q9 16 (Tropic.fork q9 15 (fun h => q2 * x) fun h => 2) (Tropic.fork q9 17 (fun h => q6) fun h => Tropic.Op.sub q9 q6
       (q2 * x))) (Tropic.fork q9 20 (Tropic.fork q9 19 (fun h => Tropic.Op.sub q9 q2 q19) fun h => q19) (Tropic.fork q9 21 (fun h => q2) fun h => q17))) (Tropic.fork q9 26 (Tropic.fork q9 24 (Tropic.fork q9 23 (fun h =>
       Tropic.Step.cost q9 q13) fun h => Q 510000001) (Tropic.fork q9 25 (fun h => Tropic.Step.cost q9 (Q 510000001)) fun h => Q 700000000)) (Tropic.fork q9 28 (Tropic.fork q9 27 (fun h => Tropic.Step.cost q9 (Q 700000000)) fun h =>
       Tropic.Step.cost q9 (Ej 50)) (Tropic.fork q9 29 (fun h => Ej 50) fun h => Tropic.Op.sub q9 (Ej 0) (Ej 50))))) }
     have q21 := Tropic.Mag.ofOne _ _ _ (Tropic.spot_intro q9 q20 0 q10 93 rfl rfl)
     have q22 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q20 2 _ 93 rfl rfl) (Tropic.Mag.rootMark q9 (Ej 55))
     have q23 := Tropic.Mag.ofUnit q9 q20 (Ej 55) (Tropic.Pack.spot (Nat.pow 93 0)) q21
     have q24 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 50) 55 rfl)
     have q25 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 50) (Ej 55) q10) (@Iff.refl _) q24
     let q26 := Tropic.Step.two q9
     have q27 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q9 q20 3 (Ej 55) 93 rfl rfl) _ _ (@Tropic.spot_intro q9 q20 2 _ 93 rfl rfl) (Tropic.Step.cost_lb q9 (Ej 55)) (Tropic.Step.cmp_z _ _ _ _ q25) (Tropic.Mag.twoMark q9 (Ej 55))
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q20 _ (@Tropic.Lin.radd q9 q20 q15 _ (@Tropic.spot_intro q9 q20 5 q15 93 rfl rfl) q13 _ (Tropic.spot_intro q9 q20 1 q13 93 rfl rfl) _ _
       (@Tropic.spot_intro q9 q20 6 _ 93 rfl rfl) (@Tropic.Op.subRow q9 _ q13))) _ (@Tropic.Lin.radd q9 q20 _ _ (@Tropic.spot_intro q9 q20 7 _ 93 rfl rfl) q14 _ (Tropic.spot_intro q9 q20 4 q14 93 rfl rfl) _ _
       (@Tropic.spot_intro q9 q20 6 _ 93 rfl rfl) (@Tropic.Op.subRow q9 _ q14))
     have q31 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 55) 75 rfl)
     have q32 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 55) q13 q10) (@Iff.refl _) q31
     have q34 := @Iff.mp _ (¬Tropic.Cmp q9 (Scale.v (Playhouse.high z.toPlayhouse).sharp) q2 (hnatCast (Playhouse.high z.toPlayhouse).T ^ 4) :) (@Iff.refl _) (@And.right _ _ (@Settings.bounds _))
     have q36 := Tropic.Lin.ofZero _ _ true q18 _ (@Tropic.Lin.rzNeg q9 q20 _ (@Tropic.Lin.radd q9 q20 _ _ (@Tropic.spot_intro q9 q20 10 _ 93 rfl rfl) q18 _ (Tropic.spot_intro q9 q20 11 q18 93 rfl rfl) q3 _
       (Tropic.spot_intro q9 q20 12 q3 93 rfl rfl) (@Tropic.Op.subRow q9 q3 q18)))
     have q38 := And.left (@And.right _ _ (@And.right _ _ (@Playhouse.weather _ qi1)))
     have q39 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 q3 q18)) (Tropic.Op.eqSub q9 q3 q18) q38
     have q40 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro q9 q20 10 _ 93 rfl rfl) (Tropic.Step.of_zero _ _ false q39)
     have q44 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro q9 q20 5 q15 93 rfl rfl) _ _ (Tropic.spot_intro q9 q20 1 q13 93 rfl rfl) _ _ (Tropic.spot_intro q9 q20 6 (Ej 0) 93 rfl rfl) (Tropic.Op.subRow q9 (Ej 0) q13)
     have q45 := Tropic.Lin.rzPlus _ _ _ q44 _ (@Tropic.Lin.rzNeg q9 q20 _ (@Tropic.Lin.radd q9 q20 _ _ (@Tropic.spot_intro q9 q20 7 _ 93 rfl rfl) q14 _ (Tropic.spot_intro q9 q20 4 q14 93 rfl rfl) _ _ (Tropic.spot_intro q9 q20 6
       (Ej 0) 93 rfl rfl) (@Tropic.Op.subRow q9 _ q14)))
     have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q20 _ (@Tropic.Lin.radd q9 q20 _ _ (@Tropic.spot_intro q9 q20 8 _ 93 rfl rfl) q13 _ (Tropic.spot_intro q9 q20 1 q13 93 rfl rfl) q16 _
       (@Tropic.spot_intro q9 q20 9 q16 93 rfl rfl) (@Tropic.Op.subRow q9 q16 q13))) _ q45
     have q49 := Tropic.Step.of_zero _ _ false (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q16 q13) (@And.left _ _ (@Playhouse.weather _ qi1)))
     have q50 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q9 q20 8 _ 93 rfl rfl) q49
     let q52 := Tropic.Step.zero q9
     have q54 := fun (q51 : ¬Tropic.Good q9 true false q14) => @Iff.mp (0 < q14) (¬Tropic.Good q9 true true q14) (Tropic.Op.ltNot q9 q52 q14) (@And.left _ _ (@Q_large _)) (Tropic.Step.sign_cover _ _ q51)
     have q55 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro q9 q20 4 q14 93 rfl rfl) (Classical.byContradiction q54)
     have q56 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 (Ej 0) q14)) (Tropic.Op.eqSub q9 (Ej 0) q14) (And.left (And.right (Ej_trigger 50)))
     have q57 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro q9 q20 7 _ 93 rfl rfl) (Tropic.Step.of_zero _ _ false q56)
     have q58 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 93 4)) q55 (Tropic.Pack.spot (Nat.pow 93 7)) q57
     have q59 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 93 8)) q50 _ q58
     let q76 := Tropic.Mag.join q9 (Tropic.Mag.join q9 (Q 700000000) q13) (Q 510000001)
     have q85 := Tropic.Mag.rightMark _ _ _ _ (@Tropic.Mag.leftMark q9 q76 _ _ (@Tropic.Mag.rootMark q9 q76))
     have q86 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q20 23 _ 93 rfl rfl) q85
     have q92 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q20 _ (@Tropic.Lin.radd q9 q20 _ _ (@Tropic.spot_intro q9 q20 13 _ 93 rfl rfl) q4 _ (Tropic.spot_intro q9 q20 14 q4 93 rfl rfl) _ _ (@Tropic.spot_intro q9 q20 15 _ 93 rfl rfl)
       (@Tropic.Op.subRow q9 _ q4))) _ (@Tropic.Lin.rzNeg q9 q20 _ (@Tropic.Lin.rscale q9 q20 _ _ (@Tropic.spot_intro q9 q20 16 _ 93 rfl rfl) q10 _ (Tropic.spot_intro q9 q20 0 q10 93 rfl rfl) 1 2 (@Tropic.Op.castRow q9 2)))
     have q93 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd q9 q20 _ _ (@Tropic.spot_intro q9 q20 13 _ 93 rfl rfl) _ _ (@Tropic.spot_intro q9 q20 16 _ 93 rfl rfl) q6 _ (@Tropic.spot_intro q9 q20 17 q6 93 rfl rfl) rfl) _
       (@Tropic.Lin.rzNeg q9 q20 _ (@Tropic.Lin.radd q9 q20 _ _ (@Tropic.spot_intro q9 q20 18 _ 93 rfl rfl) _ _ (@Tropic.spot_intro q9 q20 15 _ 93 rfl rfl) q6 _ (@Tropic.spot_intro q9 q20 17 q6 93 rfl rfl) (@Tropic.Op.subRow q9 q6 _)))
     have q94 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q92 _ q93)
     have q105 := fun (q103 : ¬Tropic.Good q9 true false q2) => @Iff.mp (@GT.gt (Hy ℝ) _ (hnatCast (Playhouse.high z.toPlayhouse).n) 0) (¬Tropic.Good q9 true true q2) (Tropic.Op.ltNot q9 q52 q2) (@And.left _ _ (@Settings.on_n _))
       (Tropic.Step.sign_cover _ _ q103)
     have q116 := Tropic.Lin.ofZero _ _ true q19 _ (@Tropic.Lin.rzNeg q9 q20 _ (@Tropic.Lin.radd q9 q20 _ _ (@Tropic.spot_intro q9 q20 19 _ 93 rfl rfl) q19 _ (Tropic.spot_intro q9 q20 20 q19 93 rfl rfl) q2 _
       (Tropic.spot_intro q9 q20 21 q2 93 rfl rfl) (@Tropic.Op.subRow q9 q2 q19)))
     have q118 := @Iff.mp _ (Tropic.Good q9 false false (Tropic.Op.sub q9 q2 q19)) (Tropic.Op.eqSub q9 q2 q19) (@And.left _ _ (@And.right _ _ (@Playhouse.facts _)))
     have q119 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro q9 q20 19 _ 93 rfl rfl) (Tropic.Step.of_zero _ _ false q118)
     have q122 := fun (q115 : ¬Tropic.Cmp q9 q26 q19 q2) => have q117 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q20 21 q2 93 rfl rfl) q115 :); have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 93 21))) q117 (Tropic.Pack.spot (Nat.pow 93 19)) q119 :); (Tropic.Lin.finish q9 q20 true q19 true (Tropic.Pack.spot (Nat.pow 93 20)) (Tropic.spot_intro q9 q20 20 q19 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 19)) (Tropic.Pack.spot (Nat.pow 93 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 21)))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 21))) (Tropic.Pack.spot (Nat.pow 93 19)))) (Tropic.Lin.plus _ _ _ _ _ q116 _ q120) 0
                                                                             (@Tropic.checked q9 q20 _ 93 rfl rfl) (@Iff.mp _ _ (@Tropic.Op.ltNot q9 q52 q19) (@And.left _ _ (@Q_large _))) :)
     have q123 := @Nat.le_of_ble_eq_true (Nat.succ 700000000) 1000000000 rfl
     have q124 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 700000000) q19 q10) (@Iff.refl _) (Q_gap q123)
     have q125 := Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q20 20 q19 93 rfl rfl) _ _ (Tropic.spot_intro q9 q20 21 q2 93 rfl rfl) (Classical.byContradiction q122) (Tropic.Step.cmp_z _ _ _ _ q124) (Tropic.Mag.twoMark q9 q76)
     have q128 := Tropic.Step.of_zero _ _ true (@Iff.mp _ _ (@Tropic.Op.eqSub q9 q16 q13) (@And.left _ _ (@Playhouse.weather _ qi1)))
     have q129 := Tropic.Lin.ofGood _ _ _ q16 _ _ _ (@Tropic.spot_intro q9 q20 8 _ 93 rfl rfl) q128
     have q138 := Tropic.checked q9 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 21)) (Tropic.Pack.spot (Nat.pow 93 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 14))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 9))
       (Tropic.Pack.spot (Nat.pow 93 22))) 10)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 22)) 10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 11))))) (Tropic.Pack.times
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 23))) 10))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 23)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1)))) 10)
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 14))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 20)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 1)) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 93 9)))) 10)))))) 93 rfl rfl
     have q140 := Tropic.spot_intro q9 q20 24 (Q 510000001) 93 rfl rfl
     have q141 := @Iff.mp _ (¬Tropic.Cmp q9 q13 (Q 510000001) q10) (@Iff.refl _) (@And.right _ _ (@And.right _ _ (@Ej_trigger _)))
     have q142 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q20 25 _ 93 rfl rfl) (@Tropic.Mag.rightMark q9 q76 _ _ (@Tropic.Mag.rootMark q9 q76))
     have q143 := @Nat.le_of_ble_eq_true (Nat.succ 510000000) 510000001 rfl
     have q144 := @Iff.mp _ (¬Tropic.Cmp q9 q14 (Q 510000001) q10) (@Iff.refl _) (Q_gap q143)
     have q145 := Tropic.Mag.weak _ _ _ q26 _ _ q140 _ _ (@Tropic.spot_intro q9 q20 25 _ 93 rfl rfl) (Tropic.Step.cost_lb q9 (Q 510000001)) (Tropic.Step.cmp_z _ _ _ _ q144) (Tropic.Mag.twoMark q9 q76)
     have q146 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q76 _ q21) _ (Tropic.Mag.plus _ _ _ _ q142 _ q145)
     have q147 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q20 0 q10 93 rfl rfl) _ _ q140 q141 q12 _ q146 (@Tropic.checked q9 q20 _ 93 rfl rfl)
     have q148 := Tropic.spot_intro q9 q20 26 (Q 700000000) 93 rfl rfl
     have q149 := Tropic.Mag.leftMark _ _ _ _ (@Tropic.Mag.leftMark q9 q76 _ _ (@Tropic.Mag.rootMark q9 q76))
     have q150 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q20 27 _ 93 rfl rfl) q149
     have q151 := @Nat.le_of_ble_eq_true (Nat.succ 510000001) 700000000 rfl
     have q152 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 510000001) (Q 700000000) q10) (@Iff.refl _) (Q_gap q151)
     have q153 := Tropic.Mag.weak _ _ _ q26 _ _ q148 _ _ (@Tropic.spot_intro q9 q20 27 _ 93 rfl rfl) (Tropic.Step.cost_lb q9 (Q 700000000)) (Tropic.Step.cmp_z _ _ _ _ q152) (Tropic.Mag.twoMark q9 q76)
     have q154 := Tropic.Mag.plus _ _ _ _ (Tropic.Mag.ofUnit _ _ q76 _ q21) _ (Tropic.Mag.plus _ _ _ _ q150 _ q153)
     have q155 := Tropic.checked q9 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 26)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0)) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 27))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 26))))))) 93 rfl rfl
     have q156 := Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q20 0 q10 93 rfl rfl) _ _ q148 q152 q12 _ q154 q155
     have q164 := Tropic.spot_intro q9 q20 7 (Tropic.Op.sub q9 (Ej 0) q14) 93 rfl rfl
     have q165 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ q164 (Tropic.Step.of_zero _ _ true q56)
     have q168 := @Iff.mp _ (Tropic.Good q9 true true q15) (Tropic.Op.leSub q9 (Ej 0) q13) (@And.left _ _ (@Ej_trigger _))
     have q169 := Tropic.Lin.ofGood _ _ _ q14 _ _ _ (Tropic.spot_intro q9 q20 5 q15 93 rfl rfl) q168
     have q170 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 5))) q169 (Tropic.Pack.spot (Nat.pow 93 7)) (@Tropic.Lin.ofGood q9 q20 _ q14 _ _ _ q164 (Tropic.Step.of_zero _ _ false q56))
     have q174 := fun (q167 : ¬Tropic.Promo q9 true q14 q13) => have q171 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q20 1 q13 93 rfl rfl) q167 :); have q172 := (Tropic.Lin.plus _ _ _ _ _
       (@Tropic.Lin.ofZero q9 q20 _ q14 _ q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1))) q171 :);
       (Tropic.Lin.finish q9 q20 true q14 true (Tropic.Pack.spot (Nat.pow 93 4)) (Tropic.spot_intro q9 q20 4 q14 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 93 5)) (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 7)) (Tropic.Pack.spot (Nat.pow 93 4)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6)))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 5))) (Tropic.Pack.spot (Nat.pow 93 7))))
          (Tropic.Lin.plus _ _ _ _ _ q172 _ q170) 0 (@Tropic.checked q9 q20 _ 93 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q52 q14) (@And.left _ _ (@Q_large _))) :)
     have q175 := Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q174)
     have q180 := Tropic.Mag.marked _ _ _ _ _ (@Tropic.spot_intro q9 q20 28 _ 93 rfl rfl) (Tropic.Mag.rootMark q9 (Ej 50))
     have q181 := Tropic.Mag.ofUnit _ _ (Ej 50) _ q21
     have q182 := Ej_gap (@Nat.le_of_ble_eq_true (Nat.succ 0) 50 rfl)
     have q183 := @Iff.mp _ (¬Tropic.Cmp q9 (Ej 0) (Ej 50) q10) (@Iff.refl _) q182
     have q184 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q9 q20 29 (Ej 50) 93 rfl rfl) _ _ (@Tropic.spot_intro q9 q20 28 _ 93 rfl rfl) (Tropic.Step.cost_lb q9 (Ej 50)) (Tropic.Step.cmp_z _ _ _ _ q183) (Tropic.Mag.twoMark q9
       (Ej 50))
     have q186 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg q9 q20 _ (@Tropic.Lin.radd q9 q20 _ _ q164 q14 _ (Tropic.spot_intro q9 q20 4 q14 93 rfl rfl) _ _ (Tropic.spot_intro q9 q20 6 (Ej 0) 93 rfl rfl) (@Tropic.Op.subRow q9 _ q14))) _
       (@Tropic.Lin.radd q9 q20 _ _ (@Tropic.spot_intro q9 q20 30 _ 93 rfl rfl) _ _ (Tropic.spot_intro q9 q20 29 (Ej 50) 93 rfl rfl) _ _ (Tropic.spot_intro q9 q20 6 (Ej 0) 93 rfl rfl) (@Tropic.Op.subRow q9 _ _))
     have q187 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q14 _ q186) (Tropic.Pack.spot (Nat.pow 93 7)) (@Tropic.Lin.ofGood q9 q20 _ q14 _ _ _ q164 (Tropic.Step.of_zero _ _ false q56))
     have q189 := Tropic.spot_intro q9 q20 30 (Tropic.Op.sub q9 (Ej 0) (Ej 50)) 93 rfl rfl
     have q190 := @Iff.mp _ (Tropic.Good q9 true true (Tropic.Op.sub q9 (Ej 0) (Ej 50))) (Tropic.Op.leSub q9 (Ej 0) (Ej 50)) (@And.left _ _ (Ej_trigger 50))
     have q193 := fun (q185 : ¬Tropic.Promo q9 true q14 (Ej 50)) => have q188 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q20 29 (Ej 50) 93 rfl rfl) q185 :); have q191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 93 29))) q188 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 30))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q189 q190) :);
       (Tropic.Lin.finish q9 q20 true q14 true (Tropic.Pack.spot (Nat.pow 93 4)) (Tropic.spot_intro q9 q20 4 q14 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 93 7)) (Tropic.Pack.spot (Nat.pow 93 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 30)) (Tropic.Pack.spot (Nat.pow 93 29)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6))))) (Tropic.Pack.spot (Nat.pow 93 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 30)))))
          (Tropic.Lin.plus _ _ _ _ _ q187 _ q191) 0 (@Tropic.checked q9 q20 _ 93 rfl rfl) (@Iff.mp _ _ (Tropic.Op.ltNot q9 q52 q14) (@And.left _ _ (@Q_large _))) :)
     have q194 := Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q193)
     have q195 := @Nat.le_of_ble_eq_true (Nat.succ 400000000) 510000000 rfl
     have q196 := @Iff.mp _ (¬Tropic.Cmp q9 (Q 400000000) q14 q10) (@Iff.refl _) (Q_gap q195)
     have q197 := Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q9 q20 4 q14 93 rfl rfl) _ _ (Tropic.spot_intro q9 q20 29 (Ej 50) 93 rfl rfl) q194 (Tropic.Step.cmp_z _ _ _ _ q196) (Tropic.Mag.twoMark q9 (Ej 50))
     have q202 := fun (q179 : Tropic.Cmp q9 q26 (Ej 55) q14) => have q198 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q20 3 (Ej 55) 93 rfl rfl) _ _ (Tropic.spot_intro q9 q20 4 q14 93 rfl rfl) q179 (Tropic.Step.cmp_z _ _ _ _ q25)
       (Tropic.Mag.twoMark q9 (Ej 50)) :); have q199 := (Tropic.Mag.plus _ _ _ _ q184 _ (Tropic.Mag.plus _ _ _ _ q197 _ q198) :); have q200 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q181 _ q180) _ q199 :);
       have q201 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q20 0 q10 93 rfl rfl) _ _ (Tropic.spot_intro q9 q20 3 (Ej 55) 93 rfl rfl) q25 q12 _ q200 (@Tropic.checked q9 q20 _ 93 rfl rfl) :); (Tropic.Mag.finish _ _ q201 :)
     have q203 := Tropic.Mag.strong _ _ (Ej 55) _ _ _ (Tropic.spot_intro q9 q20 4 q14 93 rfl rfl) _ _ (Tropic.spot_intro q9 q20 3 (Ej 55) 93 rfl rfl) q202 (Tropic.Step.cmp_z _ _ _ _ q196)
     have q206 := Tropic.checked q9 q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 0)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 0))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 93 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 4)))))))) 93 rfl rfl
     have q208 := fun (q1 : ¬q6 ≤ q2 * x) => have q99 := (fun (q97 : ¬Tropic.Good q9 true false (Tropic.Op.sub q9 q6 (q2 * x))) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub q9 q6 _) (@Tropic.Step.sign_cover q9 _ q97)) :);
       have q100 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro q9 q20 18 _ 93 rfl rfl) (Classical.byContradiction q99) :); have q158 := (fun (q33 : ¬Tropic.Good q9 false false q15) => have q62 := (fun
       (q60 : Tropic.Good q9 true false q15) => have q61 := (Tropic.Step.sign_zero _ _ q60 (@Iff.mp _ _ (@Tropic.Op.leSub q9 _ q13) (@And.left _ _ (@Ej_trigger _))) :); (q33 q61 :) :); have q64 := (fun
       (q43 : ¬Tropic.Promo q9 true q15 q16) => have q47 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _ (Tropic.spot_intro q9 q20 9 q16 93 rfl rfl) q43 :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q46)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 9))) q47 :); (Tropic.Lin.finish q9 q20 true q15 false (Tropic.Pack.spot (Nat.pow 93 5)) (Tropic.spot_intro q9 q20 5 q15 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 8)) (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 93 5)) (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 7)) (Tropic.Pack.spot
       (Nat.pow 93 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 8)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 4))
       (Tropic.Pack.spot (Nat.pow 93 7))))) (Tropic.Lin.plus _ _ _ _ _ q48 _ q59) 0 (@Tropic.checked q9 q20 _ 93 rfl rfl) q62 :) :); have q65 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q64) :); have q67 := (fun
       (q42 : Tropic.Good q9 true true q18) => have q66 := (Iff.mp (Tropic.Step.inv_good q9 q16 q17 rfl false false) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q17 q18 9 rfl) (@Tropic.Step.sign_zero q9 q18
       (@Tropic.Step.pow_even q9 q17 q18 5 rfl) q42)) :); (Tropic.Step.cmp_link _ q26 _ _ q65 q33 q66 :) :); have q69 := (fun (q35 : ¬Tropic.Promo q9 true q18 q3) => have q37 := (Tropic.Lin.ofNotPromo _ _ _ _ _ _
       (Tropic.spot_intro q9 q20 12 q3 93 rfl rfl) q35 :); have q41 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 12))) q37 (Tropic.Pack.spot (Nat.pow 93 10)) q40 :); (Tropic.Lin.finish q9 q20 true q18 true
       (Tropic.Pack.spot (Nat.pow 93 11)) (Tropic.spot_intro q9 q20 11 q18 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 10)) (Tropic.Pack.spot (Nat.pow 93 11)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 12))) (Tropic.Pack.spot (Nat.pow 93 10)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q41) 0
       (@Tropic.checked q9 q20 _ 93 rfl rfl) q67 :) :); have q70 := (Tropic.Step.promo_cmp _ _ _ _ (Classical.byContradiction q69) :); have q73 := (fun (q71 : Tropic.Good q9 false false q18) => Tropic.Step.cmp_link _ q26 _ _ q65 q33
       (@Iff.mp _ _ (Tropic.Step.inv_good q9 q16 q17 rfl false false) (@Iff.mp _ _ (@Tropic.Step.pow_zero_link q9 q17 q18 9 rfl) q71)) :); have q74 := (Tropic.Step.prod_nz q9 q2 q3 q4 rfl (Tropic.Step.cmp_z _ _ _ _ q34)
       (Tropic.Step.cmp_link _ q26 _ _ q70 q73) :); have q75 := (Tropic.Mag.ofMul _ _ _ _ (Tropic.spot_intro q9 q20 21 q2 93 rfl rfl) _ _ (Tropic.spot_intro q9 q20 12 q3 93 rfl rfl) _ _
       (Tropic.spot_intro q9 q20 14 q4 93 rfl rfl) rfl q74 :); have q77 := (Tropic.Mag.ofUnit _ _ q76 _ (Tropic.Mag.negUnit _ _ _ q75) :); have q78 := (Tropic.Mag.ofInv _ _ _ _ (Tropic.spot_intro q9 q20 9 q16 93 rfl rfl) _ _
       (Tropic.spot_intro q9 q20 22 q17 93 rfl rfl) rfl (Tropic.Step.cmp_link _ q26 _ _ q65 q33) :); have q79 := (Tropic.Mag.times _ _ _ _ (Tropic.Mag.ofUnit _ _ q76 _ q78) 10 :); have q82 := (fun (q80 : Tropic.Good q9 false false q17) =>
       Tropic.Step.cmp_link _ q26 _ _ q65 q33 (@Iff.mp _ _ (Tropic.Step.inv_good q9 q16 q17 rfl false false) q80) :); have q83 := (Tropic.Mag.ofPow _ _ _ _ (Tropic.spot_intro q9 q20 22 q17 93 rfl rfl) _ _
       (Tropic.spot_intro q9 q20 11 q18 93 rfl rfl) _ rfl q82 :); have q84 := (Tropic.Mag.ofUnit _ _ q76 _ (Tropic.Mag.negUnit _ _ _ q83) :); have q87 := (Tropic.Mag.plus _ _ _ _ q84 _ (Tropic.Mag.times _ _ _ _ q86 10) :);
       have q88 := (Tropic.Mag.plus _ _ _ _ (Tropic.Mag.plus _ _ _ _ q77 _ q79) _ q87 :); have q89 := (Tropic.Mag.weak _ _ _ q26 _ _ (Tropic.spot_intro q9 q20 11 q18 93 rfl rfl) _ _ (Tropic.spot_intro q9 q20 12 q3 93 rfl rfl) q70 q73
       (Tropic.Mag.twoMark q9 q76) :); have q90 := (Tropic.Mag.plus _ _ _ _ (@Tropic.Mag.times q9 q20 q76 _ (@Tropic.Mag.weak q9 q20 q76 q26 q13 _ (Tropic.spot_intro q9 q20 1 q13 93 rfl rfl) _ _ (@Tropic.spot_intro q9 q20 23 _ 93 rfl rfl)
       (@Tropic.Step.cost_lb q9 q13) (Tropic.Step.cmp_z _ _ _ _ q32) (@Tropic.Mag.twoMark q9 q76)) 10) _ q89 :); have q108 := (fun (q106 : ¬Tropic.Good q9 true false q3) => Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q69)
       (Tropic.Step.sign_cover _ _ q106) :); have q109 := (Tropic.Step.prod_sign q9 q2 q3 q4 rfl false false (Classical.byContradiction q105) (Classical.byContradiction q108) :); have q111 := (fun (q102 : Tropic.Good q9 true true q4) =>
       Tropic.Step.prod_nz q9 q2 q3 q4 rfl (Tropic.Step.cmp_z _ _ _ _ q34) (Tropic.Step.cmp_link _ q26 _ _ q70 q73) (Tropic.Step.sign_zero _ _ q109 q102) :); have q113 := (fun (q91 : ¬Tropic.Cmp q9 q26 q4 q10) =>
       have q95 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q20 0 q10 93 rfl rfl) q91 :); have q96 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 0))) q95 2 :);
       have q101 := (Tropic.Lin.plus _ _ _ _ _ q96 (Tropic.Pack.spot (Nat.pow 93 18)) q100 :); (Tropic.Lin.finish q9 q20 true q4 true (Tropic.Pack.spot (Nat.pow 93 14)) (Tropic.spot_intro q9 q20 14 q4 93 rfl rfl) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 13)) (Tropic.Pack.spot (Nat.pow 93 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 15)))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 16)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 93 0)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 93 13)) (Tropic.Pack.spot (Nat.pow 93 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 18)) (Tropic.Pack.spot
       (Nat.pow 93 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 17))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 0))) 2) (Tropic.Pack.spot (Nat.pow 93 18))))
       (Tropic.Lin.plus _ _ _ _ _ q94 _ q101) 0 (@Tropic.checked q9 q20 _ 93 rfl rfl) q111 :) :); have q114 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q20 14 q4 93 rfl rfl) _ _ (Tropic.spot_intro q9 q20 0 q10 93 rfl rfl)
       (Classical.byContradiction q113) q74 (Tropic.Mag.twoMark q9 q76) :); have q132 := (Tropic.Step.promo_sign _ _ _ _ (Classical.byContradiction q64) :); have q134 := (fun (q126 : ¬Tropic.Cmp q9 q26 q16 q13) =>
       have q127 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q20 1 q13 93 rfl rfl) q126 :); have q130 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1))) q127 (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 93 8))) q129 :); have q131 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero q9 q20 _ q16 _ (@Tropic.Lin.radd q9 q20 _ _ (@Tropic.spot_intro q9 q20 8 _ 93 rfl rfl) q13 _
       (Tropic.spot_intro q9 q20 1 q13 93 rfl rfl) q16 _ (Tropic.spot_intro q9 q20 9 q16 93 rfl rfl) (@Tropic.Op.subRow q9 q16 q13))) _ q130 :); (Tropic.Lin.finish q9 q20 true q16 true (Tropic.Pack.spot (Nat.pow 93 9))
       (Tropic.spot_intro q9 q20 9 q16 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 8)) (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 9))))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 8))))) q131 0 (@Tropic.checked q9 q20 _ 93 rfl rfl) q132 :) :); have q135 := (Tropic.Mag.weak _ _ _ _ _ _
       (Tropic.spot_intro q9 q20 9 q16 93 rfl rfl) _ _ (Tropic.spot_intro q9 q20 1 q13 93 rfl rfl) (Classical.byContradiction q134) (Tropic.Step.cmp_link _ q26 _ _ q65 q33) (Tropic.Mag.twoMark q9 q76) :);
       have q136 := (Tropic.Mag.plus _ _ _ _ q125 _ (Tropic.Mag.times _ _ _ _ q135 10) :); have q137 := (Tropic.Mag.plus _ _ _ _ q90 _ (Tropic.Mag.plus _ _ _ _ q114 _ q136) :); have q139 := (Tropic.Mag.forceOut _ _ _ _ _ _
       (Tropic.spot_intro q9 q20 0 q10 93 rfl rfl) _ _ (Tropic.spot_intro q9 q20 20 q19 93 rfl rfl) q124 q12 _ (Tropic.Mag.plus _ _ _ _ q88 _ q137) q138 :); have q157 := (Tropic.Mag.joinOut _ _ _ _
       (Tropic.Mag.joinOut _ _ _ _ q139 q147) q156 :); (Tropic.Mag.finish _ _ q157 :) :); have q160 := (fun (q30 : Tropic.Cmp q9 q26 q13 q15) => Tropic.Step.cmp_link _ _ _ _ q30 (Tropic.Step.cmp_z _ _ _ _ q32)
       (Classical.byContradiction q158) :); have q161 := (Tropic.Lin.ofSmall _ _ true _ false _ _ (Tropic.spot_intro q9 q20 5 q15 93 rfl rfl) q160 :); have q162 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q29)
       (Tropic.Pack.spot (Nat.pow 93 5)) q161 :); have q177 := (fun (q28 : ¬Tropic.Cmp q9 q26 q13 q14) => have q163 := (Tropic.Lin.ofSmall _ _ true _ true _ _ (Tropic.spot_intro q9 q20 4 q14 93 rfl rfl) q28 :);
       have q166 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 4))) q163 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 7))) q165 :); (Tropic.Lin.finish q9 q20 true q13 true (Tropic.Pack.spot (Nat.pow 93 1))
       (Tropic.spot_intro q9 q20 1 q13 93 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 5)) (Tropic.Pack.spot (Nat.pow 93 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 93 7)) (Tropic.Pack.spot (Nat.pow 93 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 6))))) (Tropic.Pack.spot
       (Nat.pow 93 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 93 7))))) (Tropic.Lin.plus _ _ _ _ _ q162 _ q166) 0
       (@Tropic.checked q9 q20 _ 93 rfl rfl) q175 :) :); have q178 := (Tropic.Mag.weak _ _ _ _ _ _ (Tropic.spot_intro q9 q20 1 q13 93 rfl rfl) _ _ (Tropic.spot_intro q9 q20 4 q14 93 rfl rfl) (Classical.byContradiction q177)
       (Tropic.Step.cmp_z _ _ _ _ q32) (Tropic.Mag.twoMark q9 (Ej 55)) :); have q204 := (Tropic.Mag.plus _ _ _ _ q27 _ (Tropic.Mag.plus _ _ _ _ q178 _ q203) :); have q205 := (Tropic.Mag.plus _ _ _ _
       (Tropic.Mag.plus _ _ _ _ q23 _ q22) _ q204 :); have q207 := (Tropic.Mag.forceOut _ _ _ _ _ _ (Tropic.spot_intro q9 q20 0 q10 93 rfl rfl) _ _ (Tropic.spot_intro q9 q20 1 q13 93 rfl rfl) q32 q12 _ q205 q206 :);
       (Tropic.Mag.finish _ _ q207 :)
     exact Classical.byContradiction q208)
  rw [← z.sonar_sail hp hx ha low,
    z.lock_digit hp (z.cued_sail hx) (z.focus_sail hx) hj b,
    Zone.mem_bot] at n
  simp [n]

lemma clears {x} (hx : z.Size x) {j : ℕˢ} (hj : j ≤ z.cfg.countMaster p)
    (l : x ≤ₐ[z.G.v] z.cfg.fare p j) :
    z.base.red₂ p (z.axis x) ⊓ z.raft (z.cfg.crates (p := p) j) = ⊥ := by
  rcases le_total x (z.cfg.fare p j) with h|h
  · exact z.clears_exact hp hx hj h
  have s : z.Size (z.cfg.fare p j) := ⟨z.cfg.fare_nonneg p j,h.trans hx.2⟩
  exact bot_unique ((inf_le_inf
    (z.base.Q.red_mono p (z.widen hx s l)) le_rfl).trans
      (z.clears_exact hp s hj le_rfl).le)

end Run

end OAI.NumberTheory.EllipticRank.Casting
