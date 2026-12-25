-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.Metric.Chord
public import OAI.NumberTheory.ShaAV.PV.Product

/-! # Chord on Segre products -/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV.PV

variable (X Y : PV) (w : World)

/-- Align y's vector with x's, up to the chordal distance. -/
lemma exists_align (x y : X) :
    ∃ c : ℂ, w.v c * X.size w y ≤ X.size w x ∧
      w.sup (X.coord x - c • X.coord y) ≤ X.chord w x y * X.size w x := by
  obtain ⟨i, hi⟩ := X.exists_peak w y
  let c := X.coord x i / X.coord y i
  refine ⟨c, by unfold c; (set_option backward.isDefEq.respectTransparency false in
                           let q2 := DFunLike.coe (World.v w) (X.coord x i / X.coord y i)
                           let q3 := size X w y
                           let q4 := size X w x
                           let q5 : ℝ := Tropic.Op.mul Mist.kit q2 q3
                           let q6 := Real.log q5
                           let q7 : ℝ := Tropic.Op.sub Mist.kit q6 (Real.log q4)
                           let q8 := DFunLike.coe (World.v w) (X.coord y i)
                           let q9 := DFunLike.coe (World.v w) (X.coord x i)
                           let q10 : ℝ := Tropic.Op.div Mist.kit q9 q8
                           have q11 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                                       Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                       (Real.log q2) (Real.log q3)) q6) fun h => q6) (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8
                             (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log (Tropic.Op.inv Mist.kit q8)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Step.zero Mist.kit) fun h => Real.log q9)) (Tropic.fork Mist.kit 12
                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit q8))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                             (Tropic.Op.inv Mist.kit q8))) (Real.log q10)) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 0 (Real.log q2) 31 rfl rfl
                           have q12 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                                       Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                       (Real.log q2) (Real.log q3)) q6) fun h => q6) (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8
                             (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log (Tropic.Op.inv Mist.kit q8)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Step.zero Mist.kit) fun h => Real.log q9)) (Tropic.fork Mist.kit 12
                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit q8))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                             (Tropic.Op.inv Mist.kit q8))) (Real.log q10)) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 1 (Real.log q3) 31 rfl rfl
                           have q13 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                                       Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                       (Real.log q2) (Real.log q3)) q6) fun h => q6) (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8
                             (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log (Tropic.Op.inv Mist.kit q8)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Step.zero Mist.kit) fun h => Real.log q9)) (Tropic.fork Mist.kit 12
                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit q8))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                             (Tropic.Op.inv Mist.kit q8))) (Real.log q10)) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 2 (Tropic.Op.add Mist.kit (Real.log q2)
                             (Real.log q3)) 31 rfl rfl
                           have q14 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))
                           have q15 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                                       Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                       (Real.log q2) (Real.log q3)) q6) fun h => q6) (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8
                             (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log (Tropic.Op.inv Mist.kit q8)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Step.zero Mist.kit) fun h => Real.log q9)) (Tropic.fork Mist.kit 12
                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit q8))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                             (Tropic.Op.inv Mist.kit q8))) (Real.log q10)) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                             (Real.log q2) (Real.log q3)) q6) 31 rfl rfl
                           have q16 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                                       Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                       (Real.log q2) (Real.log q3)) q6) fun h => q6) (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8
                             (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log (Tropic.Op.inv Mist.kit q8)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Step.zero Mist.kit) fun h => Real.log q9)) (Tropic.fork Mist.kit 12
                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit q8))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                             (Tropic.Op.inv Mist.kit q8))) (Real.log q10)) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 4 q6 31 rfl rfl
                           have q17 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q6
                           have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q13 q17)
                           have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q14) _ q18
                           have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 q7 31 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 31 rfl rfl) _ _ q16 (Tropic.Op.subRow Mist.kit q6 (Real.log q4))
                           have q21 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ _ 7 _ 31 rfl rfl) _ _ q12 (Mist.Rule.eq_log _ _ (Peak.eq hi))
                           have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q20) _ q21
                           have q23 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                                       Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                       (Real.log q2) (Real.log q3)) q6) fun h => q6) (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8
                             (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log (Tropic.Op.inv Mist.kit q8)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Step.zero Mist.kit) fun h => Real.log q9)) (Tropic.fork Mist.kit 12
                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit q8))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                             (Tropic.Op.inv Mist.kit q8))) (Real.log q10)) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 8 (Real.log
                             (Tropic.Op.inv Mist.kit q8)) 31 rfl rfl
                           have q24 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                                       Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                       (Real.log q2) (Real.log q3)) q6) fun h => q6) (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8
                             (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log (Tropic.Op.inv Mist.kit q8)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Step.zero Mist.kit) fun h => Real.log q9)) (Tropic.fork Mist.kit 12
                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit q8))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                             (Tropic.Op.inv Mist.kit q8))) (Real.log q10)) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 7 (Real.log q8) 31 rfl rfl
                           have q25 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                                       Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                       (Real.log q2) (Real.log q3)) q6) fun h => q6) (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8
                             (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log (Tropic.Op.inv Mist.kit q8)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Step.zero Mist.kit) fun h => Real.log q9)) (Tropic.fork Mist.kit 12
                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit q8))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                             (Tropic.Op.inv Mist.kit q8))) (Real.log q10)) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 9 (Tropic.Step.zero Mist.kit) 31 rfl rfl
                           have q26 := Tropic.Lin.radd _ _ _ _ q23 _ _ q24 _ _ q25 (Mist.Rule.log_inv q8)
                           have q27 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 10 _ 31 rfl rfl) _ _ q23 _ _ (@Tropic.spot_intro _ _ 11 _ 31 rfl rfl) rfl
                           have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q26) _ q27
                           have q29 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ _ _ _ q11 _ _ (@Tropic.spot_intro _ _ 13 _ 31 rfl rfl) (@Mist.Rule.eq_log q2 q10 (@Mist.Abs.div _ _ _ _ _)))
                           have q30 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log q4)
                           have q31 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                                       Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                       (Real.log q2) (Real.log q3)) q6) fun h => q6) (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8
                             (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log (Tropic.Op.inv Mist.kit q8)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Step.zero Mist.kit) fun h => Real.log q9)) (Tropic.fork Mist.kit 12
                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit q8))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                             (Tropic.Op.inv Mist.kit q8))) (Real.log q10)) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 14 (Tropic.Op.sub Mist.kit (Real.log q9)
                             (Real.log q4)) 31 rfl rfl
                           have q32 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                                       Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                       (Real.log q2) (Real.log q3)) q6) fun h => q6) (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8
                             (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log (Tropic.Op.inv Mist.kit q8)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Step.zero Mist.kit) fun h => Real.log q9)) (Tropic.fork Mist.kit 12
                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit q8))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                             (Tropic.Op.inv Mist.kit q8))) (Real.log q10)) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 6 (Real.log q4) 31 rfl rfl
                           have q33 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                                       Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                       (Real.log q2) (Real.log q3)) q6) fun h => q6) (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8
                             (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log (Tropic.Op.inv Mist.kit q8)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Step.zero Mist.kit) fun h => Real.log q9)) (Tropic.fork Mist.kit 12
                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit q8))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                             (Tropic.Op.inv Mist.kit q8))) (Real.log q10)) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 10 (Real.log q9) 31 rfl rfl
                           have q34 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.radd _ _ _ _ q31 _ _ q32 _ _ q33 q30)
                           have q35 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 12 _ 31 rfl rfl) _ _ (@Tropic.spot_intro _ _ 13 _ 31 rfl rfl) _ _
                             (@Tropic.spot_intro _ _ 11 _ 31 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q34
                           have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q22) _ (Tropic.Lin.rzPlus _ _ _ q28 _ q35)
                           have q37 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                           have q38 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q36) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q25 q37)
                           have q44 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q4)) (Tropic.Op.leSub Mist.kit q9 q4) (@And.left _ _ (@le_size' X w x i))
                           have q45 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord x i)
                           have q47 := fun (q43 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q9 q4 true q44 q43 (And.left q45)
                           have q48 := @Iff.mp (Tropic.Good Mist.kit true false q8) (Tropic.Good Mist.kit true false q3) (Mist.Rule.eq_sign _ _ false (Peak.eq hi)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                           have q53 := @Mist.Abs.div ℂ Complex.instField (World.v w) (X.coord x i) (X.coord y i)
                           have q54 := Tropic.Step.inv_good Mist.kit q8 (Tropic.Op.inv Mist.kit q8) rfl true false
                           have q55 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord y i)
                           have q56 := Tropic.Step.prod_sign Mist.kit q9 (Tropic.Op.inv Mist.kit q8) q10 (Tropic.Op.divRow Mist.kit q9 q8) false false (And.left q45) (Iff.mpr q54 (And.left q55))
                           have q57 := @Iff.mpr (Tropic.Good Mist.kit true false q2) (Tropic.Good Mist.kit true false q10) (Mist.Rule.eq_sign _ _ false q53) q56
                           have q70 := Tropic.Step.inv_good Mist.kit q8 (Tropic.Op.inv Mist.kit q8) rfl true true
                           have q78 := Tropic.spot_intro Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                                       Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                                                       (Real.log q2) (Real.log q3)) q6) fun h => q6) (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8
                             (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log (Tropic.Op.inv Mist.kit q8)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Step.zero Mist.kit) fun h => Real.log q9)) (Tropic.fork Mist.kit 12
                             (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit q8))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log
                             (Tropic.Op.inv Mist.kit q8))) (Real.log q10)) (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 12 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                             (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit q8))) (Real.log q10)) 31 rfl rfl
                           have q95 := fun (q1 : ¬q2 * q3 ≤ q4) => have q42 := (fun (q40 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q4)) => have q41 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                             (Tropic.Op.sub Mist.kit q5 q4)) (Tropic.Op.leSub Mist.kit q5 q4) q40 :); (q1 q41 :) :); have q51 := (fun (q39 : Tropic.Good Mist.kit false false q2) => have q49 := (Tropic.Step.prod_sign _ _ _ q5
                             (@Eq.refl ℝ q5) _ _ (Tropic.Step.of_zero Mist.kit q2 true q39) q48 :); (Mist.Rule.bridge_pn q5 q4 false q42 (Classical.byContradiction q47) q49 :) :); have q60 := (fun
                             (q52 : Tropic.Good Mist.kit false false q3) => have q58 := (Tropic.Step.prod_sign _ _ _ q5 rfl _ _ q57 (Tropic.Step.of_zero Mist.kit q3 true q52) :); (Mist.Rule.bridge_pn q5 q4 false q42
                             (Classical.byContradiction q47) q58 :) :); have q61 := (Tropic.Step.prod_nz Mist.kit q2 q3 q5 rfl q51 q60 :); have q62 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                             (Real.log q2) (Real.log q3)) q6) false (Mist.Rule.log_mul _ _ _ rfl q61) :); have q68 := (fun (q63 : Tropic.Good Mist.kit false false q9) => have q64 := (Tropic.Step.prod_sign _ _ _ q10
                             (Tropic.Op.divRow Mist.kit q9 q8) _ _ (Tropic.Step.of_zero Mist.kit q9 true q63) (Iff.mpr q54 (And.left q55)) :); have q65 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10)
                             (Mist.Rule.eq_sign _ _ true q53) q64 :); have q66 := (Tropic.Step.prod_sign _ _ _ q5 (@Eq.refl ℝ q5) _ _ q65 q48 :); (Mist.Rule.bridge_pn q5 q4 false q42 (Classical.byContradiction q47) q66 :) :);
                             have q74 := (fun (q69 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit q8)) => have q71 := (@Iff.mp (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q3) (Mist.Rule.eq_sign _ _ true
                             (Peak.eq hi)) (Iff.mp q70 (Tropic.Step.of_zero _ _ true q69)) :); have q72 := (Tropic.Step.prod_sign _ _ _ q5 (@Eq.refl ℝ q5) _ _ q57 q71 :); (Mist.Rule.bridge_pn q5 q4 false q42
                             (Classical.byContradiction q47) q72 :) :); have q75 := (Tropic.Step.prod_nz Mist.kit q9 (Tropic.Op.inv Mist.kit q8) q10 (Tropic.Op.divRow Mist.kit q9 q8) q68 q74 :); have q76 := (Mist.Rule.log_mul _ _ _
                             (Tropic.Op.divRow Mist.kit q9 q8) q75 :); have q77 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit q8)))
                             (Real.log q10)) false q76 :); have q84 := (fun (q79 : Tropic.Good Mist.kit true true q9) => have q80 := (Tropic.Step.prod_sign _ _ _ q10 (Tropic.Op.divRow Mist.kit q9 q8) _ _ q79 (Iff.mpr q54 (And.left q55)) :);
                             have q81 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q53) q80 :); have q82 := (Tropic.Step.prod_sign _ _ _ q5 (@Eq.refl ℝ q5) _ _ q81 q48 :);
                             (Mist.Rule.bridge_pn q5 q4 false q42 (Classical.byContradiction q47) q82 :) :); have q85 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q31 (Mist.Rule.bridge_lr q9 q4 false q44 q84) :);
                             have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q78 q77) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) q85 :);
                             have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q15 q62) _ q86 :); have q93 := (fun (q88 : Tropic.Good Mist.kit true true q4) =>
                             have q89 := (Tropic.Step.prod_sign Mist.kit q9 (Tropic.Op.inv Mist.kit q8) q10 (Tropic.Op.divRow Mist.kit q9 q8) true false (Mist.Rule.bridge_nn q9 q4 true q44 q88) (Iff.mpr q54 (And.left q55)) :);
                             have q90 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q53) q89 :); have q91 := (Tropic.Step.prod_sign _ _ _ q5 (@Eq.refl ℝ q5) _ _ q90 q48 :);
                             (Mist.Rule.bridge_pn q5 q4 false q42 (Classical.byContradiction q47) q91 :) :);
                             (Tropic.Lin.finish Mist.kit ({ base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h =>
                                                              Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2)
                                                              (Real.log q3)) q6) fun h => q6) (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
                                Real.log q8) fun h => Real.log (Tropic.Op.inv Mist.kit q8)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Step.zero Mist.kit) fun h => Real.log q9)) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h =>
                                Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit q8))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log (Tropic.Op.inv Mist.kit q8))) (Real.log q10))
                                (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) true q7 true (Tropic.Pack.spot (Nat.pow 31 5)) (@Tropic.spot_intro _ _ 5 _ 31 rfl rfl)
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1)))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 31 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap
                                (Tropic.Pack.spot (Nat.pow 31 10)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12))
                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))))) (Tropic.Lin.plus _ _ _ _ _ q38 _ q87) 0 (@Tropic.checked _ _ _ 31 rfl rfl) (Mist.Rule.bridge_s q5 q4 false q42 q93) :)
                           exact Classical.byContradiction q95), ?_⟩
  have e : X.coord y i • (X.coord x - c • X.coord y) =
      X.coord y i • X.coord x - X.coord x i • X.coord y := by
    rw [smul_sub, smul_smul, show X.coord y i * c = X.coord x i from
      mul_div_cancel₀ _ hi.ne]
  have h := w.sup_sub_le_wedge (X.coord x) (X.coord y) i
  rw [← e] at h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := World.sup w (X.coord x - c • X.coord y)
   let q3 : ℝ := Tropic.Op.mul Mist.kit (chord X w x y) (size X w x)
   let q4 := Real.log q3
   let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) q4
   let q6 := World.sup w (X.coord y i • (X.coord x - c • X.coord y))
   let q7 := World.wedge w (X.coord x) (X.coord y)
   let q8 := DFunLike.coe (World.v w) (X.coord y i)
   let q9 : ℝ := Tropic.Op.mul Mist.kit q8 q2
   let q10 : ℝ := Tropic.Op.mul Mist.kit q3 (size X w y)
   have q11 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => q4) fun h => Real.log q2)) (Tropic.fork Mist.kit 4
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Real.log q8)))
                                               (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log (size X w y)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q2)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q2)) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit q4 (Real.log (size X w y)))
     (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log (size X w y))) (Real.log q10)) fun h => Real.log q10))) }) 0 q5 29 rfl rfl
   have q12 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => q4) fun h => Real.log q2)) (Tropic.fork Mist.kit 4
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Real.log q8)))
                                               (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log (size X w y)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q2)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q2)) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit q4 (Real.log (size X w y)))
     (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log (size X w y))) (Real.log q10)) fun h => Real.log q10))) }) 1 q4 29 rfl rfl
   have q13 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => q4) fun h => Real.log q2)) (Tropic.fork Mist.kit 4
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Real.log q8)))
                                               (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log (size X w y)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q2)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q2)) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit q4 (Real.log (size X w y)))
     (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log (size X w y))) (Real.log q10)) fun h => Real.log q10))) }) 2 (Real.log q2) 29 rfl rfl
   have q14 := Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 (Tropic.Op.subRow Mist.kit (Real.log q2) q4)
   have q15 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => q4) fun h => Real.log q2)) (Tropic.fork Mist.kit 4
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Real.log q8)))
                                               (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log (size X w y)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q2)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q2)) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit q4 (Real.log (size X w y)))
     (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log (size X w y))) (Real.log q10)) fun h => Real.log q10))) }) 3 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q7)) 29 rfl rfl
   have q16 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => q4) fun h => Real.log q2)) (Tropic.fork Mist.kit 4
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Real.log q8)))
                                               (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log (size X w y)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q2)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q2)) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit q4 (Real.log (size X w y)))
     (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log (size X w y))) (Real.log q10)) fun h => Real.log q10))) }) 4 (Real.log q7) 29 rfl rfl
   have q17 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => q4) fun h => Real.log q2)) (Tropic.fork Mist.kit 4
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Real.log q8)))
                                               (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log (size X w y)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q2)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q2)) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit q4 (Real.log (size X w y)))
     (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log (size X w y))) (Real.log q10)) fun h => Real.log q10))) }) 5 (Real.log q6) 29 rfl rfl
   have q18 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q7)
   have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q18)
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 7 _ 29 rfl rfl) (@Mist.Rule.eq_log q8 _ (@Peak.eq X w y i hi))) _ (@Tropic.Lin.rzNeg _ _ _
     (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 29 rfl rfl) _ _ q13 _ _ (@Tropic.spot_intro _ _ 8 _ 29 rfl rfl) rfl))
   have q21 := @World.sup_smul w _ (@Finite.of_fintype X.ι X.fin) (X.coord y i) (X.coord x - c • X.coord y)
   have q22 := Tropic.Lin.req _ _ _ _ q17 _ _ (@Tropic.spot_intro _ _ 10 _ 29 rfl rfl) (Mist.Rule.eq_log _ _ q21)
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 10 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 8 _ 29 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ q22
   have q24 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ _ _ _ q16 _ _ (@Tropic.spot_intro _ _ 13 _ 29 rfl rfl) (@Mist.Rule.eq_log q7 q10 (@wedge_coord X w x y)))
   have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 12 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 13 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 11 _ 29 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q24
   have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ q4 _ q12 _ _ (@Tropic.spot_intro _ _ 7 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 11 _ 29 rfl rfl) rfl) _ q25
   have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20) _ (Tropic.Lin.rzPlus _ _ _ q23 _ q26)
   have q30 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) (size X w y)
   have q31 := @Iff.mp (1 ≤ size X w y) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) (size X w y))) q30 (one_le_size X w y)
   have q34 := fun (q29 : Tropic.Good Mist.kit false false q8) => have q32 := (@Iff.mp (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true (size X w y)) (Mist.Rule.eq_sign _ _ true (Peak.eq hi))
     (Tropic.Step.of_zero Mist.kit q8 true q29) :); have q33 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) (size X w y) true q31 q32 :); (Tropic.Step.pos_one _ q33 :)
   have q41 := fun (q39 : ¬Tropic.Good Mist.kit true false (size X w x)) => have q40 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) (size X w x) true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) (@one_le_size X w x))
     (Tropic.Step.sign_cover _ _ q39) :); (Tropic.Step.pos_one _ q40 :)
   have q42 := Tropic.Step.prod_sign Mist.kit (chord X w x y) (size X w x) q3 (@Eq.refl ℝ q3) false false (chord_nonneg X w x y) (Classical.byContradiction q41)
   have q45 := @Iff.mp (Tropic.Good Mist.kit true false q6) (Tropic.Good Mist.kit true false q9) (Mist.Rule.eq_sign _ _ false q21) (@World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) _)
   have q49 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q7)) (Tropic.Op.leSub Mist.kit q6 q7) h
   have q52 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => q4) fun h => Real.log q2)) (Tropic.fork Mist.kit 4
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Real.log q8)))
                                               (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log (size X w y)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q2)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q2)) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit q4 (Real.log (size X w y)))
     (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log (size X w y))) (Real.log q10)) fun h => Real.log q10))) }) 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q2))
     (Real.log q9)) 29 rfl rfl
   have q61 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => q4) fun h => Real.log q2)) (Tropic.fork Mist.kit 4
                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Real.log q8)))
                                               (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log (size X w y)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q2)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q2)) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit q4 (Real.log (size X w y)))
     (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log (size X w y))) (Real.log q10)) fun h => Real.log q10))) }) 12 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log (size X w y)))
     (Real.log q10)) 29 rfl rfl
   have q64 := @Iff.mp (Tropic.Good Mist.kit true false q8) (Tropic.Good Mist.kit true false (size X w y)) (Mist.Rule.eq_sign _ _ false (Peak.eq hi)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q71 := fun (q1 : ¬q2 ≤ chord X w x y * size X w x) => have q38 := (fun (q36 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) => have q37 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3))
     (Tropic.Op.leSub Mist.kit q2 q3) q36 :); (q1 q37 :) :); have q44 := (fun (q35 : Tropic.Good Mist.kit false false q2) => Mist.Rule.bridge_pn q2 q3 false q38 q42 (Tropic.Step.of_zero Mist.kit q2 true q35) :); have q48 := (fun
     (q28 : Tropic.Good Mist.kit true true q6) => have q46 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ _ true q21) q28 :); (Tropic.Step.prod_nz Mist.kit q8 q2 q9 rfl q34 q44
     (Tropic.Step.sign_zero _ _ q45 q46) :) :); have q50 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q15 (Mist.Rule.bridge_lr q6 q7 false q49 q48) :); have q51 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q27)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q50 :); have q53 := (Tropic.Step.prod_nz Mist.kit q8 q2 q9 rfl q34 q44 :); have q54 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8)
     (Real.log q2)) (Real.log q9)) true (Mist.Rule.log_mul _ _ _ rfl q53) :); have q59 := (fun (q55 : Tropic.Good Mist.kit false false q10) => have q56 := (@Iff.mpr (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true q10)
     (Mist.Rule.eq_sign _ _ true (wedge_coord X w x y)) (Tropic.Step.of_zero Mist.kit q10 true q55) :); have q57 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ _ true q21)
     (Mist.Rule.bridge_nn q6 q7 true q49 q56) :); (Tropic.Step.prod_nz Mist.kit q8 q2 q9 rfl q34 q44 (Tropic.Step.sign_zero _ _ q45 q57) :) :); have q60 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4
     (Real.log (size X w y))) (Real.log q10)) false (Mist.Rule.log_mul _ _ _ rfl q59) :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q52 q54) (Tropic.Pack.spot
     (Nat.pow 29 12)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q61 q60) :); have q69 := (fun (q63 : Tropic.Good Mist.kit true true q3) => have q65 := (Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q10) _ _ q63 q64 :); have q66 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true (wedge_coord X w x y)) q65 :); have q67 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q9)
     (Mist.Rule.eq_sign _ _ true q21) (Mist.Rule.bridge_nn q6 q7 true q49 q66) :); (Tropic.Step.prod_nz Mist.kit q8 q2 q9 rfl q34 q44 (Tropic.Step.sign_zero _ _ q45 q67) :) :);
     (Tropic.Lin.finish Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => q4) fun h => Real.log q2)) (Tropic.fork Mist.kit 4
                                      (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h => Real.log q6) fun h => Real.log q8))) (Tropic.fork Mist.kit 9
        (Tropic.fork Mist.kit 7 (fun h => Real.log (size X w y)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q2))
        (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit q4 (Real.log (size X w y))) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit
        (Tropic.Op.add Mist.kit q4 (Real.log (size X w y))) (Real.log q10)) fun h => Real.log q10))) }) true q5 true (Tropic.Pack.spot (Nat.pow 29 0)) (@Tropic.spot_intro _ _ 0 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 29 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Pack.spot (Nat.pow 29 7)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.spot (Nat.pow 29 12)))) (Tropic.Lin.plus _ _ _ _ _ q51 _ q62) 0 (@Tropic.checked _ _ _ 29 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q38 q69) :)
   exact Classical.byContradiction q71)

lemma size_prod (p : X × Y) :
    (X.prod Y).size w p = X.size w p.1 * Y.size w p.2 := by
  apply le_antisymm
  · refine w.sup_le (by (set_option backward.isDefEq.respectTransparency false in
                         let q2 := size X w p.1
                         let q3 := size Y w p.2
                         have q6 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q2
                         have q7 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q2)) q6 (one_le_size X w p.1)
                         have q9 := fun (q5 : ¬Tropic.Good Mist.kit true false q2) => have q8 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q2 true q7 (Tropic.Step.sign_cover _ _ q5) :); (Tropic.Step.pos_one _ q8 :)
                         have q12 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q3
                         have q13 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q3)) q12 (one_le_size Y w p.2)
                         have q16 := fun (q1 : ¬0 ≤ q2 * q3) => have q11 := (fun (q4 : Tropic.Good Mist.kit true false q3) => have q10 := (Tropic.Step.prod_sign _ _ _ (Tropic.Op.mul Mist.kit q2 q3) rfl _ _
                           (Classical.byContradiction q9) q4 :); (q1 q10 :) :); have q14 := (Mist.Rule.bridge_np (Tropic.Step.one Mist.kit) q3 true q13 q11 :); have q15 := (Tropic.Step.sign_cover Mist.kit (Tropic.Step.one Mist.kit) q14 :);
                           (Tropic.Step.pos_one _ q15 :)
                         exact Classical.byContradiction q16)) fun k => ?_
    obtain ⟨⟨i,j⟩, rfl⟩ := toLex.surjective k
    rw [X.prod_coord]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v w) (X.coord p.1 i * Y.coord p.2 j)
     let q3 := size X w p.1
     let q4 := size Y w p.2
     let q5 : ℝ := Tropic.Op.mul Mist.kit q3 q4
     let q6 := Real.log q5
     let q7 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) q6
     let q8 := DFunLike.coe (World.v w) (X.coord p.1 i)
     let q9 := DFunLike.coe (World.v w) (Y.coord p.2 j)
     let q10 : ℝ := Tropic.Op.mul Mist.kit q8 q9
     have q11 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) (Tropic.fork Mist.kit 8 (fun h => Real.log q9) fun h =>
       Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) fun h => Real.log q10)
       (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 0 (Real.log q3) 29 rfl rfl
     have q12 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) (Tropic.fork Mist.kit 8 (fun h => Real.log q9) fun h =>
       Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) fun h => Real.log q10)
       (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 1 (Real.log q4) 29 rfl rfl
     have q13 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) (Tropic.fork Mist.kit 8 (fun h => Real.log q9) fun h =>
       Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) fun h => Real.log q10)
       (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 2 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) 29 rfl rfl
     have q14 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4))
     have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q14)
     have q16 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) (Tropic.fork Mist.kit 8 (fun h => Real.log q9) fun h =>
       Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) fun h => Real.log q10)
       (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
       (Real.log q4)) q6) 29 rfl rfl
     have q17 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) (Tropic.fork Mist.kit 8 (fun h => Real.log q9) fun h =>
       Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) fun h => Real.log q10)
       (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 4 q6 29 rfl rfl
     have q18 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6
     have q19 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q13 q18)
     have q20 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) (Tropic.fork Mist.kit 8 (fun h => Real.log q9) fun h =>
       Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) fun h => Real.log q10)
       (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 5 q7 29 rfl rfl
     have q21 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) (Tropic.fork Mist.kit 8 (fun h => Real.log q9) fun h =>
       Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) fun h => Real.log q10)
       (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 6 (Real.log q2) 29 rfl rfl
     have q22 := Tropic.Lin.radd _ _ _ _ q20 _ _ q17 _ _ q21 (Tropic.Op.subRow Mist.kit (Real.log q2) q6)
     have q23 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) (Tropic.fork Mist.kit 8 (fun h => Real.log q9) fun h =>
       Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) fun h => Real.log q10)
       (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 7 (Real.log q8) 29 rfl rfl
     have q24 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) (Tropic.fork Mist.kit 8 (fun h => Real.log q9) fun h =>
       Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) fun h => Real.log q10)
       (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 8 (Real.log q9) 29 rfl rfl
     have q25 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) (Tropic.fork Mist.kit 8 (fun h => Real.log q9) fun h =>
       Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) fun h => Real.log q10)
       (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 9 (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) 29 rfl rfl
     have q26 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9))
     have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ (Tropic.Lin.radd _ _ _ _ q23 _ _ q24 _ _ q25 q26)
     have q28 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ _ _ _ q21 _ _ (@Tropic.spot_intro _ _ 11 _ 29 rfl rfl) (@Mist.Rule.eq_log q2 q10 (@Mist.Abs.mul _ _ _ _ _)))
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 10 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 11 _ 29 rfl rfl) _ _ q25 (@Tropic.Op.subRow _ _ _))) _ q28
     have q30 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) (Tropic.fork Mist.kit 8 (fun h => Real.log q9) fun h =>
       Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) fun h => Real.log q10)
       (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 12 (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3)) 29 rfl rfl
     have q31 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q3)
     have q32 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) (Tropic.fork Mist.kit 8 (fun h => Real.log q9) fun h =>
       Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) fun h => Real.log q10)
       (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 13 (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)) 29 rfl rfl
     have q33 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log q4)
     have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q30 _ _ q11 _ _ q23 q31) _ (Tropic.Lin.radd _ _ _ _ q32 _ _ q12 _ _ q24 q33)
     have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q27) _ (Tropic.Lin.rzPlus _ _ _ q29 _ q34)
     have q41 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q3)) (Tropic.Op.leSub Mist.kit q8 q3) (@And.left _ _ (@le_size' X w _ i))
     have q42 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord p.1 i)
     have q44 := fun (q40 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q8 q3 true q41 q40 (And.left q42)
     have q46 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q4)) (Tropic.Op.leSub Mist.kit q9 q4) (@And.left _ _ (@le_size' Y w _ j))
     have q47 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Y.coord p.2 j)
     have q49 := fun (q45 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q9 q4 true q46 q45 (And.left q47)
     have q50 := Tropic.Step.prod_sign _ _ _ q5 rfl _ _ (Classical.byContradiction q44) (Classical.byContradiction q49)
     have q51 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (X.coord p.1 i) (Y.coord p.2 j)
     have q74 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) (Tropic.fork Mist.kit 8 (fun h => Real.log q9) fun h =>
       Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) fun h => Real.log q10)
       (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 10 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9))
       (Real.log q10)) 29 rfl rfl
     have q91 := fun (q1 : ¬q2 ≤ q3 * q4) => have q39 := (fun (q37 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q5)) => have q38 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q5))
       (Tropic.Op.leSub Mist.kit q2 q5) q37 :); (q1 q38 :) :); have q55 := (fun (q36 : Tropic.Good Mist.kit false false q3) => have q52 := (Mist.Rule.bridge_nn q8 q3 true q41 (Tropic.Step.of_zero Mist.kit q3 true q36) :);
       have q53 := (Tropic.Step.prod_sign Mist.kit q8 q9 q10 rfl true false q52 (And.left q47) :); have q54 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q51) q53 :);
       (Mist.Rule.bridge_pn q2 q5 false q39 q50 q54 :) :); have q60 := (fun (q56 : Tropic.Good Mist.kit false false q4) => have q57 := (Mist.Rule.bridge_nn q9 q4 true q46 (Tropic.Step.of_zero Mist.kit q4 true q56) :);
       have q58 := (Tropic.Step.prod_sign Mist.kit q8 q9 q10 rfl false true (And.left q42) q57 :); have q59 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q51) q58 :);
       (Mist.Rule.bridge_pn q2 q5 false q39 q50 q59 :) :); have q61 := (Tropic.Step.prod_nz Mist.kit q3 q4 q5 rfl q55 q60 :); have q62 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
       (Real.log q4)) q6) true (Mist.Rule.log_mul _ _ _ rfl q61) :); have q63 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))
       (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q16 q62) :); have q67 := (fun (q64 : Tropic.Good Mist.kit false false q8) => have q65 := (Tropic.Step.prod_sign Mist.kit q8 q9 q10 (@Eq.refl ℝ q10) true false
       (Tropic.Step.of_zero Mist.kit q8 true q64) (And.left q47) :); have q66 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q51) q65 :);
       (Mist.Rule.bridge_pn q2 q5 false q39 q50 q66 :) :); have q71 := (fun (q68 : Tropic.Good Mist.kit false false q9) => have q69 := (Tropic.Step.prod_sign Mist.kit q8 q9 q10 (@Eq.refl ℝ q10) false true (And.left q42)
       (Tropic.Step.of_zero Mist.kit q9 true q68) :); have q70 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q51) q69 :);
       (Mist.Rule.bridge_pn q2 q5 false q39 q50 q70 :) :); have q72 := (Tropic.Step.prod_nz Mist.kit q8 q9 q10 rfl q67 q71 :); have q73 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8)
       (Real.log q9)) (Real.log q10)) false (Mist.Rule.log_mul _ _ _ rfl q72) :); have q78 := (fun (q75 : Tropic.Good Mist.kit true true q8) => have q76 := (Tropic.Step.prod_sign Mist.kit q8 q9 q10 (@Eq.refl ℝ q10) true false q75
       (And.left q47) :); have q77 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q51) q76 :); (Mist.Rule.bridge_pn q2 q5 false q39 q50 q77 :) :);
       have q79 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q30 (Mist.Rule.bridge_lr q8 q3 false q41 q78) :); have q83 := (fun (q80 : Tropic.Good Mist.kit true true q9) => have q81 := (Tropic.Step.prod_sign Mist.kit q8 q9 q10
       (@Eq.refl ℝ q10) false true (And.left q42) q80 :); have q82 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q51) q81 :);
       (Mist.Rule.bridge_pn q2 q5 false q39 q50 q82 :) :); have q84 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q32 (Mist.Rule.bridge_lr q9 q4 false q46 q83) :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 29 12))) q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) q84 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q74 q73) _ q85 :); have q89 := (fun
       (q87 : Tropic.Good Mist.kit true true q5) => Tropic.Step.prod_nz Mist.kit q3 q4 q5 rfl q55 q60 (Tropic.Step.sign_zero _ _ q50 q87) :);
       (Tropic.Lin.finish Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                        (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                        (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) (Tropic.fork Mist.kit 8 (fun h => Real.log q9) fun h =>
          Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) fun h => Real.log q10)
          (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) true q7 true (Tropic.Pack.spot (Nat.pow 29 5))
          (@Tropic.spot_intro _ _ 5 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
          (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 29 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8))))))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))))
          (Tropic.Lin.plus _ _ _ _ _ q63 _ q86) 0 (@Tropic.checked _ _ _ 29 rfl rfl) (Mist.Rule.bridge_s q2 q5 false q39 q89) :)
     exact Classical.byContradiction q91)
  · obtain ⟨i, hi⟩ := X.exists_peak w p.1
    obtain ⟨j, hj⟩ := Y.exists_peak w p.2
    have h := (X.prod Y).le_size w p (toLex (i,j))
    rwa [X.prod_coord, map_mul, hi.eq, hj.eq] at h

lemma chord_prod_le (p q : X × Y) :
    (X.prod Y).chord w p q ≤ w.loss 2 * max (X.chord w p.1 q.1) (Y.chord w p.2 q.2) := by
  rw [chord, size_prod, size_prod, div_le_iff₀ (by (set_option backward.isDefEq.respectTransparency false in
                                                    let qq2 := size X w p.1
                                                    let qq3 := size Y w p.2
                                                    let qq4 := size X w q.1
                                                    let qq5 := size Y w q.2
                                                    let qq8 : ℝ := Tropic.Step.one Mist.kit
                                                    have qq9 := @Iff.mp (1 ≤ qq4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq8 qq4)) (Tropic.Op.leSub Mist.kit qq8 qq4) (one_le_size X w q.1)
                                                    have qq11 := fun (qq7 : Tropic.Good Mist.kit false false qq4) => have qq10 := (Mist.Rule.bridge_nn qq8 qq4 true qq9 (Tropic.Step.of_zero Mist.kit qq4 true qq7) :);
                                                      (Tropic.Step.pos_one _ qq10 :)
                                                    let qq13 : ℝ := Tropic.Op.mul Mist.kit qq4 qq5
                                                    have qq15 := @Iff.mp (1 ≤ qq2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq8 qq2)) (Tropic.Op.leSub Mist.kit qq8 qq2) (one_le_size X w p.1)
                                                    have qq17 := fun (qq14 : Tropic.Good Mist.kit false false qq2) => have qq16 := (Mist.Rule.bridge_nn qq8 qq2 true qq15 (Tropic.Step.of_zero Mist.kit qq2 true qq14) :);
                                                      (Tropic.Step.pos_one _ qq16 :)
                                                    have qq19 := @Iff.mp (1 ≤ qq3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq8 qq3)) (Tropic.Op.leSub Mist.kit qq8 qq3) (one_le_size Y w p.2)
                                                    have qq21 := fun (qq18 : Tropic.Good Mist.kit false false qq3) => have qq20 := (Mist.Rule.bridge_nn qq8 qq3 true qq19 (Tropic.Step.of_zero Mist.kit qq3 true qq18) :);
                                                      (Tropic.Step.pos_one _ qq20 :)
                                                    let qq22 : ℝ := Tropic.Op.mul Mist.kit qq2 qq3
                                                    have qq23 := Tropic.Step.prod_nz Mist.kit qq2 qq3 qq22 rfl qq17 qq21
                                                    have qq26 := fun (qq24 : ¬Tropic.Good Mist.kit true false qq2) => have qq25 := (Mist.Rule.bridge_nn qq8 qq2 true qq15 (Tropic.Step.sign_cover _ _ qq24) :); (Tropic.Step.pos_one _ qq25 :)
                                                    have qq29 := fun (qq27 : ¬Tropic.Good Mist.kit true false qq3) => have qq28 := (Mist.Rule.bridge_nn qq8 qq3 true qq19 (Tropic.Step.sign_cover _ _ qq27) :); (Tropic.Step.pos_one _ qq28 :)
                                                    have qq30 := Tropic.Step.prod_sign _ _ _ qq22 rfl _ _ (Classical.byContradiction qq26) (Classical.byContradiction qq29)
                                                    have qq33 := fun (qq31 : ¬Tropic.Good Mist.kit true false qq4) => have qq32 := (Mist.Rule.bridge_nn qq8 qq4 true qq9 (Tropic.Step.sign_cover _ _ qq31) :); (Tropic.Step.pos_one _ qq32 :)
                                                    have qq35 := @Iff.mp (1 ≤ qq5) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq8 qq5)) (Tropic.Op.leSub Mist.kit qq8 qq5) (one_le_size Y w q.2)
                                                    have qq37 := fun (qq34 : ¬Tropic.Good Mist.kit true false qq5) => have qq36 := (Mist.Rule.bridge_nn qq8 qq5 true qq35 (Tropic.Step.sign_cover _ _ qq34) :); (Tropic.Step.pos_one _ qq36 :)
                                                    have qq38 := Tropic.Step.prod_sign _ _ _ qq13 rfl _ _ (Classical.byContradiction qq33) (Classical.byContradiction qq37)
                                                    have qq39 := Tropic.Step.prod_sign _ _ _ _ rfl false false qq30 qq38
                                                    have qq41 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (Tropic.Op.mul Mist.kit qq22 qq13)
                                                    have qq51 := fun (qq1 : ¬0 < qq2 * qq3 * (qq4 * qq5)) => have qq43 := (fun (qq40 : ¬Tropic.Good Mist.kit true true (Tropic.Op.mul Mist.kit qq22 qq13)) => have qq42 := (@Iff.mpr
                                                      (0 < qq2 * qq3 * (qq4 * qq5)) (¬Tropic.Good Mist.kit true true (Tropic.Op.mul Mist.kit qq22 qq13)) qq41 qq40 :); (qq1 qq42 :) :); have qq44 := (Tropic.Step.sign_zero _ _ qq39
                                                      (Classical.byContradiction qq43) :); have qq46 := (fun (qq12 : ¬Tropic.Good Mist.kit false false qq13) => Tropic.Step.prod_nz Mist.kit qq22 qq13 (Tropic.Op.mul Mist.kit qq22 qq13)
                                                      (@Eq.refl ℝ (Tropic.Op.mul Mist.kit qq22 qq13)) qq23 qq12 qq44 :); have qq48 := (fun (qq6 : ¬Tropic.Good Mist.kit false false qq5) =>
                                                      Tropic.Step.prod_nz Mist.kit qq4 qq5 qq13 rfl qq11 qq6 (Classical.byContradiction qq46) :); have qq49 := (Tropic.Step.of_zero Mist.kit qq5 true (Classical.byContradiction qq48) :);
                                                      (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn qq8 qq5 true qq35 qq49) :)
                                                    exact Classical.byContradiction qq51))]
  refine w.sup_le (by (set_option backward.isDefEq.respectTransparency false in
                       have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let qq3 := World.loss w 2
                       let qq4 := chord Y w p.2 q.2
                       let qq5 := size X w p.1
                       let qq6 := size Y w p.2
                       let qq7 := size X w q.1
                       let qq8 := size Y w q.2
                       have qq11 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq4 qq3)) (Tropic.Op.leSub Mist.kit qq4 qq3) (chord_le Y w p.2 q.2)
                       have qq13 := fun (qq10 : ¬Tropic.Good Mist.kit true false qq3) => Mist.Rule.bridge_np qq4 qq3 true qq11 qq10 (chord_nonneg Y w p.2 q.2)
                       let qq14 : ℝ := Tropic.Op.sup Mist.kit (chord X w p.1 q.1) qq4
                       have qq15 := Mist.Rule.bridge_nn qq14 qq4 false (Tropic.Op.maxY Mist.kit (chord X w p.1 q.1) qq4) (chord_nonneg Y w p.2 q.2)
                       have qq16 := Tropic.Step.prod_sign Mist.kit qq3 qq14 (Tropic.Op.mul Mist.kit qq3 qq14) (@Eq.refl ℝ (Tropic.Op.mul Mist.kit qq3 qq14)) false false (Classical.byContradiction qq13) qq15
                       have qq18 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) qq5
                       have qq19 := @Iff.mp (1 ≤ qq5) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) qq5)) qq18 (one_le_size X w p.1)
                       have qq21 := fun (qq17 : ¬Tropic.Good Mist.kit true false qq5) => have qq20 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) qq5 true qq19 (Tropic.Step.sign_cover _ _ qq17) :); (Tropic.Step.pos_one _ qq20 :)
                       have qq23 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) qq6
                       have qq24 := @Iff.mp (1 ≤ qq6) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) qq6)) qq23 (one_le_size Y w p.2)
                       have qq26 := fun (qq22 : ¬Tropic.Good Mist.kit true false qq6) => have qq25 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) qq6 true qq24 (Tropic.Step.sign_cover _ _ qq22) :); (Tropic.Step.pos_one _ qq25 :)
                       have qq27 := Tropic.Step.prod_sign _ _ _ (Tropic.Op.mul Mist.kit qq5 qq6) rfl _ _ (Classical.byContradiction qq21) (Classical.byContradiction qq26)
                       have qq29 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) qq7
                       have qq30 := @Iff.mp (1 ≤ qq7) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) qq7)) qq29 (one_le_size X w q.1)
                       have qq32 := fun (qq28 : ¬Tropic.Good Mist.kit true false qq7) => have qq31 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) qq7 true qq30 (Tropic.Step.sign_cover _ _ qq28) :); (Tropic.Step.pos_one _ qq31 :)
                       have qq37 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) qq8
                       have qq38 := @Iff.mp (1 ≤ qq8) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) qq8)) qq37 (one_le_size Y w q.2)
                       have qq41 := fun (qq1 : ¬0 ≤ qq3 * max (chord X w p.1 q.1) qq4 * (qq5 * qq6 * (qq7 * qq8))) => have qq36 := (fun (qq9 : Tropic.Good Mist.kit true false qq8) => have qq33 := (Tropic.Step.prod_sign _ _ _
                         (Tropic.Op.mul Mist.kit qq7 qq8) rfl _ _ (Classical.byContradiction qq32) qq9 :); have qq34 := (Tropic.Step.prod_sign _ _ _ _ rfl false false qq27 qq33 :);
                         have qq35 := (Tropic.Step.prod_sign _ _ _ _ rfl false false qq16 qq34 :); (qq1 qq35 :) :); have qq39 := (Mist.Rule.bridge_np (Tropic.Step.one Mist.kit) qq8 true qq38 qq36 :);
                         have qq40 := (Tropic.Step.sign_cover Mist.kit (Tropic.Step.one Mist.kit) qq39 :); (Tropic.Step.pos_one _ qq40 :)
                       exact Classical.byContradiction qq41)) ?_
  rintro ⟨s,t⟩
  obtain ⟨⟨i,j⟩, rfl⟩ := toLex.surjective s
  obtain ⟨⟨k,l⟩, rfl⟩ := toLex.surjective t
  have e (a b c d a' b' c' d' : ℂ) :
      a*b*(c'*d') - c*d*(a'*b') = (a*c'-c*a')*(b*d') + (b*d'-d*b')*(c*a') := by ring
  change w.v (X.coord p.1 i * Y.coord p.2 j * (X.coord q.1 k * Y.coord q.2 l) -
    X.coord p.1 k * Y.coord p.2 l * (X.coord q.1 i * Y.coord q.2 j)) ≤ _
  rw [e]
  refine (w.v_add _ _).trans ?_
  (set_option backward.isDefEq.respectTransparency false in
   have qq2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let qq3 := World.loss w 2
   let qq4 := X.coord p.1 k * X.coord q.1 i
   let qq5 := X.coord p.1 i * X.coord q.1 k - qq4
   let qq6 := Y.coord p.2 j * Y.coord q.2 l
   let qq7 := DFunLike.coe (World.v w) (qq5 * qq6)
   let qq8 := qq6 - Y.coord p.2 l * Y.coord q.2 j
   let qq9 := DFunLike.coe (World.v w) (qq8 * qq4)
   let qq10 := chord X w p.1 q.1
   let qq11 := chord Y w p.2 q.2
   let qq12 := size X w p.1
   let qq13 := size Y w p.2
   let qq14 := size X w q.1
   let qq15 := size Y w q.2
   let qq16 : ℝ := Tropic.Op.sup Mist.kit qq7 qq9
   let qq17 := Real.log qq16
   let qq18 : ℝ := Tropic.Op.mul Mist.kit qq3 qq16
   let qq19 := Real.log qq18
   let qq20 : ℝ := Tropic.Op.sup Mist.kit qq10 qq11
   let qq21 : ℝ := Tropic.Op.mul Mist.kit qq3 qq20
   let qq22 := Real.log qq21
   let qq23 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq3) (Real.log qq20)) qq22
   let qq24 : ℝ := Tropic.Op.mul Mist.kit qq12 qq13
   let qq25 : ℝ := Tropic.Op.mul Mist.kit qq14 qq15
   let qq26 : ℝ := Tropic.Op.mul Mist.kit qq24 qq25
   let qq27 : ℝ := Tropic.Op.mul Mist.kit qq21 qq26
   let qq28 := Real.log qq27
   let qq29 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit qq22 (Real.log qq26)) qq28
   let qq30 : ℝ := Tropic.Op.sub Mist.kit qq19 qq28
   let qq31 : ℝ := Tropic.Op.mul Mist.kit qq10 qq12
   let qq32 : ℝ := Tropic.Op.mul Mist.kit qq31 qq14
   let qq33 := DFunLike.coe (World.v w) qq5
   let qq34 := DFunLike.coe (World.v w) qq6
   let qq35 : ℝ := Tropic.Op.mul Mist.kit qq33 qq34
   let qq36 := DFunLike.coe (World.v w) (Y.coord p.2 j)
   let qq37 := DFunLike.coe (World.v w) (Y.coord q.2 l)
   let qq38 : ℝ := Tropic.Op.mul Mist.kit qq36 qq37
   let qq39 : ℝ := Tropic.Op.mul Mist.kit qq11 qq13
   let qq40 : ℝ := Tropic.Op.mul Mist.kit qq39 qq15
   let qq41 := DFunLike.coe (World.v w) qq8
   let qq42 := DFunLike.coe (World.v w) qq4
   let qq43 : ℝ := Tropic.Op.mul Mist.kit qq41 qq42
   let qq44 := DFunLike.coe (World.v w) (X.coord p.1 k)
   let qq45 := DFunLike.coe (World.v w) (X.coord q.1 i)
   let qq46 : ℝ := Tropic.Op.mul Mist.kit qq44 qq45
   let qq47 : (Tropic.Basis Mist.kit) := { base := 99, env := Tropic.fork Mist.kit 35 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                             Tropic.Op.sub Mist.kit qq17 (Real.log qq7)) fun h => Real.log qq7) (Tropic.fork Mist.kit 2 (fun h => qq17) fun h => Real.log qq3)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                             Tropic.Op.add Mist.kit (Real.log qq3) qq17) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq3) qq17) qq19) (Tropic.fork Mist.kit 6 (fun h => qq19) (Tropic.fork Mist.kit 7
                                             (fun h => Tropic.Op.sub Mist.kit (Real.log qq20) (Real.log qq10)) fun h => Real.log qq10)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Real.log qq20)
                                             fun h => Tropic.Op.add Mist.kit (Real.log qq3) (Real.log qq20)) (Tropic.fork Mist.kit 11 (fun h => qq23) fun h => qq22)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Real.log qq12)
                                             fun h => Real.log qq13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log qq12) (Real.log qq13)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
                                             (Tropic.Op.add Mist.kit (Real.log qq12) (Real.log qq13)) (Real.log qq24)) fun h => Real.log qq24))))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19
                                             (Tropic.fork Mist.kit 18 (fun h => Real.log qq14) fun h => Real.log qq15) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log qq14) (Real.log qq15)) fun h =>
                                             Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq14) (Real.log qq15)) (Real.log qq25))) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Real.log qq25) fun h =>
                                             Tropic.Op.add Mist.kit (Real.log qq24) (Real.log qq25)) (Tropic.fork Mist.kit 24 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq24) (Real.log qq25)) (Real.log qq26))
                                             (Tropic.fork Mist.kit 25 (fun h => Real.log qq26) fun h => Tropic.Op.add Mist.kit qq22 (Real.log qq26))))) (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h =>
                                             qq29) fun h => qq28) (Tropic.fork Mist.kit 29 (fun h => qq30) fun h => Tropic.Op.add Mist.kit (Real.log qq10) (Real.log qq12))) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h =>
                                             Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq10) (Real.log qq12)) (Real.log qq31)) fun h => Real.log qq31) (Tropic.fork Mist.kit 33 (fun h => Tropic.Op.add Mist.kit (Real.log qq31)
                                             (Real.log qq14)) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq31) (Real.log qq14)) (Real.log qq32)) fun h => Real.log qq32))))))
                                             (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 44 (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 37 (Tropic.fork Mist.kit 36 (fun h => Tropic.Op.sub Mist.kit (Real.log qq33) (Real.log qq32))
     fun h => Real.log qq33) (Tropic.fork Mist.kit 38 (fun h => Real.log qq34) fun h => Tropic.Op.add Mist.kit (Real.log qq33) (Real.log qq34))) (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log qq33) (Real.log qq34)) (Real.log qq35)) fun h => Real.log qq35) (Tropic.fork Mist.kit 42 (fun h => Real.log qq36) (Tropic.fork Mist.kit 43 (fun h => Real.log qq37) fun h => Tropic.Op.add Mist.kit
     (Real.log qq36) (Real.log qq37))))) (Tropic.fork Mist.kit 48 (Tropic.fork Mist.kit 46 (Tropic.fork Mist.kit 45 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq36) (Real.log qq37)) (Real.log qq38)) fun h =>
     Real.log qq38) (Tropic.fork Mist.kit 47 (fun h => Tropic.Op.sub Mist.kit (Real.log qq36) (Real.log qq13)) fun h => Tropic.Op.sub Mist.kit (Real.log qq37) (Real.log qq15))) (Tropic.fork Mist.kit 50 (Tropic.fork Mist.kit 49 (fun h =>
     Tropic.Op.sub Mist.kit qq17 (Real.log qq9)) fun h => Real.log qq9) (Tropic.fork Mist.kit 51 (fun h => Tropic.Op.sub Mist.kit (Real.log qq20) (Real.log qq11)) (Tropic.fork Mist.kit 52 (fun h => Real.log qq11) fun h =>
     Tropic.Op.add Mist.kit (Real.log qq11) (Real.log qq13)))))) (Tropic.fork Mist.kit 62 (Tropic.fork Mist.kit 57 (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 54 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq11)
     (Real.log qq13)) (Real.log qq39)) fun h => Real.log qq39) (Tropic.fork Mist.kit 56 (fun h => Tropic.Op.add Mist.kit (Real.log qq39) (Real.log qq15)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq39)
     (Real.log qq15)) (Real.log qq40))) (Tropic.fork Mist.kit 59 (Tropic.fork Mist.kit 58 (fun h => Real.log qq40) fun h => Tropic.Op.sub Mist.kit (Real.log qq41) (Real.log qq40)) (Tropic.fork Mist.kit 60 (fun h => Real.log qq41)
     (Tropic.fork Mist.kit 61 (fun h => Real.log qq42) fun h => Tropic.Op.add Mist.kit (Real.log qq41) (Real.log qq42))))) (Tropic.fork Mist.kit 66 (Tropic.fork Mist.kit 64 (Tropic.fork Mist.kit 63 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log qq41) (Real.log qq42)) (Real.log qq43)) fun h => Real.log qq43) (Tropic.fork Mist.kit 65 (fun h => Real.log qq44) fun h => Real.log qq45)) (Tropic.fork Mist.kit 68 (Tropic.fork Mist.kit 67 (fun h =>
     Tropic.Op.add Mist.kit (Real.log qq44) (Real.log qq45)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq44) (Real.log qq45)) (Real.log qq46)) (Tropic.fork Mist.kit 69 (fun h => Real.log qq46)
     (Tropic.fork Mist.kit 70 (fun h => Tropic.Op.sub Mist.kit (Real.log qq44) (Real.log qq12)) fun h => Tropic.Op.sub Mist.kit (Real.log qq45) (Real.log qq14))))))) }
   have qq48 := Tropic.spot_intro Mist.kit qq47 3 (Real.log qq3) 99 rfl rfl
   have qq49 := Tropic.spot_intro Mist.kit qq47 2 qq17 99 rfl rfl
   have qq50 := Tropic.spot_intro Mist.kit qq47 4 (Tropic.Op.add Mist.kit (Real.log qq3) qq17) 99 rfl rfl
   have qq51 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log qq3) qq17)
   have qq52 := Tropic.Lin.radd _ _ _ _ qq48 _ _ qq49 _ _ qq50 qq51
   have qq53 := Tropic.spot_intro Mist.kit qq47 6 qq19 99 rfl rfl
   have qq54 := Tropic.spot_intro Mist.kit qq47 5 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq3) qq17) qq19) 99 rfl rfl
   have qq55 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log qq3) qq17) qq19
   have qq56 := Tropic.Lin.radd _ _ _ _ qq54 _ _ qq53 _ _ qq50 qq55
   have qq57 := Tropic.Lin.rzPlus _ _ _ qq52 _ (Tropic.Lin.rzNeg _ _ _ qq56)
   have qq58 := Tropic.spot_intro Mist.kit qq47 0 (Tropic.Op.sub Mist.kit qq17 (Real.log qq7)) 99 rfl rfl
   have qq59 := Tropic.spot_intro Mist.kit qq47 1 (Real.log qq7) 99 rfl rfl
   have qq60 := Tropic.Lin.radd _ _ _ _ qq58 _ _ qq59 _ _ qq49 (Tropic.Op.subRow Mist.kit qq17 (Real.log qq7))
   have qq61 := Tropic.spot_intro Mist.kit qq47 8 (Real.log qq10) 99 rfl rfl
   have qq62 := Tropic.spot_intro Mist.kit qq47 7 (Tropic.Op.sub Mist.kit (Real.log qq20) (Real.log qq10)) 99 rfl rfl
   have qq63 := Tropic.spot_intro Mist.kit qq47 9 (Real.log qq20) 99 rfl rfl
   have qq64 := Tropic.Op.subRow Mist.kit (Real.log qq20) (Real.log qq10)
   have qq65 := Tropic.Lin.radd _ _ _ _ qq62 _ _ qq61 _ _ qq63 qq64
   have qq66 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ qq47 _ _ qq48 _ _ qq63 _ _ (@Tropic.spot_intro _ qq47 10 _ 99 rfl rfl) rfl)
   have qq67 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq65) _ qq66
   have qq68 := Tropic.spot_intro Mist.kit qq47 11 qq23 99 rfl rfl
   have qq69 := Tropic.spot_intro Mist.kit qq47 12 qq22 99 rfl rfl
   have qq70 := Tropic.spot_intro Mist.kit qq47 10 (Tropic.Op.add Mist.kit (Real.log qq3) (Real.log qq20)) 99 rfl rfl
   have qq71 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log qq3) (Real.log qq20)) qq22
   have qq72 := Tropic.Lin.radd _ _ _ _ qq68 _ _ qq69 _ _ qq70 qq71
   have qq73 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ qq47 _ _ (@Tropic.spot_intro _ qq47 13 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 14 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 15 _ 99 rfl rfl) rfl)
   have qq74 := Tropic.Lin.rzPlus _ _ _ qq67 _ (Tropic.Lin.rzPlus _ _ _ qq72 _ qq73)
   have qq75 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq60 _ qq57) _ qq74
   have qq76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq47 _ (@Tropic.Lin.radd _ qq47 _ _ (@Tropic.spot_intro _ qq47 18 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 19 _ 99 rfl rfl) _ _
     (@Tropic.spot_intro _ qq47 20 _ 99 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ qq47 _ _ (@Tropic.spot_intro _ qq47 21 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 22 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 20 _ 99 rfl rfl)
     (@Tropic.Op.subRow _ _ _))
   have qq77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ qq47 _ _ (@Tropic.spot_intro _ qq47 16 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 17 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 15 _ 99 rfl rfl)
     (@Tropic.Op.subRow _ _ _)) _ qq76
   have qq78 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq47 _ (@Tropic.Lin.radd _ qq47 _ _ (@Tropic.spot_intro _ qq47 17 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 22 _ 99 rfl rfl) _ _
     (@Tropic.spot_intro _ qq47 23 _ 99 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ qq47 _ _ (@Tropic.spot_intro _ qq47 24 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 25 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 23 _ 99 rfl rfl)
     (@Tropic.Op.subRow _ _ _))
   have qq79 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ qq47 qq22 _ qq69 _ _ (@Tropic.spot_intro _ qq47 25 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 26 _ 99 rfl rfl) rfl)
   have qq80 := Tropic.spot_intro Mist.kit qq47 27 qq29 99 rfl rfl
   have qq81 := Tropic.spot_intro Mist.kit qq47 28 qq28 99 rfl rfl
   have qq82 := Tropic.spot_intro Mist.kit qq47 26 (Tropic.Op.add Mist.kit qq22 (Real.log qq26)) 99 rfl rfl
   have qq83 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit qq22 (Real.log qq26)) qq28
   have qq84 := Tropic.Lin.radd _ _ _ _ qq80 _ _ qq81 _ _ qq82 qq83
   have qq85 := Tropic.Lin.rzPlus _ _ _ qq78 _ (Tropic.Lin.rzPlus _ _ _ qq79 _ qq84)
   have qq86 := Tropic.Lin.rzPlus _ _ _ qq75 _ (Tropic.Lin.rzPlus _ _ _ qq77 _ qq85)
   have qq87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ qq47 _ _ qq61 _ _ (@Tropic.spot_intro _ qq47 13 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 30 _ 99 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ qq47 _ (@Tropic.Lin.radd _ qq47 _ _
     (@Tropic.spot_intro _ qq47 31 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 32 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 30 _ 99 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have qq88 := Tropic.spot_intro Mist.kit qq47 29 qq30 99 rfl rfl
   have qq89 := Tropic.Lin.radd _ _ _ _ qq88 _ _ qq81 _ _ qq53 (Tropic.Op.subRow Mist.kit qq19 qq28)
   have qq90 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq89) _ qq87
   have qq91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ qq47 _ _ (@Tropic.spot_intro _ qq47 32 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 18 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 33 _ 99 rfl rfl) rfl) _
     (@Tropic.Lin.rzNeg _ qq47 _ (@Tropic.Lin.radd _ qq47 _ _ (@Tropic.spot_intro _ qq47 34 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 35 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 33 _ 99 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have qq92 := Tropic.spot_intro Mist.kit qq47 36 (Tropic.Op.sub Mist.kit (Real.log qq33) (Real.log qq32)) 99 rfl rfl
   have qq93 := Tropic.spot_intro Mist.kit qq47 35 (Real.log qq32) 99 rfl rfl
   have qq94 := Tropic.spot_intro Mist.kit qq47 37 (Real.log qq33) 99 rfl rfl
   have qq95 := Tropic.Op.subRow Mist.kit (Real.log qq33) (Real.log qq32)
   have qq96 := Tropic.Lin.radd _ _ _ _ qq92 _ _ qq93 _ _ qq94 qq95
   have qq97 := Tropic.Lin.radd _ _ _ _ qq94 _ _ (@Tropic.spot_intro _ qq47 38 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 39 _ 99 rfl rfl) rfl
   have qq98 := Tropic.Lin.rzPlus _ _ _ qq91 _ (Tropic.Lin.rzPlus _ _ _ qq96 _ qq97)
   have qq99 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ qq47 _ _ qq59 _ _ (@Tropic.spot_intro _ qq47 41 _ 99 rfl rfl) (@Mist.Rule.eq_log qq7 qq35 (@Mist.Abs.mul _ _ _ qq5 qq6)))
   have qq100 := Tropic.Lin.rzPlus _ _ _ qq99 _ (@Tropic.Lin.radd _ qq47 _ _ (@Tropic.spot_intro _ qq47 42 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 43 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 44 _ 99 rfl rfl) rfl)
   have qq101 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq47 _ (@Tropic.Lin.radd _ qq47 _ _ (@Tropic.spot_intro _ qq47 40 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 41 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 39 _ 99 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ qq100
   have qq102 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ qq47 _ _ (@Tropic.spot_intro _ qq47 38 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 46 _ 99 rfl rfl) (@Mist.Rule.eq_log qq34 qq38 (@Mist.Abs.mul _ _ _ _ _)))
   have qq103 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq47 _ (@Tropic.Lin.radd _ qq47 _ _ (@Tropic.spot_intro _ qq47 45 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 46 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 44 _ 99 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ qq102
   have qq104 := Tropic.spot_intro Mist.kit qq47 14 (Real.log qq13) 99 rfl rfl
   have qq105 := Tropic.spot_intro Mist.kit qq47 47 (Tropic.Op.sub Mist.kit (Real.log qq36) (Real.log qq13)) 99 rfl rfl
   have qq106 := Tropic.spot_intro Mist.kit qq47 42 (Real.log qq36) 99 rfl rfl
   have qq107 := Tropic.Op.subRow Mist.kit (Real.log qq36) (Real.log qq13)
   have qq108 := Tropic.Lin.radd _ _ _ _ qq105 _ _ qq104 _ _ qq106 qq107
   have qq109 := Tropic.spot_intro Mist.kit qq47 19 (Real.log qq15) 99 rfl rfl
   have qq110 := Tropic.spot_intro Mist.kit qq47 48 (Tropic.Op.sub Mist.kit (Real.log qq37) (Real.log qq15)) 99 rfl rfl
   have qq111 := Tropic.spot_intro Mist.kit qq47 43 (Real.log qq37) 99 rfl rfl
   have qq112 := Tropic.Op.subRow Mist.kit (Real.log qq37) (Real.log qq15)
   have qq113 := Tropic.Lin.radd _ _ _ _ qq110 _ _ qq109 _ _ qq111 qq112
   have qq114 := Tropic.Lin.rzPlus _ _ _ qq103 _ (Tropic.Lin.rzPlus _ _ _ qq108 _ qq113)
   have qq115 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq90 _ qq98) _ (Tropic.Lin.rzPlus _ _ _ qq101 _ qq114)
   have qq116 := Tropic.Lin.ofZero _ _ true qq30 _ (Tropic.Lin.rzPlus _ _ _ qq86 _ qq115)
   have qq118 := Tropic.spot_intro Mist.kit qq47 52 (Real.log qq11) 99 rfl rfl
   have qq119 := Tropic.spot_intro Mist.kit qq47 51 (Tropic.Op.sub Mist.kit (Real.log qq20) (Real.log qq11)) 99 rfl rfl
   have qq120 := Tropic.Op.subRow Mist.kit (Real.log qq20) (Real.log qq11)
   have qq121 := Tropic.Lin.radd _ _ _ _ qq119 _ _ qq118 _ _ qq63 qq120
   have qq122 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq121) _ qq66
   have qq123 := Tropic.Lin.rzPlus _ _ _ qq122 _ (Tropic.Lin.rzPlus _ _ _ qq72 _ qq73)
   have qq124 := Tropic.spot_intro Mist.kit qq47 49 (Tropic.Op.sub Mist.kit qq17 (Real.log qq9)) 99 rfl rfl
   have qq125 := Tropic.spot_intro Mist.kit qq47 50 (Real.log qq9) 99 rfl rfl
   have qq126 := Tropic.Lin.radd _ _ _ _ qq124 _ _ qq125 _ _ qq49 (Tropic.Op.subRow Mist.kit qq17 (Real.log qq9))
   have qq127 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq126 _ qq57) _ qq123
   have qq128 := Tropic.Lin.rzPlus _ _ _ qq127 _ (Tropic.Lin.rzPlus _ _ _ qq77 _ qq85)
   have qq129 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ qq47 _ _ qq118 _ _ qq104 _ _ (@Tropic.spot_intro _ qq47 53 _ 99 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ qq47 _ (@Tropic.Lin.radd _ qq47 _ _
     (@Tropic.spot_intro _ qq47 54 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 55 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 53 _ 99 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have qq130 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq89) _ qq129
   have qq131 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ qq47 _ _ (@Tropic.spot_intro _ qq47 55 _ 99 rfl rfl) _ _ qq109 _ _ (@Tropic.spot_intro _ qq47 56 _ 99 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ qq47 _ (@Tropic.Lin.radd _ qq47 _ _
     (@Tropic.spot_intro _ qq47 57 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 58 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 56 _ 99 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have qq132 := Tropic.spot_intro Mist.kit qq47 59 (Tropic.Op.sub Mist.kit (Real.log qq41) (Real.log qq40)) 99 rfl rfl
   have qq133 := Tropic.spot_intro Mist.kit qq47 58 (Real.log qq40) 99 rfl rfl
   have qq134 := Tropic.spot_intro Mist.kit qq47 60 (Real.log qq41) 99 rfl rfl
   have qq135 := Tropic.Op.subRow Mist.kit (Real.log qq41) (Real.log qq40)
   have qq136 := Tropic.Lin.radd _ _ _ _ qq132 _ _ qq133 _ _ qq134 qq135
   have qq137 := Tropic.Lin.radd _ _ _ _ qq134 _ _ (@Tropic.spot_intro _ qq47 61 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 62 _ 99 rfl rfl) rfl
   have qq138 := Tropic.Lin.rzPlus _ _ _ qq131 _ (Tropic.Lin.rzPlus _ _ _ qq136 _ qq137)
   have qq139 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ qq47 _ _ qq125 _ _ (@Tropic.spot_intro _ qq47 64 _ 99 rfl rfl) (@Mist.Rule.eq_log qq9 qq43 (@Mist.Abs.mul _ _ _ qq8 qq4)))
   have qq140 := Tropic.Lin.rzPlus _ _ _ qq139 _ (@Tropic.Lin.radd _ qq47 _ _ (@Tropic.spot_intro _ qq47 65 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 66 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 67 _ 99 rfl rfl) rfl)
   have qq141 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq47 _ (@Tropic.Lin.radd _ qq47 _ _ (@Tropic.spot_intro _ qq47 63 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 64 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 62 _ 99 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ qq140
   have qq142 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ qq47 _ _ (@Tropic.spot_intro _ qq47 61 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 69 _ 99 rfl rfl) (@Mist.Rule.eq_log qq42 qq46 (@Mist.Abs.mul _ _ _ _ _)))
   have qq143 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ qq47 _ (@Tropic.Lin.radd _ qq47 _ _ (@Tropic.spot_intro _ qq47 68 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 69 _ 99 rfl rfl) _ _ (@Tropic.spot_intro _ qq47 67 _ 99 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ qq142
   have qq144 := Tropic.spot_intro Mist.kit qq47 13 (Real.log qq12) 99 rfl rfl
   have qq145 := Tropic.spot_intro Mist.kit qq47 70 (Tropic.Op.sub Mist.kit (Real.log qq44) (Real.log qq12)) 99 rfl rfl
   have qq146 := Tropic.spot_intro Mist.kit qq47 65 (Real.log qq44) 99 rfl rfl
   have qq147 := Tropic.Op.subRow Mist.kit (Real.log qq44) (Real.log qq12)
   have qq148 := Tropic.Lin.radd _ _ _ _ qq145 _ _ qq144 _ _ qq146 qq147
   have qq149 := Tropic.spot_intro Mist.kit qq47 18 (Real.log qq14) 99 rfl rfl
   have qq150 := Tropic.spot_intro Mist.kit qq47 71 (Tropic.Op.sub Mist.kit (Real.log qq45) (Real.log qq14)) 99 rfl rfl
   have qq151 := Tropic.spot_intro Mist.kit qq47 66 (Real.log qq45) 99 rfl rfl
   have qq152 := Tropic.Op.subRow Mist.kit (Real.log qq45) (Real.log qq14)
   have qq153 := Tropic.Lin.radd _ _ _ _ qq150 _ _ qq149 _ _ qq151 qq152
   have qq154 := Tropic.Lin.rzPlus _ _ _ qq143 _ (Tropic.Lin.rzPlus _ _ _ qq148 _ qq153)
   have qq155 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ qq130 _ qq138) _ (Tropic.Lin.rzPlus _ _ _ qq141 _ qq154)
   have qq156 := Tropic.Lin.ofZero _ _ true qq30 _ (Tropic.Lin.rzPlus _ _ _ qq128 _ qq155)
   have qq165 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq11 qq3)) (Tropic.Op.leSub Mist.kit qq11 qq3) (chord_le Y w p.2 q.2)
   have qq167 := fun (qq164 : ¬Tropic.Good Mist.kit true false qq3) => Mist.Rule.bridge_np qq11 qq3 true qq165 qq164 (chord_nonneg Y w p.2 q.2)
   have qq168 := Mist.Rule.bridge_nn qq20 qq11 false (Tropic.Op.maxY Mist.kit qq10 qq11) (chord_nonneg Y w p.2 q.2)
   have qq169 := Tropic.Step.prod_sign Mist.kit qq3 qq20 qq21 (@Eq.refl ℝ qq21) false false (Classical.byContradiction qq167) qq168
   have qq171 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq44 qq12)) (Tropic.Op.leSub Mist.kit qq44 qq12) (@And.left _ _ (@le_size' X w _ k))
   have qq172 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord p.1 k)
   have qq174 := fun (qq170 : ¬Tropic.Good Mist.kit true false qq12) => Mist.Rule.bridge_np qq44 qq12 true qq171 qq170 (And.left qq172)
   have qq176 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq36 qq13)) (Tropic.Op.leSub Mist.kit qq36 qq13) (@And.left _ _ (@le_size' Y w _ j))
   have qq177 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Y.coord p.2 j)
   have qq179 := fun (qq175 : ¬Tropic.Good Mist.kit true false qq13) => Mist.Rule.bridge_np qq36 qq13 true qq176 qq175 (And.left qq177)
   have qq180 := Tropic.Step.prod_sign _ _ _ qq24 rfl _ _ (Classical.byContradiction qq174) (Classical.byContradiction qq179)
   have qq182 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq45 qq14)) (Tropic.Op.leSub Mist.kit qq45 qq14) (@And.left _ _ (@le_size' X w _ i))
   have qq183 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord q.1 i)
   have qq185 := fun (qq181 : ¬Tropic.Good Mist.kit true false qq14) => Mist.Rule.bridge_np qq45 qq14 true qq182 qq181 (And.left qq183)
   have qq187 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq37 qq15)) (Tropic.Op.leSub Mist.kit qq37 qq15) (@And.left _ _ (@le_size' Y w _ l))
   have qq188 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Y.coord q.2 l)
   have qq190 := fun (qq186 : ¬Tropic.Good Mist.kit true false qq15) => Mist.Rule.bridge_np qq37 qq15 true qq187 qq186 (And.left qq188)
   have qq191 := Tropic.Step.prod_sign _ _ _ qq25 rfl _ _ (Classical.byContradiction qq185) (Classical.byContradiction qq190)
   have qq192 := Tropic.Step.prod_sign _ _ _ _ rfl false false qq180 qq191
   have qq193 := Tropic.Step.prod_sign _ _ _ _ rfl false false qq169 qq192
   have qq208 := @Mist.Abs.mul ℂ Complex.instField (World.v w) qq8 qq4
   have qq211 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq41 qq40)) (Tropic.Op.leSub Mist.kit qq41 qq40) (minor_le_chord Y w p.2 q.2 j l)
   have qq212 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (X.coord p.1 k) (X.coord q.1 i)
   have qq213 := Tropic.Step.prod_sign Mist.kit qq44 qq45 qq46 rfl false false (And.left qq172) (And.left qq183)
   have qq214 := @Iff.mpr (Tropic.Good Mist.kit true false qq42) (Tropic.Good Mist.kit true false qq46) (Mist.Rule.eq_sign _ _ false qq212) qq213
   have qq230 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) qq12
   have qq231 := @Iff.mp (1 ≤ qq12) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) qq12)) qq230 (one_le_size X w p.1)
   have qq233 := fun (qq229 : Tropic.Good Mist.kit false false qq12) => have qq232 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) qq12 true qq231 (Tropic.Step.of_zero Mist.kit qq12 true qq229) :); (Tropic.Step.pos_one _ qq232 :)
   have qq235 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) qq13
   have qq236 := @Iff.mp (1 ≤ qq13) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) qq13)) qq235 (one_le_size Y w p.2)
   have qq238 := fun (qq234 : Tropic.Good Mist.kit false false qq13) => have qq237 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) qq13 true qq236 (Tropic.Step.of_zero Mist.kit qq13 true qq234) :); (Tropic.Step.pos_one _ qq237 :)
   have qq239 := Tropic.Step.prod_nz Mist.kit qq12 qq13 qq24 rfl qq233 qq238
   have qq240 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq12) (Real.log qq13)) (Real.log qq24)) true (Mist.Rule.log_mul _ _ _ rfl qq239)
   have qq241 := Tropic.Lin.ofGood _ _ _ qq30 _ _ _ (@Tropic.spot_intro _ qq47 16 _ 99 rfl rfl) qq240
   have qq244 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) qq14
   have qq245 := @Iff.mp (1 ≤ qq14) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) qq14)) qq244 (one_le_size X w q.1)
   have qq247 := fun (qq243 : Tropic.Good Mist.kit false false qq14) => have qq246 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) qq14 true qq245 (Tropic.Step.of_zero Mist.kit qq14 true qq243) :); (Tropic.Step.pos_one _ qq246 :)
   have qq249 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) qq15
   have qq250 := @Iff.mp (1 ≤ qq15) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) qq15)) qq249 (one_le_size Y w q.2)
   have qq252 := fun (qq248 : Tropic.Good Mist.kit false false qq15) => have qq251 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) qq15 true qq250 (Tropic.Step.of_zero Mist.kit qq15 true qq248) :); (Tropic.Step.pos_one _ qq251 :)
   have qq253 := Tropic.Step.prod_nz Mist.kit qq14 qq15 qq25 rfl qq247 qq252
   have qq254 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq14) (Real.log qq15)) (Real.log qq25)) true (Mist.Rule.log_mul _ _ _ rfl qq253)
   have qq255 := Tropic.Lin.ofGood _ _ _ qq30 _ _ _ (@Tropic.spot_intro _ qq47 21 _ 99 rfl rfl) qq254
   have qq256 := Tropic.spot_intro Mist.kit qq47 24 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq24) (Real.log qq25)) (Real.log qq26)) 99 rfl rfl
   have qq257 := Tropic.Step.prod_nz Mist.kit qq24 qq25 qq26 (@Eq.refl ℝ qq26) qq239 qq253
   have qq258 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq24) (Real.log qq25)) (Real.log qq26)) true (Mist.Rule.log_mul _ _ _ rfl qq257)
   have qq259 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 21))) qq255 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 24))) (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ qq256 qq258)
   have qq275 := Tropic.spot_intro Mist.kit qq47 57 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq39) (Real.log qq15)) (Real.log qq40)) 99 rfl rfl
   have qq302 := @Mist.Abs.basic ℂ Complex.instField (World.v w) qq8
   have qq351 := @Mist.Abs.mul ℂ Complex.instField (World.v w) qq5 qq6
   have qq354 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq33 qq32)) (Tropic.Op.leSub Mist.kit qq33 qq32) (minor_le_chord X w p.1 q.1 i k)
   have qq355 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (Y.coord p.2 j) (Y.coord q.2 l)
   have qq356 := Tropic.Step.prod_sign Mist.kit qq36 qq37 qq38 rfl false false (And.left qq177) (And.left qq188)
   have qq357 := @Iff.mpr (Tropic.Good Mist.kit true false qq34) (Tropic.Good Mist.kit true false qq38) (Mist.Rule.eq_sign _ _ false qq355) qq356
   have qq388 := Tropic.spot_intro Mist.kit qq47 34 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq31) (Real.log qq14)) (Real.log qq32)) 99 rfl rfl
   have qq415 := @Mist.Abs.basic ℂ Complex.instField (World.v w) qq5
   have qq459 := fun (qq1 : ¬qq3 * max qq7 qq9 ≤ qq3 * max qq10 qq11 * (qq12 * qq13 * (qq14 * qq15))) => have qq163 := (fun (qq161 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq18 qq27)) => have qq162 := (@Iff.mpr _
     (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq18 qq27)) (Tropic.Op.leSub Mist.kit qq18 qq27) qq161 :); (qq1 qq162 :) :); have qq197 := (fun (qq194 : ¬Tropic.Good Mist.kit true false qq16) =>
     have qq195 := (Tropic.Step.prod_sign _ _ qq16 qq18 rfl _ true (Classical.byContradiction qq167) (Tropic.Step.sign_cover _ _ qq194) :); (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq195 :) :); have qq200 := (fun
     (qq160 : Tropic.Good Mist.kit false false qq3) => have qq198 := (Tropic.Step.prod_sign _ _ _ qq18 rfl _ _ (Tropic.Step.of_zero Mist.kit qq3 true qq160) (Classical.byContradiction qq197) :);
     (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq198 :) :); have qq204 := (fun (qq201 : Tropic.Good Mist.kit false false qq16) => have qq202 := (Tropic.Step.prod_sign _ _ _ qq18 rfl _ _ (Classical.byContradiction qq167)
     (Tropic.Step.of_zero Mist.kit qq16 true qq201) :); (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq202 :) :); have qq205 := (Tropic.Step.prod_nz Mist.kit qq3 qq16 qq18 rfl qq200 qq204 :); have qq206 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq3) qq17) qq19) false (Mist.Rule.log_mul _ _ _ rfl qq205) :); have qq346 := (fun (qq117 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit qq16 qq7)) =>
     have qq157 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit qq7 qq9 qq117) :); have qq158 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit qq17 (Real.log qq9)) true qq157 :);
     have qq159 := (Tropic.Lin.plus _ _ _ _ _ qq156 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 49))) (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ qq124 qq158) :); have qq217 := (Tropic.Step.of_zero _ _ true
     (Tropic.Op.maxComp Mist.kit qq7 qq9 qq117) :); have qq220 := (fun (qq207 : Tropic.Good Mist.kit true true qq11) => have qq209 := (Tropic.Step.prod_sign _ _ _ qq39 rfl _ _ qq207 (Classical.byContradiction qq179) :);
     have qq210 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ qq209 (Classical.byContradiction qq190) :); have qq215 := (Tropic.Step.prod_sign Mist.kit qq41 qq42 qq43 (@Eq.refl ℝ qq43) true false
     (Mist.Rule.bridge_nn qq41 qq40 true qq211 qq210) qq214 :); have qq216 := (@Iff.mpr (Tropic.Good Mist.kit true true qq9) (Tropic.Good Mist.kit true true qq43) (Mist.Rule.eq_sign _ _ true qq208) qq215 :);
     have qq218 := (Tropic.Step.prod_sign Mist.kit qq3 qq16 qq18 (@Eq.refl ℝ qq18) false true (Classical.byContradiction qq167) (Mist.Rule.bridge_nn qq16 qq9 true qq217 qq216) :);
     (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq218 :) :); have qq221 := (Mist.Rule.bridge_l qq20 qq11 false (Tropic.Op.maxY Mist.kit qq10 qq11) qq220 :); have qq222 := (Tropic.Lin.ofGood _ _ true qq30 false _ _ qq119 qq221 :);
     have qq223 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 99 5)) (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ qq54 qq206) (Tropic.Pack.spot (Nat.pow 99 51)) qq222 :); have qq226 := (fun (qq224 : Tropic.Good Mist.kit false false qq20) =>
     Mist.Rule.bridge_np qq20 qq11 false (Tropic.Op.maxY Mist.kit qq10 qq11) qq220 (Tropic.Step.of_zero Mist.kit qq20 true qq224) :); have qq227 := (Tropic.Step.prod_nz Mist.kit qq3 qq20 qq21 rfl qq200 qq226 :);
     have qq228 := (Tropic.Step.of_zero Mist.kit qq23 true (Mist.Rule.log_mul _ _ _ rfl qq227) :); have qq242 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 11))) (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ qq68 qq228)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 16))) qq241 :); have qq260 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq159 _ qq223) _ (Tropic.Lin.plus _ _ _ _ _ qq242 _ qq259) :);
     have qq261 := (Tropic.Step.prod_nz Mist.kit qq21 qq26 qq27 (@Eq.refl ℝ qq27) qq227 qq257 :); have qq262 := (Tropic.Step.of_zero Mist.kit qq29 true (Mist.Rule.log_mul _ _ _ rfl qq261) :); have qq270 := (fun
     (qq263 : Tropic.Good Mist.kit false false qq11) => have qq264 := (Tropic.Step.prod_sign _ _ _ qq39 rfl _ _ (Tropic.Step.of_zero Mist.kit qq11 true qq263) (Classical.byContradiction qq179) :);
     have qq265 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ qq264 (Classical.byContradiction qq190) :); have qq266 := (Tropic.Step.prod_sign Mist.kit qq41 qq42 qq43 (@Eq.refl ℝ qq43) true false
     (Mist.Rule.bridge_nn qq41 qq40 true qq211 qq265) qq214 :); have qq267 := (@Iff.mpr (Tropic.Good Mist.kit true true qq9) (Tropic.Good Mist.kit true true qq43) (Mist.Rule.eq_sign _ _ true qq208) qq266 :);
     have qq268 := (Tropic.Step.prod_sign Mist.kit qq3 qq16 qq18 (@Eq.refl ℝ qq18) false true (Classical.byContradiction qq167) (Mist.Rule.bridge_nn qq16 qq9 true qq217 qq267) :);
     (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq268 :) :); have qq271 := (Tropic.Step.prod_nz Mist.kit qq11 qq13 qq39 rfl qq270 qq238 :); have qq272 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log qq11) (Real.log qq13)) (Real.log qq39)) false (Mist.Rule.log_mul _ _ _ rfl qq271) :); have qq273 := (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ (@Tropic.spot_intro _ qq47 54 _ 99 rfl rfl) qq272 :);
     have qq274 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 27))) (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ qq80 qq262) (Tropic.Pack.spot (Nat.pow 99 54)) qq273 :);
     have qq276 := (Tropic.Step.prod_nz Mist.kit qq39 qq15 qq40 (@Eq.refl ℝ qq40) qq271 qq252 :); have qq277 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq39) (Real.log qq15))
     (Real.log qq40)) false (Mist.Rule.log_mul _ _ _ rfl qq276) :); have qq283 := (fun (qq278 : Tropic.Good Mist.kit true true qq41) => have qq279 := (Tropic.Step.prod_sign _ _ _ qq43 rfl _ _ qq278 qq214 :); have qq280 := (@Iff.mpr
     (Tropic.Good Mist.kit true true qq9) (Tropic.Good Mist.kit true true qq43) (Mist.Rule.eq_sign _ _ true qq208) qq279 :); have qq281 := (Tropic.Step.prod_sign Mist.kit qq3 qq16 qq18 (@Eq.refl ℝ qq18) false true
     (Classical.byContradiction qq167) (Mist.Rule.bridge_nn qq16 qq9 true qq217 qq280) :); (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq281 :) :); have qq284 := (Tropic.Lin.ofGood _ _ true qq30 true _ _ qq132
     (Mist.Rule.bridge_lr qq41 qq40 false qq211 qq283) :); have qq285 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 99 57)) (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ qq275 qq277) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 99 59))) qq284 :); have qq291 := (fun (qq286 : Tropic.Good Mist.kit false false qq41) => have qq287 := (Tropic.Step.prod_sign _ _ _ qq43 rfl _ _ (Tropic.Step.of_zero Mist.kit qq41 true qq286) qq214 :); have qq288 := (@Iff.mpr
     (Tropic.Good Mist.kit true true qq9) (Tropic.Good Mist.kit true true qq43) (Mist.Rule.eq_sign _ _ true qq208) qq287 :); have qq289 := (Tropic.Step.prod_sign Mist.kit qq3 qq16 qq18 (@Eq.refl ℝ qq18) false true
     (Classical.byContradiction qq167) (Mist.Rule.bridge_nn qq16 qq9 true qq217 qq288) :); (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq289 :) :); have qq297 := (fun (qq292 : Tropic.Good Mist.kit false false qq42) =>
     have qq293 := (Tropic.Step.prod_sign _ qq41 _ qq43 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ qq8)) (Tropic.Step.of_zero Mist.kit qq42 true qq292) :); have qq294 := (@Iff.mpr (Tropic.Good Mist.kit true true qq9)
     (Tropic.Good Mist.kit true true qq43) (Mist.Rule.eq_sign _ _ true qq208) qq293 :); have qq295 := (Tropic.Step.prod_sign Mist.kit qq3 qq16 qq18 (@Eq.refl ℝ qq18) false true (Classical.byContradiction qq167)
     (Mist.Rule.bridge_nn qq16 qq9 true qq217 qq294) :); (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq295 :) :); have qq298 := (Tropic.Step.prod_nz Mist.kit qq41 qq42 qq43 rfl qq291 qq297 :);
     have qq299 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq41) (Real.log qq42)) (Real.log qq43)) false (Mist.Rule.log_mul _ _ _ rfl qq298) :);
     have qq300 := (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ (@Tropic.spot_intro _ qq47 63 _ 99 rfl rfl) qq299 :); have qq309 := (fun (qq301 : Tropic.Good Mist.kit false false qq44) => have qq303 := (Tropic.Step.prod_sign Mist.kit qq44 qq45 qq46
     (@Eq.refl ℝ qq46) true false (Tropic.Step.of_zero Mist.kit qq44 true qq301) (And.left qq183) :); have qq304 := (@Iff.mpr (Tropic.Good Mist.kit true true qq42) (Tropic.Good Mist.kit true true qq46)
     (Mist.Rule.eq_sign _ _ true qq212) qq303 :); have qq305 := (Tropic.Step.prod_sign Mist.kit qq41 qq42 qq43 (@Eq.refl ℝ qq43) false true (And.left qq302) qq304 :); have qq306 := (@Iff.mpr (Tropic.Good Mist.kit true true qq9)
     (Tropic.Good Mist.kit true true qq43) (Mist.Rule.eq_sign _ _ true qq208) qq305 :); have qq307 := (Tropic.Step.prod_sign Mist.kit qq3 qq16 qq18 (@Eq.refl ℝ qq18) false true (Classical.byContradiction qq167)
     (Mist.Rule.bridge_nn qq16 qq9 true qq217 qq306) :); (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq307 :) :); have qq317 := (fun (qq310 : Tropic.Good Mist.kit false false qq45) =>
     have qq311 := (Tropic.Step.prod_sign Mist.kit qq44 qq45 qq46 (@Eq.refl ℝ qq46) false true (And.left qq172) (Tropic.Step.of_zero Mist.kit qq45 true qq310) :); have qq312 := (@Iff.mpr (Tropic.Good Mist.kit true true qq42)
     (Tropic.Good Mist.kit true true qq46) (Mist.Rule.eq_sign _ _ true qq212) qq311 :); have qq313 := (Tropic.Step.prod_sign Mist.kit qq41 qq42 qq43 (@Eq.refl ℝ qq43) false true (And.left qq302) qq312 :); have qq314 := (@Iff.mpr
     (Tropic.Good Mist.kit true true qq9) (Tropic.Good Mist.kit true true qq43) (Mist.Rule.eq_sign _ _ true qq208) qq313 :); have qq315 := (Tropic.Step.prod_sign Mist.kit qq3 qq16 qq18 (@Eq.refl ℝ qq18) false true
     (Classical.byContradiction qq167) (Mist.Rule.bridge_nn qq16 qq9 true qq217 qq314) :); (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq315 :) :); have qq318 := (Tropic.Step.prod_nz Mist.kit qq44 qq45 qq46 rfl qq309 qq317 :);
     have qq319 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq44) (Real.log qq45)) (Real.log qq46)) false (Mist.Rule.log_mul _ _ _ rfl qq318) :);
     have qq320 := (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ (@Tropic.spot_intro _ qq47 68 _ 99 rfl rfl) qq319 :); have qq321 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 99 63)) qq300 (Tropic.Pack.spot (Nat.pow 99 68)) qq320 :);
     have qq329 := (fun (qq322 : Tropic.Good Mist.kit true true qq44) => have qq323 := (Tropic.Step.prod_sign Mist.kit qq44 qq45 qq46 (@Eq.refl ℝ qq46) true false qq322 (And.left qq183) :); have qq324 := (@Iff.mpr
     (Tropic.Good Mist.kit true true qq42) (Tropic.Good Mist.kit true true qq46) (Mist.Rule.eq_sign _ _ true qq212) qq323 :); have qq325 := (Tropic.Step.prod_sign Mist.kit qq41 qq42 qq43 (@Eq.refl ℝ qq43) false true
     (And.left qq302) qq324 :); have qq326 := (@Iff.mpr (Tropic.Good Mist.kit true true qq9) (Tropic.Good Mist.kit true true qq43) (Mist.Rule.eq_sign _ _ true qq208) qq325 :); have qq327 := (Tropic.Step.prod_sign Mist.kit qq3 qq16 qq18
     (@Eq.refl ℝ qq18) false true (Classical.byContradiction qq167) (Mist.Rule.bridge_nn qq16 qq9 true qq217 qq326) :); (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq327 :) :);
     have qq330 := (Tropic.Lin.ofGood _ _ true qq30 true _ _ qq145 (Mist.Rule.bridge_lr qq44 qq12 false qq171 qq329) :); have qq338 := (fun (qq331 : Tropic.Good Mist.kit true true qq45) =>
     have qq332 := (Tropic.Step.prod_sign Mist.kit qq44 qq45 qq46 (@Eq.refl ℝ qq46) false true (And.left qq172) qq331 :); have qq333 := (@Iff.mpr (Tropic.Good Mist.kit true true qq42) (Tropic.Good Mist.kit true true qq46)
     (Mist.Rule.eq_sign _ _ true qq212) qq332 :); have qq334 := (Tropic.Step.prod_sign Mist.kit qq41 qq42 qq43 (@Eq.refl ℝ qq43) false true (And.left qq302) qq333 :); have qq335 := (@Iff.mpr (Tropic.Good Mist.kit true true qq9)
     (Tropic.Good Mist.kit true true qq43) (Mist.Rule.eq_sign _ _ true qq208) qq334 :); have qq336 := (Tropic.Step.prod_sign Mist.kit qq3 qq16 qq18 (@Eq.refl ℝ qq18) false true (Classical.byContradiction qq167)
     (Mist.Rule.bridge_nn qq16 qq9 true qq217 qq335) :); (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq336 :) :); have qq339 := (Tropic.Lin.ofGood _ _ true qq30 true _ _ qq150 (Mist.Rule.bridge_lr qq45 qq14 false qq182 qq338) :);
     have qq340 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 70))) qq330 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 71))) qq339 :); have qq341 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ qq274 _ qq285) _ (Tropic.Lin.plus _ _ _ _ _ qq321 _ qq340) :); have qq344 := (fun (qq342 : Tropic.Good Mist.kit true true qq27) => Tropic.Step.prod_nz _ _ _ _ rfl qq227 qq257
     (Tropic.Step.sign_zero _ _ qq193 qq342) :); (Tropic.Lin.finish Mist.kit qq47 true qq30 true (Tropic.Pack.spot (Nat.pow 99 29)) qq88 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 49)) (Tropic.Pack.spot (Nat.pow 99 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 2)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 3)) (Tropic.Pack.spot (Nat.pow 99 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 99 5)) (Tropic.Pack.spot (Nat.pow 99 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 51))
     (Tropic.Pack.spot (Nat.pow 99 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 3)) (Tropic.Pack.spot (Nat.pow 99 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 99 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 11)) (Tropic.Pack.spot (Nat.pow 99 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 10))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 13)) (Tropic.Pack.spot (Nat.pow 99 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 15)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 16)) (Tropic.Pack.spot (Nat.pow 99 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 99 18)) (Tropic.Pack.spot (Nat.pow 99 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 21)) (Tropic.Pack.spot (Nat.pow 99 22)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 20)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 17)) (Tropic.Pack.spot (Nat.pow 99 22))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 99 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 24)) (Tropic.Pack.spot (Nat.pow 99 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 23))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 12)) (Tropic.Pack.spot (Nat.pow 99 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 99 27)) (Tropic.Pack.spot (Nat.pow 99 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 26)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 99 29)) (Tropic.Pack.spot (Nat.pow 99 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 52)) (Tropic.Pack.spot
     (Nat.pow 99 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 53)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 54)) (Tropic.Pack.spot (Nat.pow 99 55))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 99 53))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 55)) (Tropic.Pack.spot (Nat.pow 99 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 56))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 57)) (Tropic.Pack.spot (Nat.pow 99 58))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 56)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 99 59)) (Tropic.Pack.spot (Nat.pow 99 58))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 60)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 60)) (Tropic.Pack.spot (Nat.pow 99 61)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 62))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 63)) (Tropic.Pack.spot (Nat.pow 99 64)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 62))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 50)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 64))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 65)) (Tropic.Pack.spot (Nat.pow 99 66))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 67)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 99 68)) (Tropic.Pack.spot (Nat.pow 99 69))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 67))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 61)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 99 69)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 70)) (Tropic.Pack.spot (Nat.pow 99 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 65)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 71)) (Tropic.Pack.spot (Nat.pow 99 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 66))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 49)))) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 99 5)) (Tropic.Pack.spot (Nat.pow 99 51)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 16)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 24)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 27)))
     (Tropic.Pack.spot (Nat.pow 99 54))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 57)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 59))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 63)) (Tropic.Pack.spot
     (Nat.pow 99 68))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 70))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 71))))))) (Tropic.Lin.plus _ _ _ _ _ qq260 _ qq341) 0 (@Tropic.checked _ qq47 _ 99 rfl rfl)
     (Mist.Rule.bridge_s qq18 qq27 false qq163 qq344) :) :); have qq347 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction qq346) :); have qq348 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit qq17
     (Real.log qq7)) true qq347 :); have qq349 := (Tropic.Lin.plus _ _ _ _ _ qq116 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 0))) (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ qq58 qq348) :); have qq360 := (Tropic.Step.of_zero _ _ true
     (Classical.byContradiction qq346) :); have qq363 := (fun (qq350 : Tropic.Good Mist.kit true true qq10) => have qq352 := (Tropic.Step.prod_sign _ _ _ qq31 rfl _ _ qq350 (Classical.byContradiction qq174) :);
     have qq353 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ qq352 (Classical.byContradiction qq185) :); have qq358 := (Tropic.Step.prod_sign Mist.kit qq33 qq34 qq35 (@Eq.refl ℝ qq35) true false
     (Mist.Rule.bridge_nn qq33 qq32 true qq354 qq353) qq357 :); have qq359 := (@Iff.mpr (Tropic.Good Mist.kit true true qq7) (Tropic.Good Mist.kit true true qq35) (Mist.Rule.eq_sign _ _ true qq351) qq358 :);
     have qq361 := (Tropic.Step.prod_sign Mist.kit qq3 qq16 qq18 (@Eq.refl ℝ qq18) false true (Classical.byContradiction qq167) (Mist.Rule.bridge_nn qq16 qq7 true qq360 qq359) :);
     (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq361 :) :); have qq364 := (Mist.Rule.bridge_l qq20 qq10 false (Tropic.Op.maxX Mist.kit qq10 qq11) qq363 :); have qq365 := (Tropic.Lin.ofGood _ _ true qq30 false _ _ qq62 qq364 :);
     have qq366 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 99 5)) (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ qq54 qq206) (Tropic.Pack.spot (Nat.pow 99 7)) qq365 :); have qq369 := (fun (qq367 : Tropic.Good Mist.kit false false qq20) =>
     Mist.Rule.bridge_np qq20 qq10 false (Tropic.Op.maxX Mist.kit qq10 qq11) qq363 (Tropic.Step.of_zero Mist.kit qq20 true qq367) :); have qq370 := (Tropic.Step.prod_nz Mist.kit qq3 qq20 qq21 rfl qq200 qq369 :);
     have qq371 := (Tropic.Step.of_zero Mist.kit qq23 true (Mist.Rule.log_mul _ _ _ rfl qq370) :); have qq372 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 11))) (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ qq68 qq371)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 16))) qq241 :); have qq373 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq349 _ qq366) _ (Tropic.Lin.plus _ _ _ _ _ qq372 _ qq259) :);
     have qq374 := (Tropic.Step.prod_nz Mist.kit qq21 qq26 qq27 (@Eq.refl ℝ qq27) qq370 qq257 :); have qq375 := (Tropic.Step.of_zero Mist.kit qq29 true (Mist.Rule.log_mul _ _ _ rfl qq374) :); have qq383 := (fun
     (qq376 : Tropic.Good Mist.kit false false qq10) => have qq377 := (Tropic.Step.prod_sign _ _ _ qq31 rfl _ _ (Tropic.Step.of_zero Mist.kit qq10 true qq376) (Classical.byContradiction qq174) :);
     have qq378 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ qq377 (Classical.byContradiction qq185) :); have qq379 := (Tropic.Step.prod_sign Mist.kit qq33 qq34 qq35 (@Eq.refl ℝ qq35) true false
     (Mist.Rule.bridge_nn qq33 qq32 true qq354 qq378) qq357 :); have qq380 := (@Iff.mpr (Tropic.Good Mist.kit true true qq7) (Tropic.Good Mist.kit true true qq35) (Mist.Rule.eq_sign _ _ true qq351) qq379 :);
     have qq381 := (Tropic.Step.prod_sign Mist.kit qq3 qq16 qq18 (@Eq.refl ℝ qq18) false true (Classical.byContradiction qq167) (Mist.Rule.bridge_nn qq16 qq7 true qq360 qq380) :);
     (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq381 :) :); have qq384 := (Tropic.Step.prod_nz Mist.kit qq10 qq12 qq31 rfl qq383 qq233 :); have qq385 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log qq10) (Real.log qq12)) (Real.log qq31)) false (Mist.Rule.log_mul _ _ _ rfl qq384) :); have qq386 := (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ (@Tropic.spot_intro _ qq47 31 _ 99 rfl rfl) qq385 :);
     have qq387 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 27))) (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ qq80 qq375) (Tropic.Pack.spot (Nat.pow 99 31)) qq386 :);
     have qq389 := (Tropic.Step.prod_nz Mist.kit qq31 qq14 qq32 (@Eq.refl ℝ qq32) qq384 qq247 :); have qq390 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq31) (Real.log qq14))
     (Real.log qq32)) false (Mist.Rule.log_mul _ _ _ rfl qq389) :); have qq396 := (fun (qq391 : Tropic.Good Mist.kit true true qq33) => have qq392 := (Tropic.Step.prod_sign _ _ _ qq35 rfl _ _ qq391 qq357 :); have qq393 := (@Iff.mpr
     (Tropic.Good Mist.kit true true qq7) (Tropic.Good Mist.kit true true qq35) (Mist.Rule.eq_sign _ _ true qq351) qq392 :); have qq394 := (Tropic.Step.prod_sign Mist.kit qq3 qq16 qq18 (@Eq.refl ℝ qq18) false true
     (Classical.byContradiction qq167) (Mist.Rule.bridge_nn qq16 qq7 true qq360 qq393) :); (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq394 :) :); have qq397 := (Tropic.Lin.ofGood _ _ true qq30 true _ _ qq92
     (Mist.Rule.bridge_lr qq33 qq32 false qq354 qq396) :); have qq398 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 99 34)) (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ qq388 qq390) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 99 36))) qq397 :); have qq404 := (fun (qq399 : Tropic.Good Mist.kit false false qq33) => have qq400 := (Tropic.Step.prod_sign _ _ _ qq35 rfl _ _ (Tropic.Step.of_zero Mist.kit qq33 true qq399) qq357 :); have qq401 := (@Iff.mpr
     (Tropic.Good Mist.kit true true qq7) (Tropic.Good Mist.kit true true qq35) (Mist.Rule.eq_sign _ _ true qq351) qq400 :); have qq402 := (Tropic.Step.prod_sign Mist.kit qq3 qq16 qq18 (@Eq.refl ℝ qq18) false true
     (Classical.byContradiction qq167) (Mist.Rule.bridge_nn qq16 qq7 true qq360 qq401) :); (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq402 :) :); have qq410 := (fun (qq405 : Tropic.Good Mist.kit false false qq34) =>
     have qq406 := (Tropic.Step.prod_sign _ qq33 _ qq35 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ qq5)) (Tropic.Step.of_zero Mist.kit qq34 true qq405) :); have qq407 := (@Iff.mpr (Tropic.Good Mist.kit true true qq7)
     (Tropic.Good Mist.kit true true qq35) (Mist.Rule.eq_sign _ _ true qq351) qq406 :); have qq408 := (Tropic.Step.prod_sign Mist.kit qq3 qq16 qq18 (@Eq.refl ℝ qq18) false true (Classical.byContradiction qq167)
     (Mist.Rule.bridge_nn qq16 qq7 true qq360 qq407) :); (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq408 :) :); have qq411 := (Tropic.Step.prod_nz Mist.kit qq33 qq34 qq35 rfl qq404 qq410 :);
     have qq412 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq33) (Real.log qq34)) (Real.log qq35)) false (Mist.Rule.log_mul _ _ _ rfl qq411) :);
     have qq413 := (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ (@Tropic.spot_intro _ qq47 40 _ 99 rfl rfl) qq412 :); have qq422 := (fun (qq414 : Tropic.Good Mist.kit false false qq36) => have qq416 := (Tropic.Step.prod_sign Mist.kit qq36 qq37 qq38
     (@Eq.refl ℝ qq38) true false (Tropic.Step.of_zero Mist.kit qq36 true qq414) (And.left qq188) :); have qq417 := (@Iff.mpr (Tropic.Good Mist.kit true true qq34) (Tropic.Good Mist.kit true true qq38)
     (Mist.Rule.eq_sign _ _ true qq355) qq416 :); have qq418 := (Tropic.Step.prod_sign Mist.kit qq33 qq34 qq35 (@Eq.refl ℝ qq35) false true (And.left qq415) qq417 :); have qq419 := (@Iff.mpr (Tropic.Good Mist.kit true true qq7)
     (Tropic.Good Mist.kit true true qq35) (Mist.Rule.eq_sign _ _ true qq351) qq418 :); have qq420 := (Tropic.Step.prod_sign Mist.kit qq3 qq16 qq18 (@Eq.refl ℝ qq18) false true (Classical.byContradiction qq167)
     (Mist.Rule.bridge_nn qq16 qq7 true qq360 qq419) :); (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq420 :) :); have qq430 := (fun (qq423 : Tropic.Good Mist.kit false false qq37) =>
     have qq424 := (Tropic.Step.prod_sign Mist.kit qq36 qq37 qq38 (@Eq.refl ℝ qq38) false true (And.left qq177) (Tropic.Step.of_zero Mist.kit qq37 true qq423) :); have qq425 := (@Iff.mpr (Tropic.Good Mist.kit true true qq34)
     (Tropic.Good Mist.kit true true qq38) (Mist.Rule.eq_sign _ _ true qq355) qq424 :); have qq426 := (Tropic.Step.prod_sign Mist.kit qq33 qq34 qq35 (@Eq.refl ℝ qq35) false true (And.left qq415) qq425 :); have qq427 := (@Iff.mpr
     (Tropic.Good Mist.kit true true qq7) (Tropic.Good Mist.kit true true qq35) (Mist.Rule.eq_sign _ _ true qq351) qq426 :); have qq428 := (Tropic.Step.prod_sign Mist.kit qq3 qq16 qq18 (@Eq.refl ℝ qq18) false true
     (Classical.byContradiction qq167) (Mist.Rule.bridge_nn qq16 qq7 true qq360 qq427) :); (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq428 :) :); have qq431 := (Tropic.Step.prod_nz Mist.kit qq36 qq37 qq38 rfl qq422 qq430 :);
     have qq432 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log qq36) (Real.log qq37)) (Real.log qq38)) false (Mist.Rule.log_mul _ _ _ rfl qq431) :);
     have qq433 := (Tropic.Lin.ofGood _ _ _ qq30 _ _ _ (@Tropic.spot_intro _ qq47 45 _ 99 rfl rfl) qq432 :); have qq434 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 99 40)) qq413 (Tropic.Pack.spot (Nat.pow 99 45)) qq433 :);
     have qq442 := (fun (qq435 : Tropic.Good Mist.kit true true qq36) => have qq436 := (Tropic.Step.prod_sign Mist.kit qq36 qq37 qq38 (@Eq.refl ℝ qq38) true false qq435 (And.left qq188) :); have qq437 := (@Iff.mpr
     (Tropic.Good Mist.kit true true qq34) (Tropic.Good Mist.kit true true qq38) (Mist.Rule.eq_sign _ _ true qq355) qq436 :); have qq438 := (Tropic.Step.prod_sign Mist.kit qq33 qq34 qq35 (@Eq.refl ℝ qq35) false true
     (And.left qq415) qq437 :); have qq439 := (@Iff.mpr (Tropic.Good Mist.kit true true qq7) (Tropic.Good Mist.kit true true qq35) (Mist.Rule.eq_sign _ _ true qq351) qq438 :); have qq440 := (Tropic.Step.prod_sign Mist.kit qq3 qq16 qq18
     (@Eq.refl ℝ qq18) false true (Classical.byContradiction qq167) (Mist.Rule.bridge_nn qq16 qq7 true qq360 qq439) :); (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq440 :) :);
     have qq443 := (Tropic.Lin.ofGood _ _ true qq30 true _ _ qq105 (Mist.Rule.bridge_lr qq36 qq13 false qq176 qq442) :); have qq451 := (fun (qq444 : Tropic.Good Mist.kit true true qq37) =>
     have qq445 := (Tropic.Step.prod_sign Mist.kit qq36 qq37 qq38 (@Eq.refl ℝ qq38) false true (And.left qq177) qq444 :); have qq446 := (@Iff.mpr (Tropic.Good Mist.kit true true qq34) (Tropic.Good Mist.kit true true qq38)
     (Mist.Rule.eq_sign _ _ true qq355) qq445 :); have qq447 := (Tropic.Step.prod_sign Mist.kit qq33 qq34 qq35 (@Eq.refl ℝ qq35) false true (And.left qq415) qq446 :); have qq448 := (@Iff.mpr (Tropic.Good Mist.kit true true qq7)
     (Tropic.Good Mist.kit true true qq35) (Mist.Rule.eq_sign _ _ true qq351) qq447 :); have qq449 := (Tropic.Step.prod_sign Mist.kit qq3 qq16 qq18 (@Eq.refl ℝ qq18) false true (Classical.byContradiction qq167)
     (Mist.Rule.bridge_nn qq16 qq7 true qq360 qq448) :); (Mist.Rule.bridge_pn qq18 qq27 false qq163 qq193 qq449 :) :); have qq452 := (Tropic.Lin.ofGood _ _ true qq30 true _ _ qq110 (Mist.Rule.bridge_lr qq37 qq15 false qq187 qq451) :);
     have qq453 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 47))) qq443 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 48))) qq452 :); have qq454 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ qq387 _ qq398) _ (Tropic.Lin.plus _ _ _ _ _ qq434 _ qq453) :); have qq457 := (fun (qq455 : Tropic.Good Mist.kit true true qq27) => Tropic.Step.prod_nz _ _ _ _ rfl qq370 qq257
     (Tropic.Step.sign_zero _ _ qq193 qq455) :); (Tropic.Lin.finish Mist.kit qq47 true qq30 true (Tropic.Pack.spot (Nat.pow 99 29)) (@Tropic.spot_intro _ _ 29 _ 99 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 0)) (Tropic.Pack.spot
                                                    (Nat.pow 99 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 3)) (Tropic.Pack.spot
                                                    (Nat.pow 99 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 5)) (Tropic.Pack.spot
                                                    (Nat.pow 99 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 99 7)) (Tropic.Pack.spot (Nat.pow 99 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 99 3)) (Tropic.Pack.spot (Nat.pow 99 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 99 11)) (Tropic.Pack.spot (Nat.pow 99 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 99 13)) (Tropic.Pack.spot (Nat.pow 99 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 15)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 99 16)) (Tropic.Pack.spot (Nat.pow 99 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 15)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 18)) (Tropic.Pack.spot (Nat.pow 99 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 20))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 99 21)) (Tropic.Pack.spot (Nat.pow 99 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 20)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 17)) (Tropic.Pack.spot (Nat.pow 99 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 23))))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 24)) (Tropic.Pack.spot (Nat.pow 99 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 23))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 12)) (Tropic.Pack.spot (Nat.pow 99 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 26))))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 27)) (Tropic.Pack.spot (Nat.pow 99 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 26)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 29)) (Tropic.Pack.spot (Nat.pow 99 28))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 99 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 8)) (Tropic.Pack.spot (Nat.pow 99 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 99 30)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 31)) (Tropic.Pack.spot (Nat.pow 99 32))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 99 30))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 32)) (Tropic.Pack.spot (Nat.pow 99 18))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 99 33)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 34)) (Tropic.Pack.spot (Nat.pow 99 35))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 99 33)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 36)) (Tropic.Pack.spot (Nat.pow 99 35))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 99 37)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 37)) (Tropic.Pack.spot (Nat.pow 99 38))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 99 39))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 40)) (Tropic.Pack.spot (Nat.pow 99 41)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 39))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 99 41))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 42)) (Tropic.Pack.spot (Nat.pow 99 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 44))))))
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 45)) (Tropic.Pack.spot (Nat.pow 99 46))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 99 44))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 38)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 46)))))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 47)) (Tropic.Pack.spot (Nat.pow 99 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 42)))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 48)) (Tropic.Pack.spot (Nat.pow 99 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 43))))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 99 0)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 5)) (Tropic.Pack.spot (Nat.pow 99 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 99 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 99 24)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 27))) (Tropic.Pack.spot (Nat.pow 99 31))) (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 99 34)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 36))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 99 40)) (Tropic.Pack.spot
                                                    (Nat.pow 99 45))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 99 48)))))))
                                                    (Tropic.Lin.plus _ _ _ _ _ qq373 _ qq454) 0 (@Tropic.checked _ qq47 _ 99 rfl rfl) (Mist.Rule.bridge_s qq18 qq27 false qq163 qq457) :)
   exact Classical.byContradiction qq459)

lemma le_chord_prod (p q : X × Y) :
    max (X.chord w p.1 q.1) (Y.chord w p.2 q.2) ≤ w.loss 2 * (X.prod Y).chord w p q := by
  obtain ⟨c, -, hc⟩ := (X.prod Y).exists_align w p q
  rw [size_prod] at hc
  apply max_le
  · obtain ⟨j, hj⟩ := Y.exists_peak w p.2
    have h : w.sup (Y.coord p.2 j • X.coord p.1 - (c * Y.coord q.2 j) • X.coord q.1) ≤
        w.sup ((X.prod Y).coord p - c • (X.prod Y).coord q) := by
      refine w.sup_le (w.sup_nonneg _) fun i => ?_
      refine le_trans ?_ (w.le_sup _ (toLex (i,j)))
      simp [prod, segre]
      exact le_of_eq (congrArg _ (by ring))
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 := chord X w p.1 q.1
     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq4 := World.loss w 2
     let qq5 := chord (prod X Y) w p q
     let qq6 := Real.log qq4
     let qq7 := Real.log qq5
     let qq8 : ℝ := Tropic.Op.add Mist.kit qq6 qq7
     let qq9 : ℝ := Tropic.Op.mul Mist.kit qq4 qq5
     let qq10 := Real.log qq9
     let qq11 : ℝ := Tropic.Op.sub Mist.kit qq8 qq10
     let qq12 := Real.log qq2
     let qq13 : ℝ := Tropic.Op.sub Mist.kit qq12 qq10
     let qq14 := size X w p.1
     let qq15 := size Y w p.2
     let qq16 : ℝ := Tropic.Op.add Mist.kit (Real.log qq14) (Real.log qq15)
     let qq17 : ℝ := Tropic.Op.mul Mist.kit qq14 qq15
     let qq18 := Real.log qq17
     let qq19 : ℝ := Tropic.Op.sub Mist.kit qq16 qq18
     let qq20 : ℝ := Tropic.Op.add Mist.kit qq7 qq18
     let qq21 : ℝ := Tropic.Op.mul Mist.kit qq5 qq17
     let qq22 := Real.log qq21
     let qq23 : ℝ := Tropic.Op.sub Mist.kit qq20 qq22
     let qq24 := World.sup w ((prod X Y).coord p - c • (prod X Y).coord q)
     let qq25 := Real.log qq24
     let qq26 := Y.coord p.2 j
     let qq27 := qq26 • X.coord p.1
     let qq28 := World.sup w (qq27 - (c * Y.coord q.2 j) • X.coord q.1)
     let qq29 := Real.log qq28
     let qq30 := DFunLike.coe (World.v w) qq26
     let qq31 := World.sup w qq27
     let qq32 := Real.log qq31
     let qq33 : ℝ := Tropic.Op.mul Mist.kit qq2 qq31
     let qq34 := Real.log qq33
     let qq35 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit qq12 qq32) qq34
     let qq36 : ℝ := Tropic.Op.mul Mist.kit qq4 qq28
     let qq37 := Real.log qq36
     let qq38 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit qq6 qq29) qq37
     let qq39 := World.sup w (X.coord p.1)
     let qq40 : ℝ := Tropic.Op.add Mist.kit (Real.log qq30) (Real.log qq39)
     let qq41 : ℝ := Tropic.Op.mul Mist.kit qq30 qq39
     let qq42 := Real.log qq41
     let qq43 : ℝ := Tropic.Op.sub Mist.kit qq40 qq42
     let qq44 : (Tropic.Basis Mist.kit) := { base := 65, env := Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => qq6) fun h => qq7) (Tropic.fork Mist.kit 2
                                               (fun h => qq8) fun h => qq11)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => qq10) fun h => qq13) (Tropic.fork Mist.kit 6 (fun h => qq12) fun h => Real.log qq14)))
                                               (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Real.log qq15) fun h => qq16) (Tropic.fork Mist.kit 10 (fun h => qq19) fun h => qq18))
                                               (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => qq20) fun h => qq23) (Tropic.fork Mist.kit 14 (fun h => qq22) fun h => Tropic.Op.sub Mist.kit qq25 qq22)))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => qq25) fun h => Tropic.Op.sub Mist.kit qq29 qq25) (Tropic.fork Mist.kit 18 (fun h => qq29) fun h => Real.log qq30)) (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => qq32) fun h => Tropic.Op.add Mist.kit qq12 qq32) (Tropic.fork Mist.kit 22 (fun h => qq35) fun h => qq34))) (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h =>
       Tropic.Op.add Mist.kit qq6 qq29) fun h => qq38) (Tropic.fork Mist.kit 26 (fun h => qq37) fun h => Tropic.Op.sub Mist.kit qq34 qq37)) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log qq39) fun h => qq40)
       (Tropic.fork Mist.kit 30 (fun h => qq43) fun h => qq42)))) }
     have qq45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq44 0 qq6 65 rfl rfl) _ _ (Tropic.spot_intro Mist.kit qq44 1 qq7 65 rfl rfl) _ _ (Tropic.spot_intro Mist.kit qq44 2 qq8 65 rfl rfl) (@Eq.refl ℝ qq8)
     have qq46 := Tropic.spot_intro Mist.kit qq44 3 qq11 65 rfl rfl
     have qq47 := Tropic.spot_intro Mist.kit qq44 4 qq10 65 rfl rfl
     have qq48 := Tropic.Lin.radd Mist.kit qq44 qq11 (Tropic.Pack.spot (Nat.pow 65 3)) qq46 qq10 (Tropic.Pack.spot (Nat.pow 65 4)) qq47 qq8 (Tropic.Pack.spot (Nat.pow 65 2)) (Tropic.spot_intro Mist.kit qq44 2 qq8 65 rfl rfl)
       (Tropic.Op.subRow Mist.kit qq8 qq10)
     have qq49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq45) _ qq48
     have qq50 := Tropic.spot_intro Mist.kit qq44 7 (Real.log qq14) 65 rfl rfl
     have qq51 := Tropic.spot_intro Mist.kit qq44 8 (Real.log qq15) 65 rfl rfl
     have qq52 := Tropic.spot_intro Mist.kit qq44 9 qq16 65 rfl rfl
     have qq53 := Tropic.Lin.radd _ _ _ _ qq50 _ _ qq51 _ _ qq52 (@Eq.refl ℝ qq16)
     have qq54 := Tropic.spot_intro Mist.kit qq44 5 qq13 65 rfl rfl
     have qq55 := Tropic.spot_intro Mist.kit qq44 6 qq12 65 rfl rfl
     have qq56 := Tropic.Lin.radd _ _ _ _ qq54 _ _ qq47 _ _ qq55 (Tropic.Op.subRow Mist.kit qq12 qq10)
     have qq57 := Tropic.Lin.rzNeg Mist.kit qq44 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 5)) (Tropic.Pack.spot (Nat.pow 65 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 6)))) qq56
     have qq58 := Tropic.Lin.rzPlus _ _ _ qq49 _ (Tropic.Lin.rzPlus _ _ _ qq57 _ qq53)
     have qq59 := Tropic.spot_intro Mist.kit qq44 11 qq18 65 rfl rfl
     have qq60 := Tropic.spot_intro Mist.kit qq44 12 qq20 65 rfl rfl
     have qq61 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq44 1 qq7 65 rfl rfl) _ _ qq59 _ _ qq60 rfl
     have qq62 := Tropic.spot_intro Mist.kit qq44 10 qq19 65 rfl rfl
     have qq63 := Tropic.Lin.radd _ _ _ _ qq62 _ _ qq59 _ _ qq52 (Tropic.Op.subRow Mist.kit qq16 qq18)
     have qq64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq63) _ qq61
     have qq65 := Tropic.spot_intro Mist.kit qq44 13 qq23 65 rfl rfl
     have qq66 := Tropic.spot_intro Mist.kit qq44 14 qq22 65 rfl rfl
     have qq67 := Tropic.Lin.radd Mist.kit qq44 qq23 (Tropic.Pack.spot (Nat.pow 65 13)) qq65 qq22 (Tropic.Pack.spot (Nat.pow 65 14)) qq66 qq20 (Tropic.Pack.spot (Nat.pow 65 12)) qq60 (Tropic.Op.subRow Mist.kit qq20 qq22)
     have qq68 := Tropic.Lin.rzNeg Mist.kit qq44 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 13)) (Tropic.Pack.spot (Nat.pow 65 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 12)))) qq67
     have qq69 := Tropic.spot_intro Mist.kit qq44 16 qq25 65 rfl rfl
     have qq70 := Tropic.spot_intro Mist.kit qq44 15 (Tropic.Op.sub Mist.kit qq25 qq22) 65 rfl rfl
     have qq71 := Tropic.Lin.radd _ _ _ _ qq70 _ _ qq66 _ _ qq69 (Tropic.Op.subRow Mist.kit qq25 qq22)
     have qq72 := Tropic.spot_intro Mist.kit qq44 18 qq29 65 rfl rfl
     have qq73 := Tropic.spot_intro Mist.kit qq44 17 (Tropic.Op.sub Mist.kit qq29 qq25) 65 rfl rfl
     have qq74 := Tropic.Lin.radd _ _ _ _ qq73 _ _ qq69 _ _ qq72 (Tropic.Op.subRow Mist.kit qq29 qq25)
     have qq75 := Tropic.Lin.rzPlus _ _ _ qq68 _ (Tropic.Lin.rzPlus _ _ _ qq71 _ qq74)
     have qq76 := Tropic.Lin.rzPlus _ _ _ qq58 _ (Tropic.Lin.rzPlus _ _ _ qq64 _ qq75)
     have qq77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ qq44 _ _ (@Tropic.spot_intro _ qq44 19 _ 65 rfl rfl) _ _ qq51 (@Mist.Rule.eq_log qq30 qq15 (@Peak.eq Y w _ j hj))) _ (@Tropic.Lin.rzNeg _ qq44 _
       (@Tropic.Lin.radd _ qq44 qq12 _ qq55 qq32 _ (@Tropic.spot_intro _ qq44 20 qq32 65 rfl rfl) _ _ (@Tropic.spot_intro _ qq44 21 _ 65 rfl rfl) rfl))
     have qq78 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq44 0 qq6 65 rfl rfl) _ _ qq72 _ _ (@Tropic.spot_intro _ qq44 24 _ 65 rfl rfl) rfl
     have qq79 := Tropic.spot_intro Mist.kit qq44 25 qq38 65 rfl rfl
     have qq80 := Tropic.spot_intro Mist.kit qq44 26 qq37 65 rfl rfl
     have qq81 := Tropic.spot_intro Mist.kit qq44 24 (Tropic.Op.add Mist.kit qq6 qq29) 65 rfl rfl
     have qq82 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit qq6 qq29) qq37
     have qq83 := Tropic.Lin.radd _ _ _ _ qq79 _ _ qq80 _ _ qq81 qq82
     have qq84 := Tropic.Lin.rzPlus _ _ _ qq78 _ (Tropic.Lin.rzNeg _ _ _ qq83)
     have qq85 := Tropic.spot_intro Mist.kit qq44 22 qq35 65 rfl rfl
     have qq86 := Tropic.spot_intro Mist.kit qq44 23 qq34 65 rfl rfl
     have qq87 := Tropic.spot_intro Mist.kit qq44 21 (Tropic.Op.add Mist.kit qq12 qq32) 65 rfl rfl
     have qq88 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit qq12 qq32) qq34
     have qq89 := Tropic.Lin.radd _ _ _ _ qq85 _ _ qq86 _ _ qq87 qq88
     have qq90 := Tropic.Lin.rzPlus _ _ _ qq77 _ (Tropic.Lin.rzPlus _ _ _ qq89 _ qq84)
     have qq91 := Tropic.spot_intro Mist.kit qq44 27 (Tropic.Op.sub Mist.kit qq34 qq37) 65 rfl rfl
     have qq92 := Tropic.Lin.radd _ _ _ _ qq91 _ _ qq80 _ _ qq86 (Tropic.Op.subRow Mist.kit qq34 qq37)
     have qq93 := Tropic.spot_intro Mist.kit qq44 28 (Real.log qq39) 65 rfl rfl
     have qq94 := Tropic.spot_intro Mist.kit qq44 29 qq40 65 rfl rfl
     have qq95 := Tropic.spot_intro Mist.kit qq44 19 (Real.log qq30) 65 rfl rfl
     have qq96 := Tropic.Lin.radd _ _ _ _ qq95 _ _ qq93 _ _ qq94 (@Eq.refl ℝ qq40)
     have qq97 := Tropic.Lin.rzPlus _ _ _ qq92 _ (Tropic.Lin.rzNeg _ _ _ qq96)
     have qq98 := Tropic.spot_intro Mist.kit qq44 30 qq43 65 rfl rfl
     have qq99 := Tropic.spot_intro Mist.kit qq44 31 qq42 65 rfl rfl
     have qq100 := Tropic.Lin.radd _ _ _ _ qq98 _ _ qq99 _ _ qq94 (Tropic.Op.subRow Mist.kit qq40 qq42)
     have qq101 := Tropic.spot_intro Mist.kit qq44 20 qq32 65 rfl rfl
     have qq102 := @World.sup_smul w _ (@Finite.of_fintype X.ι X.fin) qq26 (X.coord p.1)
     have qq103 := Tropic.Lin.req Mist.kit qq44 qq32 (Tropic.Pack.spot (Nat.pow 65 20)) qq101 qq42 (Tropic.Pack.spot (Nat.pow 65 31)) qq99 (Mist.Rule.eq_log _ _ qq102)
     have qq104 := Tropic.Lin.req _ _ _ _ qq93 _ _ qq50 (Mist.Rule.eq_log _ _ (sup_coord X w p.1))
     have qq105 := Tropic.Lin.rzPlus _ _ _ qq100 _ (Tropic.Lin.rzPlus _ _ _ qq103 _ qq104)
     have qq106 := Tropic.Lin.rzPlus _ _ _ qq90 _ (Tropic.Lin.rzPlus _ _ _ qq97 _ qq105)
     have qq107 := Tropic.Lin.ofZero _ _ true qq13 _ (Tropic.Lin.rzPlus _ _ _ qq76 _ qq106)
     let qq110 : ℝ := Tropic.Op.sub Mist.kit qq2 qq9
     have qq114 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq5 qq4)) (Tropic.Op.leSub Mist.kit qq5 qq4) (chord_le (prod X Y) w p q)
     have qq116 := fun (qq113 : ¬Tropic.Good Mist.kit true false qq4) => Mist.Rule.bridge_np qq5 qq4 true qq114 qq113 (chord_nonneg (prod X Y) w p q)
     have qq117 := Tropic.Step.prod_sign Mist.kit qq4 qq5 qq9 (@Eq.refl ℝ qq9) false false (Classical.byContradiction qq116) (chord_nonneg (prod X Y) w p q)
     have qq118 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq2 qq4)) (Tropic.Op.leSub Mist.kit qq2 qq4) (chord_le X w p.1 q.1)
     have qq128 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) qq15
     have qq129 := @Iff.mp (1 ≤ qq15) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) qq15)) qq128 (one_le_size Y w p.2)
     have qq132 := fun (qq127 : Tropic.Good Mist.kit false false qq30) => have qq130 := (@Iff.mp (Tropic.Good Mist.kit true true qq30) (Tropic.Good Mist.kit true true qq15) (Mist.Rule.eq_sign _ _ true (Peak.eq hj))
       (Tropic.Step.of_zero Mist.kit qq30 true qq127) :); have qq131 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) qq15 true qq129 qq130 :); (Tropic.Step.pos_one _ qq131 :)
     have qq134 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) qq14
     have qq135 := @Iff.mp (1 ≤ qq14) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) qq14)) qq134 (one_le_size X w p.1)
     have qq138 := fun (qq133 : Tropic.Good Mist.kit false false qq39) => have qq136 := (@Iff.mp (Tropic.Good Mist.kit true true qq39) (Tropic.Good Mist.kit true true qq14) (Mist.Rule.eq_sign _ _ true (sup_coord X w p.1))
       (Tropic.Step.of_zero Mist.kit qq39 true qq133) :); have qq137 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) qq14 true qq135 qq136 :); (Tropic.Step.pos_one _ qq137 :)
     have qq139 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) qq27
     have qq140 := @Iff.mp (Tropic.Good Mist.kit true false qq31) (Tropic.Good Mist.kit true false qq41) (Mist.Rule.eq_sign _ _ false qq102) qq139
     have qq143 := fun (qq126 : Tropic.Good Mist.kit false false qq31) => have qq141 := (@Iff.mp (Tropic.Good Mist.kit true true qq31) (Tropic.Good Mist.kit true true qq41) (Mist.Rule.eq_sign _ _ true qq102)
       (Tropic.Step.of_zero Mist.kit qq31 true qq126) :); (Tropic.Step.prod_nz Mist.kit qq30 qq39 qq41 rfl qq132 qq138 (Tropic.Step.sign_zero _ _ qq140 qq141) :)
     have qq144 := Tropic.Step.prod_sign Mist.kit qq2 qq31 qq33 rfl false false (chord_nonneg X w p.1 q.1) qq139
     have qq145 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (X.coord p.1)
     have qq146 := @Iff.mp (Tropic.Good Mist.kit true false qq39) (Tropic.Good Mist.kit true false qq14) (Mist.Rule.eq_sign _ _ false (sup_coord X w p.1)) qq145
     have qq147 := @Iff.mp (Tropic.Good Mist.kit true false qq30) (Tropic.Good Mist.kit true false qq15) (Mist.Rule.eq_sign _ _ false (Peak.eq hj)) (@And.left _ _ (@Mist.Abs.basic _ _ _ qq26))
     have qq148 := Tropic.Step.prod_sign _ _ _ qq17 (@Eq.refl ℝ qq17) _ _ qq146 qq147
     have qq150 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq24 qq21)) (Tropic.Op.leSub Mist.kit qq24 qq21) hc
     have qq151 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq28 qq24)) (Tropic.Op.leSub Mist.kit qq28 qq24) h
     have qq154 := chord_le_sub X w p.1 q.1 qq26 (c * Y.coord q.2 j)
     have qq155 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq33 qq36)) (Tropic.Op.leSub Mist.kit qq33 qq36) qq154
     have qq204 := Tropic.Step.prod_nz Mist.kit qq30 qq39 qq41 rfl qq132 qq138
     have qq205 := Tropic.Step.of_zero Mist.kit qq43 true (Mist.Rule.log_mul _ _ _ rfl qq204)
     have qq206 := Tropic.Lin.ofGood Mist.kit qq44 true qq13 true qq43 (Tropic.Pack.spot (Nat.pow 65 30)) qq98 qq205
     have qq214 := fun (qq1 : ¬qq2 ≤ qq4 * qq5) => have qq112 := (fun (qq109 : Tropic.Good Mist.kit true true qq110) => have qq111 := (@Iff.mpr _ (Tropic.Good Mist.kit true true qq110) (Tropic.Op.leSub Mist.kit qq2 qq9) qq109 :);
       (qq1 qq111 :) :); have qq121 := (fun (qq108 : Tropic.Good Mist.kit false false qq4) => have qq119 := (Mist.Rule.bridge_nn qq2 qq4 true qq118 (Tropic.Step.of_zero Mist.kit qq4 true qq108) :);
       (Mist.Rule.bridge_pn qq2 qq9 false qq112 qq117 qq119 :) :); have qq125 := (fun (qq123 : Tropic.Good Mist.kit false false qq2) => Mist.Rule.bridge_pn qq2 qq9 false qq112 qq117 (Tropic.Step.of_zero Mist.kit qq2 true qq123) :);
       have qq158 := (fun (qq122 : Tropic.Good Mist.kit false false qq5) => have qq149 := (Tropic.Step.prod_sign _ _ _ qq21 rfl _ false (Tropic.Step.of_zero Mist.kit qq5 true qq122) qq148 :);
       have qq152 := (Mist.Rule.bridge_nn qq28 qq24 true qq151 (Mist.Rule.bridge_nn qq24 qq21 true qq150 qq149) :); have qq153 := (Tropic.Step.prod_sign Mist.kit qq4 qq28 qq36 (@Eq.refl ℝ qq36) false true
       (Classical.byContradiction qq116) qq152 :); have qq156 := (Tropic.Step.sign_zero _ _ qq144 (Mist.Rule.bridge_nn qq33 qq36 true qq155 qq153) :); (Tropic.Step.prod_nz Mist.kit qq2 qq31 qq33 rfl qq125 qq143 qq156 :) :);
       have qq159 := (Tropic.Step.prod_nz Mist.kit qq4 qq5 qq9 rfl qq121 qq158 :); have qq160 := (Tropic.Step.of_zero Mist.kit qq11 true (Mist.Rule.log_mul _ _ _ rfl qq159) :); have qq161 := (Tropic.Lin.plus _ _ _ _ _ qq107
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))) (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq46 qq160) :); have qq168 := (fun (qq162 : Tropic.Good Mist.kit false false qq17) =>
       have qq163 := (Tropic.Step.prod_sign Mist.kit qq5 qq17 qq21 (@Eq.refl ℝ qq21) false true (chord_nonneg (prod X Y) w p q) (Tropic.Step.of_zero Mist.kit qq17 true qq162) :); have qq164 := (Mist.Rule.bridge_nn qq28 qq24 true qq151
       (Mist.Rule.bridge_nn qq24 qq21 true qq150 qq163) :); have qq165 := (Tropic.Step.prod_sign Mist.kit qq4 qq28 qq36 (@Eq.refl ℝ qq36) false true (Classical.byContradiction qq116) qq164 :); have qq166 := (Tropic.Step.sign_zero _ _ qq144
       (Mist.Rule.bridge_nn qq33 qq36 true qq155 qq165) :); (Tropic.Step.prod_nz Mist.kit qq2 qq31 qq33 rfl qq125 qq143 qq166 :) :); have qq169 := (Tropic.Step.of_zero Mist.kit qq19 false (Mist.Rule.log_mul _ _ _ rfl qq168) :);
       have qq170 := (Tropic.Lin.ofGood Mist.kit qq44 true qq13 false qq19 (Tropic.Pack.spot (Nat.pow 65 10)) qq62 qq169 :); have qq171 := (Tropic.Step.prod_nz Mist.kit qq5 qq17 qq21 rfl qq158 qq168 :);
       have qq172 := (Tropic.Step.of_zero Mist.kit qq23 false (Mist.Rule.log_mul _ _ _ rfl qq171) :); have qq173 := (Tropic.Lin.ofGood Mist.kit qq44 true qq13 false qq23 (Tropic.Pack.spot (Nat.pow 65 13)) qq65 qq172 :); have qq178 := (fun
       (qq174 : Tropic.Good Mist.kit true true qq24) => have qq175 := (Tropic.Step.prod_sign Mist.kit qq4 qq28 qq36 (@Eq.refl ℝ qq36) false true (Classical.byContradiction qq116) (Mist.Rule.bridge_nn qq28 qq24 true qq151 qq174) :);
       have qq176 := (Tropic.Step.sign_zero _ _ qq144 (Mist.Rule.bridge_nn qq33 qq36 true qq155 qq175) :); (Tropic.Step.prod_nz Mist.kit qq2 qq31 qq33 rfl qq125 qq143 qq176 :) :); have qq179 := (Tropic.Lin.ofGood _ _ true qq13 true _ _ qq70
       (Mist.Rule.bridge_lr qq24 qq21 false qq150 qq178) :); have qq180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 65 13)) qq173 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 15))) qq179 :);
       have qq181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 65 10)) qq170 _ qq180 :); have qq186 := (fun (qq182 : Tropic.Good Mist.kit true true qq28) => have qq183 := (Tropic.Step.prod_sign _ _ _ qq36 rfl _ _
       (Classical.byContradiction qq116) qq182 :); have qq184 := (Tropic.Step.sign_zero _ _ qq144 (Mist.Rule.bridge_nn qq33 qq36 true qq155 qq183) :); (Tropic.Step.prod_nz Mist.kit qq2 qq31 qq33 rfl qq125 qq143 qq184 :) :);
       have qq187 := (Tropic.Lin.ofGood _ _ true qq13 true _ _ qq73 (Mist.Rule.bridge_lr qq28 qq24 false qq151 qq186) :); have qq188 := (Tropic.Step.prod_nz Mist.kit qq2 qq31 qq33 rfl qq125 qq143 :);
       have qq189 := (Tropic.Step.of_zero Mist.kit qq35 true (Mist.Rule.log_mul _ _ _ rfl qq188) :); have qq190 := (Tropic.Lin.ofGood Mist.kit qq44 true qq13 true qq35 (Tropic.Pack.spot (Nat.pow 65 22)) qq85 qq189 :);
       have qq191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 17))) qq187 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 22))) qq190 :); have qq196 := (fun (qq192 : Tropic.Good Mist.kit false false qq28) =>
       have qq193 := (Tropic.Step.prod_sign _ _ _ qq36 rfl _ _ (Classical.byContradiction qq116) (Tropic.Step.of_zero Mist.kit qq28 true qq192) :); have qq194 := (Tropic.Step.sign_zero _ _ qq144
       (Mist.Rule.bridge_nn qq33 qq36 true qq155 qq193) :); (Tropic.Step.prod_nz Mist.kit qq2 qq31 qq33 rfl qq125 qq143 qq194 :) :); have qq197 := (Tropic.Step.prod_nz Mist.kit qq4 qq28 qq36 rfl qq121 qq196 :);
       have qq198 := (Tropic.Step.of_zero Mist.kit qq38 false (Mist.Rule.log_mul _ _ _ rfl qq197) :); have qq199 := (Tropic.Lin.ofGood Mist.kit qq44 true qq13 false qq38 (Tropic.Pack.spot (Nat.pow 65 25)) qq79 qq198 :); have qq202 := (fun
       (qq200 : Tropic.Good Mist.kit true true qq33) => Tropic.Step.prod_nz Mist.kit qq2 qq31 qq33 rfl qq125 qq143 (Tropic.Step.sign_zero _ _ qq144 qq200) :); have qq203 := (Tropic.Lin.ofGood _ _ true qq13 true _ _ qq91
       (Mist.Rule.bridge_lr qq33 qq36 false qq155 qq202) :); have qq207 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 27))) qq203 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 30))) qq206 :);
       have qq208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 65 25)) qq199 _ qq207 :); have qq209 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq161 _ qq181) _ (Tropic.Lin.plus _ _ _ _ _ qq191 _ qq208) :);
       have qq212 := (fun (qq210 : Tropic.Good Mist.kit true true qq9) => Tropic.Step.prod_nz Mist.kit qq4 qq5 qq9 rfl qq121 qq158 (Tropic.Step.sign_zero _ _ qq117 qq210) :);
       (Tropic.Lin.finish Mist.kit qq44 true qq13 true (Tropic.Pack.spot (Nat.pow 65 5)) (@Tropic.spot_intro _ _ 5 _ 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 0)) (Tropic.Pack.spot (Nat.pow 65 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 2))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 3)) (Tropic.Pack.spot (Nat.pow 65 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 65 5)) (Tropic.Pack.spot (Nat.pow 65 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 7)) (Tropic.Pack.spot (Nat.pow 65 8)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 10)) (Tropic.Pack.spot (Nat.pow 65 11)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 1)) (Tropic.Pack.spot (Nat.pow 65 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 12)))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 13)) (Tropic.Pack.spot (Nat.pow 65 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 12))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 15)) (Tropic.Pack.spot (Nat.pow 65 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 65 17)) (Tropic.Pack.spot (Nat.pow 65 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 18)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 19))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 6)) (Tropic.Pack.spot (Nat.pow 65 20))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 65 21)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 22)) (Tropic.Pack.spot (Nat.pow 65 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 21)))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 0)) (Tropic.Pack.spot (Nat.pow 65 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 24)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 65 25)) (Tropic.Pack.spot (Nat.pow 65 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 24)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 65 27)) (Tropic.Pack.spot (Nat.pow 65 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 23)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 19)) (Tropic.Pack.spot
          (Nat.pow 65 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 29)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 30)) (Tropic.Pack.spot (Nat.pow 65 31))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 65 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 31)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 28))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 7))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 10)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 13))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 22)))) (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 65 25)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 30))))))) qq209 0 (@Tropic.checked _ qq44 _ 65 rfl rfl)
          (Mist.Rule.bridge_s qq2 qq9 false qq112 qq212) :)
     exact Classical.byContradiction qq214)
  · obtain ⟨i, hi⟩ := X.exists_peak w p.1
    have h : w.sup (X.coord p.1 i • Y.coord p.2 - (c * X.coord q.1 i) • Y.coord q.2) ≤
        w.sup ((X.prod Y).coord p - c • (X.prod Y).coord q) := by
      refine w.sup_le (w.sup_nonneg _) fun j => ?_
      refine le_trans ?_ (w.le_sup _ (toLex (i,j)))
      simp [prod, segre, mul_assoc]
    (set_option backward.isDefEq.respectTransparency false in
     let qq2 := chord Y w p.2 q.2
     have qq3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let qq4 := World.loss w 2
     let qq5 := chord (prod X Y) w p q
     let qq6 := Real.log qq4
     let qq7 := Real.log qq5
     let qq8 : ℝ := Tropic.Op.add Mist.kit qq6 qq7
     let qq9 : ℝ := Tropic.Op.mul Mist.kit qq4 qq5
     let qq10 := Real.log qq9
     let qq11 : ℝ := Tropic.Op.sub Mist.kit qq8 qq10
     let qq12 := Real.log qq2
     let qq13 : ℝ := Tropic.Op.sub Mist.kit qq12 qq10
     let qq14 := size X w p.1
     let qq15 := size Y w p.2
     let qq16 : ℝ := Tropic.Op.add Mist.kit (Real.log qq14) (Real.log qq15)
     let qq17 : ℝ := Tropic.Op.mul Mist.kit qq14 qq15
     let qq18 := Real.log qq17
     let qq19 : ℝ := Tropic.Op.sub Mist.kit qq16 qq18
     let qq20 : ℝ := Tropic.Op.add Mist.kit qq7 qq18
     let qq21 : ℝ := Tropic.Op.mul Mist.kit qq5 qq17
     let qq22 := Real.log qq21
     let qq23 : ℝ := Tropic.Op.sub Mist.kit qq20 qq22
     let qq24 := World.sup w ((prod X Y).coord p - c • (prod X Y).coord q)
     let qq25 := Real.log qq24
     let qq26 := X.coord p.1 i
     let qq27 := qq26 • Y.coord p.2
     let qq28 := World.sup w (qq27 - (c * X.coord q.1 i) • Y.coord q.2)
     let qq29 := Real.log qq28
     let qq30 := DFunLike.coe (World.v w) qq26
     let qq31 := World.sup w qq27
     let qq32 := Real.log qq31
     let qq33 : ℝ := Tropic.Op.mul Mist.kit qq2 qq31
     let qq34 := Real.log qq33
     let qq35 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit qq12 qq32) qq34
     let qq36 : ℝ := Tropic.Op.mul Mist.kit qq4 qq28
     let qq37 := Real.log qq36
     let qq38 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit qq6 qq29) qq37
     let qq39 := World.sup w (Y.coord p.2)
     let qq40 : ℝ := Tropic.Op.add Mist.kit (Real.log qq30) (Real.log qq39)
     let qq41 : ℝ := Tropic.Op.mul Mist.kit qq30 qq39
     let qq42 := Real.log qq41
     let qq43 : ℝ := Tropic.Op.sub Mist.kit qq40 qq42
     let qq44 : (Tropic.Basis Mist.kit) := { base := 65, env := Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => qq6) fun h => qq7) (Tropic.fork Mist.kit 2
                                               (fun h => qq8) fun h => qq11)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => qq10) fun h => qq13) (Tropic.fork Mist.kit 6 (fun h => qq12) fun h => Real.log qq14)))
                                               (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Real.log qq15) fun h => qq16) (Tropic.fork Mist.kit 10 (fun h => qq19) fun h => qq18))
                                               (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => qq20) fun h => qq23) (Tropic.fork Mist.kit 14 (fun h => qq22) fun h => Tropic.Op.sub Mist.kit qq25 qq22)))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => qq25) fun h => Tropic.Op.sub Mist.kit qq29 qq25) (Tropic.fork Mist.kit 18 (fun h => qq29) fun h => Real.log qq30)) (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => qq32) fun h => Tropic.Op.add Mist.kit qq12 qq32) (Tropic.fork Mist.kit 22 (fun h => qq35) fun h => qq34))) (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h =>
       Tropic.Op.add Mist.kit qq6 qq29) fun h => qq38) (Tropic.fork Mist.kit 26 (fun h => qq37) fun h => Tropic.Op.sub Mist.kit qq34 qq37)) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => Real.log qq39) fun h => qq40)
       (Tropic.fork Mist.kit 30 (fun h => qq43) fun h => qq42)))) }
     have qq45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq44 0 qq6 65 rfl rfl) _ _ (Tropic.spot_intro Mist.kit qq44 1 qq7 65 rfl rfl) _ _ (Tropic.spot_intro Mist.kit qq44 2 qq8 65 rfl rfl) (@Eq.refl ℝ qq8)
     have qq46 := Tropic.spot_intro Mist.kit qq44 3 qq11 65 rfl rfl
     have qq47 := Tropic.spot_intro Mist.kit qq44 4 qq10 65 rfl rfl
     have qq48 := Tropic.Lin.radd Mist.kit qq44 qq11 (Tropic.Pack.spot (Nat.pow 65 3)) qq46 qq10 (Tropic.Pack.spot (Nat.pow 65 4)) qq47 qq8 (Tropic.Pack.spot (Nat.pow 65 2)) (Tropic.spot_intro Mist.kit qq44 2 qq8 65 rfl rfl)
       (Tropic.Op.subRow Mist.kit qq8 qq10)
     have qq49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq45) _ qq48
     have qq50 := Tropic.spot_intro Mist.kit qq44 7 (Real.log qq14) 65 rfl rfl
     have qq51 := Tropic.spot_intro Mist.kit qq44 8 (Real.log qq15) 65 rfl rfl
     have qq52 := Tropic.spot_intro Mist.kit qq44 9 qq16 65 rfl rfl
     have qq53 := Tropic.Lin.radd _ _ _ _ qq50 _ _ qq51 _ _ qq52 (@Eq.refl ℝ qq16)
     have qq54 := Tropic.spot_intro Mist.kit qq44 5 qq13 65 rfl rfl
     have qq55 := Tropic.spot_intro Mist.kit qq44 6 qq12 65 rfl rfl
     have qq56 := Tropic.Lin.radd _ _ _ _ qq54 _ _ qq47 _ _ qq55 (Tropic.Op.subRow Mist.kit qq12 qq10)
     have qq57 := Tropic.Lin.rzNeg Mist.kit qq44 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 5)) (Tropic.Pack.spot (Nat.pow 65 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 6)))) qq56
     have qq58 := Tropic.Lin.rzPlus _ _ _ qq49 _ (Tropic.Lin.rzPlus _ _ _ qq57 _ qq53)
     have qq59 := Tropic.spot_intro Mist.kit qq44 11 qq18 65 rfl rfl
     have qq60 := Tropic.spot_intro Mist.kit qq44 12 qq20 65 rfl rfl
     have qq61 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq44 1 qq7 65 rfl rfl) _ _ qq59 _ _ qq60 rfl
     have qq62 := Tropic.spot_intro Mist.kit qq44 10 qq19 65 rfl rfl
     have qq63 := Tropic.Lin.radd _ _ _ _ qq62 _ _ qq59 _ _ qq52 (Tropic.Op.subRow Mist.kit qq16 qq18)
     have qq64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ qq63) _ qq61
     have qq65 := Tropic.spot_intro Mist.kit qq44 13 qq23 65 rfl rfl
     have qq66 := Tropic.spot_intro Mist.kit qq44 14 qq22 65 rfl rfl
     have qq67 := Tropic.Lin.radd Mist.kit qq44 qq23 (Tropic.Pack.spot (Nat.pow 65 13)) qq65 qq22 (Tropic.Pack.spot (Nat.pow 65 14)) qq66 qq20 (Tropic.Pack.spot (Nat.pow 65 12)) qq60 (Tropic.Op.subRow Mist.kit qq20 qq22)
     have qq68 := Tropic.Lin.rzNeg Mist.kit qq44 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 13)) (Tropic.Pack.spot (Nat.pow 65 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 12)))) qq67
     have qq69 := Tropic.spot_intro Mist.kit qq44 16 qq25 65 rfl rfl
     have qq70 := Tropic.spot_intro Mist.kit qq44 15 (Tropic.Op.sub Mist.kit qq25 qq22) 65 rfl rfl
     have qq71 := Tropic.Lin.radd _ _ _ _ qq70 _ _ qq66 _ _ qq69 (Tropic.Op.subRow Mist.kit qq25 qq22)
     have qq72 := Tropic.spot_intro Mist.kit qq44 18 qq29 65 rfl rfl
     have qq73 := Tropic.spot_intro Mist.kit qq44 17 (Tropic.Op.sub Mist.kit qq29 qq25) 65 rfl rfl
     have qq74 := Tropic.Lin.radd _ _ _ _ qq73 _ _ qq69 _ _ qq72 (Tropic.Op.subRow Mist.kit qq29 qq25)
     have qq75 := Tropic.Lin.rzPlus _ _ _ qq68 _ (Tropic.Lin.rzPlus _ _ _ qq71 _ qq74)
     have qq76 := Tropic.Lin.rzPlus _ _ _ qq58 _ (Tropic.Lin.rzPlus _ _ _ qq64 _ qq75)
     have qq77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ qq44 _ _ (@Tropic.spot_intro _ qq44 19 _ 65 rfl rfl) _ _ qq50 (@Mist.Rule.eq_log qq30 qq14 (@Peak.eq X w _ i hi))) _ (@Tropic.Lin.rzNeg _ qq44 _
       (@Tropic.Lin.radd _ qq44 qq12 _ qq55 qq32 _ (@Tropic.spot_intro _ qq44 20 qq32 65 rfl rfl) _ _ (@Tropic.spot_intro _ qq44 21 _ 65 rfl rfl) rfl))
     have qq78 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit qq44 0 qq6 65 rfl rfl) _ _ qq72 _ _ (@Tropic.spot_intro _ qq44 24 _ 65 rfl rfl) rfl
     have qq79 := Tropic.spot_intro Mist.kit qq44 25 qq38 65 rfl rfl
     have qq80 := Tropic.spot_intro Mist.kit qq44 26 qq37 65 rfl rfl
     have qq81 := Tropic.spot_intro Mist.kit qq44 24 (Tropic.Op.add Mist.kit qq6 qq29) 65 rfl rfl
     have qq82 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit qq6 qq29) qq37
     have qq83 := Tropic.Lin.radd _ _ _ _ qq79 _ _ qq80 _ _ qq81 qq82
     have qq84 := Tropic.Lin.rzPlus _ _ _ qq78 _ (Tropic.Lin.rzNeg _ _ _ qq83)
     have qq85 := Tropic.spot_intro Mist.kit qq44 22 qq35 65 rfl rfl
     have qq86 := Tropic.spot_intro Mist.kit qq44 23 qq34 65 rfl rfl
     have qq87 := Tropic.spot_intro Mist.kit qq44 21 (Tropic.Op.add Mist.kit qq12 qq32) 65 rfl rfl
     have qq88 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit qq12 qq32) qq34
     have qq89 := Tropic.Lin.radd _ _ _ _ qq85 _ _ qq86 _ _ qq87 qq88
     have qq90 := Tropic.Lin.rzPlus _ _ _ qq77 _ (Tropic.Lin.rzPlus _ _ _ qq89 _ qq84)
     have qq91 := Tropic.spot_intro Mist.kit qq44 27 (Tropic.Op.sub Mist.kit qq34 qq37) 65 rfl rfl
     have qq92 := Tropic.Lin.radd _ _ _ _ qq91 _ _ qq80 _ _ qq86 (Tropic.Op.subRow Mist.kit qq34 qq37)
     have qq93 := Tropic.spot_intro Mist.kit qq44 28 (Real.log qq39) 65 rfl rfl
     have qq94 := Tropic.spot_intro Mist.kit qq44 29 qq40 65 rfl rfl
     have qq95 := Tropic.spot_intro Mist.kit qq44 19 (Real.log qq30) 65 rfl rfl
     have qq96 := Tropic.Lin.radd _ _ _ _ qq95 _ _ qq93 _ _ qq94 (@Eq.refl ℝ qq40)
     have qq97 := Tropic.Lin.rzPlus _ _ _ qq92 _ (Tropic.Lin.rzNeg _ _ _ qq96)
     have qq98 := Tropic.spot_intro Mist.kit qq44 30 qq43 65 rfl rfl
     have qq99 := Tropic.spot_intro Mist.kit qq44 31 qq42 65 rfl rfl
     have qq100 := Tropic.Lin.radd _ _ _ _ qq98 _ _ qq99 _ _ qq94 (Tropic.Op.subRow Mist.kit qq40 qq42)
     have qq101 := Tropic.spot_intro Mist.kit qq44 20 qq32 65 rfl rfl
     have qq102 := @World.sup_smul w _ (@Finite.of_fintype Y.ι Y.fin) qq26 (Y.coord p.2)
     have qq103 := Tropic.Lin.req Mist.kit qq44 qq32 (Tropic.Pack.spot (Nat.pow 65 20)) qq101 qq42 (Tropic.Pack.spot (Nat.pow 65 31)) qq99 (Mist.Rule.eq_log _ _ qq102)
     have qq104 := Tropic.Lin.req _ _ _ _ qq93 _ _ qq51 (Mist.Rule.eq_log _ _ (sup_coord Y w p.2))
     have qq105 := Tropic.Lin.rzPlus _ _ _ qq100 _ (Tropic.Lin.rzPlus _ _ _ qq103 _ qq104)
     have qq106 := Tropic.Lin.rzPlus _ _ _ qq90 _ (Tropic.Lin.rzPlus _ _ _ qq97 _ qq105)
     have qq107 := Tropic.Lin.ofZero _ _ true qq13 _ (Tropic.Lin.rzPlus _ _ _ qq76 _ qq106)
     let qq110 : ℝ := Tropic.Op.sub Mist.kit qq2 qq9
     have qq114 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq5 qq4)) (Tropic.Op.leSub Mist.kit qq5 qq4) (chord_le (prod X Y) w p q)
     have qq116 := fun (qq113 : ¬Tropic.Good Mist.kit true false qq4) => Mist.Rule.bridge_np qq5 qq4 true qq114 qq113 (chord_nonneg (prod X Y) w p q)
     have qq117 := Tropic.Step.prod_sign Mist.kit qq4 qq5 qq9 (@Eq.refl ℝ qq9) false false (Classical.byContradiction qq116) (chord_nonneg (prod X Y) w p q)
     have qq118 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq2 qq4)) (Tropic.Op.leSub Mist.kit qq2 qq4) (chord_le Y w p.2 q.2)
     have qq128 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) qq14
     have qq129 := @Iff.mp (1 ≤ qq14) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) qq14)) qq128 (one_le_size X w p.1)
     have qq132 := fun (qq127 : Tropic.Good Mist.kit false false qq30) => have qq130 := (@Iff.mp (Tropic.Good Mist.kit true true qq30) (Tropic.Good Mist.kit true true qq14) (Mist.Rule.eq_sign _ _ true (Peak.eq hi))
       (Tropic.Step.of_zero Mist.kit qq30 true qq127) :); have qq131 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) qq14 true qq129 qq130 :); (Tropic.Step.pos_one _ qq131 :)
     have qq134 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) qq15
     have qq135 := @Iff.mp (1 ≤ qq15) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) qq15)) qq134 (one_le_size Y w p.2)
     have qq138 := fun (qq133 : Tropic.Good Mist.kit false false qq39) => have qq136 := (@Iff.mp (Tropic.Good Mist.kit true true qq39) (Tropic.Good Mist.kit true true qq15) (Mist.Rule.eq_sign _ _ true (sup_coord Y w p.2))
       (Tropic.Step.of_zero Mist.kit qq39 true qq133) :); have qq137 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) qq15 true qq135 qq136 :); (Tropic.Step.pos_one _ qq137 :)
     have qq139 := @World.sup_nonneg w _ (@Finite.of_fintype Y.ι Y.fin) qq27
     have qq140 := @Iff.mp (Tropic.Good Mist.kit true false qq31) (Tropic.Good Mist.kit true false qq41) (Mist.Rule.eq_sign _ _ false qq102) qq139
     have qq143 := fun (qq126 : Tropic.Good Mist.kit false false qq31) => have qq141 := (@Iff.mp (Tropic.Good Mist.kit true true qq31) (Tropic.Good Mist.kit true true qq41) (Mist.Rule.eq_sign _ _ true qq102)
       (Tropic.Step.of_zero Mist.kit qq31 true qq126) :); (Tropic.Step.prod_nz Mist.kit qq30 qq39 qq41 rfl qq132 qq138 (Tropic.Step.sign_zero _ _ qq140 qq141) :)
     have qq144 := Tropic.Step.prod_sign Mist.kit qq2 qq31 qq33 rfl false false (chord_nonneg Y w p.2 q.2) qq139
     have qq145 := @Iff.mp (Tropic.Good Mist.kit true false qq30) (Tropic.Good Mist.kit true false qq14) (Mist.Rule.eq_sign _ _ false (Peak.eq hi)) (@And.left _ _ (@Mist.Abs.basic _ _ _ qq26))
     have qq146 := @World.sup_nonneg w _ (@Finite.of_fintype Y.ι Y.fin) (Y.coord p.2)
     have qq147 := @Iff.mp (Tropic.Good Mist.kit true false qq39) (Tropic.Good Mist.kit true false qq15) (Mist.Rule.eq_sign _ _ false (sup_coord Y w p.2)) qq146
     have qq148 := Tropic.Step.prod_sign _ _ _ qq17 (@Eq.refl ℝ qq17) _ _ qq145 qq147
     have qq150 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq24 qq21)) (Tropic.Op.leSub Mist.kit qq24 qq21) hc
     have qq151 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq28 qq24)) (Tropic.Op.leSub Mist.kit qq28 qq24) h
     have qq154 := chord_le_sub Y w p.2 q.2 qq26 (c * X.coord q.1 i)
     have qq155 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit qq33 qq36)) (Tropic.Op.leSub Mist.kit qq33 qq36) qq154
     have qq204 := Tropic.Step.prod_nz Mist.kit qq30 qq39 qq41 rfl qq132 qq138
     have qq205 := Tropic.Step.of_zero Mist.kit qq43 true (Mist.Rule.log_mul _ _ _ rfl qq204)
     have qq206 := Tropic.Lin.ofGood Mist.kit qq44 true qq13 true qq43 (Tropic.Pack.spot (Nat.pow 65 30)) qq98 qq205
     have qq214 := fun (qq1 : ¬qq2 ≤ qq4 * qq5) => have qq112 := (fun (qq109 : Tropic.Good Mist.kit true true qq110) => have qq111 := (@Iff.mpr _ (Tropic.Good Mist.kit true true qq110) (Tropic.Op.leSub Mist.kit qq2 qq9) qq109 :);
       (qq1 qq111 :) :); have qq121 := (fun (qq108 : Tropic.Good Mist.kit false false qq4) => have qq119 := (Mist.Rule.bridge_nn qq2 qq4 true qq118 (Tropic.Step.of_zero Mist.kit qq4 true qq108) :);
       (Mist.Rule.bridge_pn qq2 qq9 false qq112 qq117 qq119 :) :); have qq125 := (fun (qq123 : Tropic.Good Mist.kit false false qq2) => Mist.Rule.bridge_pn qq2 qq9 false qq112 qq117 (Tropic.Step.of_zero Mist.kit qq2 true qq123) :);
       have qq158 := (fun (qq122 : Tropic.Good Mist.kit false false qq5) => have qq149 := (Tropic.Step.prod_sign _ _ _ qq21 rfl _ false (Tropic.Step.of_zero Mist.kit qq5 true qq122) qq148 :);
       have qq152 := (Mist.Rule.bridge_nn qq28 qq24 true qq151 (Mist.Rule.bridge_nn qq24 qq21 true qq150 qq149) :); have qq153 := (Tropic.Step.prod_sign Mist.kit qq4 qq28 qq36 (@Eq.refl ℝ qq36) false true
       (Classical.byContradiction qq116) qq152 :); have qq156 := (Tropic.Step.sign_zero _ _ qq144 (Mist.Rule.bridge_nn qq33 qq36 true qq155 qq153) :); (Tropic.Step.prod_nz Mist.kit qq2 qq31 qq33 rfl qq125 qq143 qq156 :) :);
       have qq159 := (Tropic.Step.prod_nz Mist.kit qq4 qq5 qq9 rfl qq121 qq158 :); have qq160 := (Tropic.Step.of_zero Mist.kit qq11 true (Mist.Rule.log_mul _ _ _ rfl qq159) :); have qq161 := (Tropic.Lin.plus _ _ _ _ _ qq107
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3))) (Tropic.Lin.ofGood _ _ _ qq13 _ _ _ qq46 qq160) :); have qq168 := (fun (qq162 : Tropic.Good Mist.kit false false qq17) =>
       have qq163 := (Tropic.Step.prod_sign Mist.kit qq5 qq17 qq21 (@Eq.refl ℝ qq21) false true (chord_nonneg (prod X Y) w p q) (Tropic.Step.of_zero Mist.kit qq17 true qq162) :); have qq164 := (Mist.Rule.bridge_nn qq28 qq24 true qq151
       (Mist.Rule.bridge_nn qq24 qq21 true qq150 qq163) :); have qq165 := (Tropic.Step.prod_sign Mist.kit qq4 qq28 qq36 (@Eq.refl ℝ qq36) false true (Classical.byContradiction qq116) qq164 :); have qq166 := (Tropic.Step.sign_zero _ _ qq144
       (Mist.Rule.bridge_nn qq33 qq36 true qq155 qq165) :); (Tropic.Step.prod_nz Mist.kit qq2 qq31 qq33 rfl qq125 qq143 qq166 :) :); have qq169 := (Tropic.Step.of_zero Mist.kit qq19 false (Mist.Rule.log_mul _ _ _ rfl qq168) :);
       have qq170 := (Tropic.Lin.ofGood Mist.kit qq44 true qq13 false qq19 (Tropic.Pack.spot (Nat.pow 65 10)) qq62 qq169 :); have qq171 := (Tropic.Step.prod_nz Mist.kit qq5 qq17 qq21 rfl qq158 qq168 :);
       have qq172 := (Tropic.Step.of_zero Mist.kit qq23 false (Mist.Rule.log_mul _ _ _ rfl qq171) :); have qq173 := (Tropic.Lin.ofGood Mist.kit qq44 true qq13 false qq23 (Tropic.Pack.spot (Nat.pow 65 13)) qq65 qq172 :); have qq178 := (fun
       (qq174 : Tropic.Good Mist.kit true true qq24) => have qq175 := (Tropic.Step.prod_sign Mist.kit qq4 qq28 qq36 (@Eq.refl ℝ qq36) false true (Classical.byContradiction qq116) (Mist.Rule.bridge_nn qq28 qq24 true qq151 qq174) :);
       have qq176 := (Tropic.Step.sign_zero _ _ qq144 (Mist.Rule.bridge_nn qq33 qq36 true qq155 qq175) :); (Tropic.Step.prod_nz Mist.kit qq2 qq31 qq33 rfl qq125 qq143 qq176 :) :); have qq179 := (Tropic.Lin.ofGood _ _ true qq13 true _ _ qq70
       (Mist.Rule.bridge_lr qq24 qq21 false qq150 qq178) :); have qq180 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 65 13)) qq173 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 15))) qq179 :);
       have qq181 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 65 10)) qq170 _ qq180 :); have qq186 := (fun (qq182 : Tropic.Good Mist.kit true true qq28) => have qq183 := (Tropic.Step.prod_sign _ _ _ qq36 rfl _ _
       (Classical.byContradiction qq116) qq182 :); have qq184 := (Tropic.Step.sign_zero _ _ qq144 (Mist.Rule.bridge_nn qq33 qq36 true qq155 qq183) :); (Tropic.Step.prod_nz Mist.kit qq2 qq31 qq33 rfl qq125 qq143 qq184 :) :);
       have qq187 := (Tropic.Lin.ofGood _ _ true qq13 true _ _ qq73 (Mist.Rule.bridge_lr qq28 qq24 false qq151 qq186) :); have qq188 := (Tropic.Step.prod_nz Mist.kit qq2 qq31 qq33 rfl qq125 qq143 :);
       have qq189 := (Tropic.Step.of_zero Mist.kit qq35 true (Mist.Rule.log_mul _ _ _ rfl qq188) :); have qq190 := (Tropic.Lin.ofGood Mist.kit qq44 true qq13 true qq35 (Tropic.Pack.spot (Nat.pow 65 22)) qq85 qq189 :);
       have qq191 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 17))) qq187 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 22))) qq190 :); have qq196 := (fun (qq192 : Tropic.Good Mist.kit false false qq28) =>
       have qq193 := (Tropic.Step.prod_sign _ _ _ qq36 rfl _ _ (Classical.byContradiction qq116) (Tropic.Step.of_zero Mist.kit qq28 true qq192) :); have qq194 := (Tropic.Step.sign_zero _ _ qq144
       (Mist.Rule.bridge_nn qq33 qq36 true qq155 qq193) :); (Tropic.Step.prod_nz Mist.kit qq2 qq31 qq33 rfl qq125 qq143 qq194 :) :); have qq197 := (Tropic.Step.prod_nz Mist.kit qq4 qq28 qq36 rfl qq121 qq196 :);
       have qq198 := (Tropic.Step.of_zero Mist.kit qq38 false (Mist.Rule.log_mul _ _ _ rfl qq197) :); have qq199 := (Tropic.Lin.ofGood Mist.kit qq44 true qq13 false qq38 (Tropic.Pack.spot (Nat.pow 65 25)) qq79 qq198 :); have qq202 := (fun
       (qq200 : Tropic.Good Mist.kit true true qq33) => Tropic.Step.prod_nz Mist.kit qq2 qq31 qq33 rfl qq125 qq143 (Tropic.Step.sign_zero _ _ qq144 qq200) :); have qq203 := (Tropic.Lin.ofGood _ _ true qq13 true _ _ qq91
       (Mist.Rule.bridge_lr qq33 qq36 false qq155 qq202) :); have qq207 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 27))) qq203 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 30))) qq206 :);
       have qq208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 65 25)) qq199 _ qq207 :); have qq209 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ qq161 _ qq181) _ (Tropic.Lin.plus _ _ _ _ _ qq191 _ qq208) :);
       have qq212 := (fun (qq210 : Tropic.Good Mist.kit true true qq9) => Tropic.Step.prod_nz Mist.kit qq4 qq5 qq9 rfl qq121 qq158 (Tropic.Step.sign_zero _ _ qq117 qq210) :);
       (Tropic.Lin.finish Mist.kit qq44 true qq13 true (Tropic.Pack.spot (Nat.pow 65 5)) (@Tropic.spot_intro _ _ 5 _ 65 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 0)) (Tropic.Pack.spot (Nat.pow 65 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 2))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 3)) (Tropic.Pack.spot (Nat.pow 65 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 65 5)) (Tropic.Pack.spot (Nat.pow 65 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 7)) (Tropic.Pack.spot (Nat.pow 65 8)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 10)) (Tropic.Pack.spot (Nat.pow 65 11)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 1)) (Tropic.Pack.spot (Nat.pow 65 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 12)))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 13)) (Tropic.Pack.spot (Nat.pow 65 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 12))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 15)) (Tropic.Pack.spot (Nat.pow 65 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 65 17)) (Tropic.Pack.spot (Nat.pow 65 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 18)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 19))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 6)) (Tropic.Pack.spot (Nat.pow 65 20))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 65 21)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 22)) (Tropic.Pack.spot (Nat.pow 65 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 21)))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 0)) (Tropic.Pack.spot (Nat.pow 65 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 24)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 65 25)) (Tropic.Pack.spot (Nat.pow 65 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 24)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 65 27)) (Tropic.Pack.spot (Nat.pow 65 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 23)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 19)) (Tropic.Pack.spot
          (Nat.pow 65 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 29)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 30)) (Tropic.Pack.spot (Nat.pow 65 31))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 65 29)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 31)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 28))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 8))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 10)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 65 13))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 22)))) (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 65 25)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 65 30))))))) qq209 0 (@Tropic.checked _ qq44 _ 65 rfl rfl)
          (Mist.Rule.bridge_s qq2 qq9 false qq112 qq212) :)
     exact Classical.byContradiction qq214)

end SAV.PV
