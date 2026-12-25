-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.Metric.Group
import OAI.NumberTheory.ShaAV.Metric.Rat
import OAI.NumberTheory.ShaAV.Metric.Distortion

/-!
# Raw adelic bounds for AV

Apply projective distortion bounds to multiplication and to the
map (x,y) ↦ (x+y,x-y), obtaining the metric input used in the construction.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

namespace SAV.AV

variable (X : AV)

@[expose] def mulRatio (w : World) (n : ℤ) (x : X) : ℝ :=
  w.v (X.normer n x) * X.size w (n • x) / X.size w x ^ (n.natAbs ^ 2)

@[expose] def addRatio (w : World) (x y : X) : ℝ :=
  w.v (X.para x y) * (X.size w (x+y) * X.size w (x-y)) /
    (X.size w x * X.size w y) ^ 2

/-- Raw metric distortion bounds at a world. -/
structure MetricInput (w : World) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  dupBounds (x : X) : C⁻¹ ≤ X.mulRatio w 2 x ∧ X.mulRatio w 2 x ≤ C
  mulBounds (n : ℤ) : ∃ b : ℝ, 1 ≤ b ∧ ∀ x, b⁻¹ ≤ X.mulRatio w n x ∧ X.mulRatio w n x ≤ b
  addBounds (x y : X) : C⁻¹ ≤ X.addRatio w x y ∧ X.addRatio w x y ≤ C
  const [Mist.Ultra w.v] (x y : X) : X.chord w x y < C⁻¹ →
    X.mulRatio w 2 x = X.mulRatio w 2 y
  dup (i d) : w.v ((X.dup i).coeff d) ≤ C
  addPoly (i j d) : w.v ((X.addPoly i j).coeff d) ≤ C
  add (x y x' y' : X) :
    X.chord w (x+y) (x'+y') ≤ C * max (X.chord w x x') (X.chord w y y')

lemma exists_metricInput [X.Standard] [X.Algebraic] :
    ∃ c : Slack, ∀ w, X.MetricInput w (c w) := by
  choose cm hm using fun n : ℤ =>
    X.exists_distortion X (n.natAbs ^ 2) (n • ·) (X.normer n) (X.mulPoly n)
      X.defined_alg.pv (X.normer_ne_zero n)
      (X.mulPoly_homogeneous n) (X.mulPoly_eval n)
      (X.defined_alg.mulPoly_coeff_mem n)
  obtain ⟨ca, ha⟩ := (X.prod X).exists_distortion (X.prod X) 2
    (fun p => (p.1+p.2, p.1-p.2)) (fun p => X.para p.1 p.2)
    (fun i => X.addPoly (ofLex i).1 (ofLex i).2)
    (X.defined_alg.pv.prod X.defined_alg.pv)
    (fun p => X.para_ne_zero p.1 p.2)
    (fun _ => X.addPoly_homogeneous ..)
    (fun p i => (X.addPoly_eval p.1 p.2 _ _).trans (mul_assoc ..))
    (fun _ => X.defined_alg.addPoly_coeff_mem _ _)
  let c := cm 2 * ca * (Slack.arch 2)^2
  refine ⟨c, fun w => ?_⟩
  have hcm : cm 2 w ≤ c w := by unfold c; (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := (cm 2).toFun w
                                           have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                           let q4 := (cm 2 * ca * Slack.arch 2 ^ 2).toFun w
                                           let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)
                                           let q6 := (cm 2 * ca).toFun w
                                           let q7 := (Slack.arch 2 ^ 2).toFun w
                                           let q8 : ℝ := Tropic.Op.mul Mist.kit q6 q7
                                           let q9 := ca.toFun w
                                           let q10 : ℝ := Tropic.Op.mul Mist.kit q2 q9
                                           let q11 : ℝ := Tropic.Step.one Mist.kit
                                           have q12 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                       fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                       Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                       (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                             Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                             (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                             (Real.log q11) (Real.log q9)))) }) 0 q5 33 rfl rfl
                                           have q13 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                       fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                       Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                       (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                             Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                             (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                             (Real.log q11) (Real.log q9)))) }) 1 (Real.log q4) 33 rfl rfl
                                           have q14 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                       fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                       Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                       (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                             Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                             (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                             (Real.log q11) (Real.log q9)))) }) 2 (Real.log q2) 33 rfl rfl
                                           have q15 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q4)
                                           have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 q15)
                                           have q17 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                       fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                       Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                       (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                             Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                             (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                             (Real.log q11) (Real.log q9)))) }) 3 (Real.log q6) 33 rfl rfl
                                           have q18 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                       fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                       Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                       (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                             Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                             (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                             (Real.log q11) (Real.log q9)))) }) 4 (Real.log q7) 33 rfl rfl
                                           have q19 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                       fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                       Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                       (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                             Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                             (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                             (Real.log q11) (Real.log q9)))) }) 5 (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) 33 rfl rfl
                                           have q20 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7))
                                           have q21 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 q20)
                                           have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 7 _ 33 rfl rfl) _ _ q19 (@Tropic.Op.subRow _ _ _)) _
                                             (@Tropic.Lin.req _ _ _ _ q13 _ _ (@Tropic.spot_intro _ _ 7 _ 33 rfl rfl) (@Mist.Rule.eq_log q4 q8 (@Slack.mul_apply _ _ w)))
                                           have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q16 _ q21) _ q22
                                           have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ q14 _ _ (@Tropic.spot_intro _ _ 8 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 9 _ 33 rfl rfl) rfl)) _
                                             (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 10 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 11 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 9 _ 33 rfl rfl) (@Tropic.Op.subRow _ _ _))
                                           have q25 := Mist.Rule.eq_log _ _ (Slack.mul_apply (cm 2) ca w)
                                           have q26 := Tropic.Lin.req _ _ _ _ q17 _ _ (@Tropic.spot_intro _ _ 11 _ 33 rfl rfl) q25
                                           have q27 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                       fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                       Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                       (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                             Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                             (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                             (Real.log q11) (Real.log q9)))) }) 12 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) 33 rfl rfl
                                           have q28 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                       fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                       Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                       (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                             Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                             (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                             (Real.log q11) (Real.log q9)))) }) 13 (Real.log q11) 33 rfl rfl
                                           have q29 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q7)
                                           have q30 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q9)
                                           have q31 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 14 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 8 _ 33 rfl rfl) _ _ q28 q30
                                           have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q27 _ _ q18 _ _ q28 q29) _ q31
                                           have q33 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q32)
                                           have q34 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q33)
                                           have q36 := Slack.mul_apply (cm 2 * ca) (Slack.arch 2 ^ 2 :) w
                                           have q37 := Mist.Rule.eq_sign _ _ false (Slack.pow_apply (Slack.arch 2) 2 w)
                                           have q38 := Tropic.Step.pow_even Mist.kit ((Slack.arch 2).toFun w) (Tropic.Op.pow Mist.kit ((Slack.arch 2).toFun w) 2) 1 rfl
                                           have q39 := @Iff.mpr (Tropic.Good Mist.kit true false q7) (Tropic.Good Mist.kit true false (Tropic.Op.pow Mist.kit ((Slack.arch 2).toFun w) 2)) q37 q38
                                           have q42 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q4)) (Tropic.Op.leSub Mist.kit q11 q4) (@Slack.one_le _ w)
                                           have q44 := fun (q35 : Tropic.Good Mist.kit false false q6) => have q40 := (Tropic.Step.prod_sign _ _ _ q8 (@Eq.refl ℝ q8) _ _ (Tropic.Step.of_zero Mist.kit q6 true q35) q39 :);
                                             have q41 := (@Iff.mpr (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true q36) q40 :);
                                             (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q11 q4 true q42 q41) :)
                                           have q46 := Mist.Rule.eq_sign _ _ false (Slack.mul_apply (cm 2) ca w)
                                           have q48 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q2)) (Tropic.Op.leSub Mist.kit q11 q2) (Slack.one_le (cm 2) w)
                                           have q50 := fun (q47 : ¬Tropic.Good Mist.kit true false q2) => have q49 := (Mist.Rule.bridge_nn q11 q2 true q48 (Tropic.Step.sign_cover _ _ q47) :); (Tropic.Step.pos_one _ q49 :)
                                           have q52 := Mist.Rule.eq_sign _ _ true (Slack.mul_apply (cm 2) ca w)
                                           have q58 := fun (q51 : ¬Tropic.Good Mist.kit true false q9) => have q53 := (Tropic.Step.prod_sign _ _ q9 q10 rfl _ true (Classical.byContradiction q50) (Tropic.Step.sign_cover _ _ q51) :);
                                             have q54 := (@Iff.mpr (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q10) q52 q53 :); have q55 := (Tropic.Step.prod_sign _ _ _ q8 (@Eq.refl ℝ q8) _ _ q54 q39 :);
                                             have q56 := (@Iff.mpr (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true q36) q55 :);
                                             (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q11 q4 true q42 q56) :)
                                           have q59 := Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Classical.byContradiction q50) (Classical.byContradiction q58)
                                           have q60 := @Iff.mpr (Tropic.Good Mist.kit true false q6) (Tropic.Good Mist.kit true false q10) q46 q59
                                           have q64 := fun (q45 : Tropic.Good Mist.kit false false q7) => have q61 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ q60 (Tropic.Step.of_zero Mist.kit q7 true q45) :); have q62 := (@Iff.mpr
                                             (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true q36) q61 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q11 q4 true q42 q62) :)
                                           have q65 := Tropic.Step.prod_nz Mist.kit q6 q7 q8 rfl q44 q64
                                           have q66 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) true (Mist.Rule.log_mul _ _ _ rfl q65)
                                           have q67 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                       fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                       Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                       (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                             Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                             (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                             (Real.log q11) (Real.log q9)))) }) 6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) 33 rfl rfl
                                           have q68 := Tropic.Step.of_zero Mist.kit (Real.log q11) false Real.log_one
                                           have q69 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q28 q68) 2
                                           have q70 := Tropic.Lin.plus _ _ _ _ _ q69 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q67 q66)
                                           have q73 := fun (q71 : Tropic.Good Mist.kit false false q2) => have q72 := (Mist.Rule.bridge_nn q11 q2 true q48 (Tropic.Step.of_zero Mist.kit q2 true q71) :); (Tropic.Step.pos_one _ q72 :)
                                           have q80 := fun (q74 : Tropic.Good Mist.kit false false q9) => have q75 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Classical.byContradiction q50) (Tropic.Step.of_zero Mist.kit q9 true q74) :);
                                             have q76 := (@Iff.mpr (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q10) q52 q75 :); have q77 := (Tropic.Step.prod_sign _ _ _ q8 (@Eq.refl ℝ q8) _ _ q76 q39 :);
                                             have q78 := (@Iff.mpr (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true q36) q77 :);
                                             (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q11 q4 true q42 q78) :)
                                           have q81 := Tropic.Step.prod_nz Mist.kit q2 q9 q10 rfl q73 q80
                                           have q82 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) (Real.log q10)) true (Mist.Rule.log_mul _ _ _ rfl q81)
                                           have q83 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                       fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                       Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                       (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                             Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                             (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                             (Real.log q11) (Real.log q9)))) }) 10 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) (Real.log q10)) 33 rfl rfl
                                           have q84 := @Iff.mp (1 ≤ q7) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q7)) (Tropic.Op.leSub Mist.kit q11 q7) (Slack.one_le (Slack.arch 2 ^ 2 :) w)
                                           have q85 := Mist.Rule.bridge_lr q11 q7 false q84 (Tropic.Step.pos_one Mist.kit)
                                           have q86 := @Iff.mp (1 ≤ q9) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q9)) (Tropic.Op.leSub Mist.kit q11 q9) (Slack.one_le ca w)
                                           have q87 := Mist.Rule.bridge_lr q11 q9 false q86 (Tropic.Step.pos_one Mist.kit)
                                           have q88 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                       fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                       Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                       (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                             Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                             (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                             (Real.log q11) (Real.log q9)))) }) 14 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q9)) 33 rfl rfl
                                           have q89 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q27 q85) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))
                                             (Tropic.Lin.ofGood _ _ true q5 true _ _ q88 q87)
                                           have q90 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q83 q82) _ q89
                                           have q91 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q34 _ q70) _ q90
                                           have q97 := fun (q95 : Tropic.Good Mist.kit true true q4) => Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q11 q4 true q42 q95)
                                           have q99 := fun (q1 : ¬q2 ≤ q4) => have q94 := (fun (q92 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4)) => have q93 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                                             (Tropic.Op.sub Mist.kit q2 q4)) (Tropic.Op.leSub Mist.kit q2 q4) q92 :); (q1 q93 :) :);
                                             (Tropic.Lin.finish Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h =>
                                                                              Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                              Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                              (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                                Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q9)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                                (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                                (Real.log q11) (Real.log q9)))) }) true q5 true (Tropic.Pack.spot (Nat.pow 33 0)) (@Tropic.spot_intro _ _ 0 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 33 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 2)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9)))))
                                                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))) (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14))
                                                (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13)))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 13)) 2) (Tropic.Pack.swap
                                                (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12)))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))))) q91 0 (@Tropic.checked _ _ _ 33 rfl rfl) (Mist.Rule.bridge_s q2 q4 false q94 q97) :)
                                           exact Classical.byContradiction q99)
  have hca : ca w ≤ c w := by unfold c; (set_option backward.isDefEq.respectTransparency false in
                                         let q2 := ca.toFun w
                                         have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                         let q4 := (cm 2 * ca * Slack.arch 2 ^ 2).toFun w
                                         let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)
                                         let q6 := (cm 2 * ca).toFun w
                                         let q7 := (Slack.arch 2 ^ 2).toFun w
                                         let q8 : ℝ := Tropic.Op.mul Mist.kit q6 q7
                                         let q9 := (cm 2).toFun w
                                         let q10 : ℝ := Tropic.Op.mul Mist.kit q9 q2
                                         let q11 : ℝ := Tropic.Step.one Mist.kit
                                         have q12 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                     fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                     (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                           Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                           (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                           (Real.log q11) (Real.log q9)))) }) 0 q5 33 rfl rfl
                                         have q13 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                     fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                     (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                           Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                           (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                           (Real.log q11) (Real.log q9)))) }) 1 (Real.log q4) 33 rfl rfl
                                         have q14 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                     fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                     (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                           Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                           (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                           (Real.log q11) (Real.log q9)))) }) 2 (Real.log q2) 33 rfl rfl
                                         have q15 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q4)
                                         have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 q15)
                                         have q17 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                     fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                     (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                           Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                           (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                           (Real.log q11) (Real.log q9)))) }) 3 (Real.log q6) 33 rfl rfl
                                         have q18 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                     fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                     (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                           Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                           (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                           (Real.log q11) (Real.log q9)))) }) 4 (Real.log q7) 33 rfl rfl
                                         have q19 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                     fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                     (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                           Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                           (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                           (Real.log q11) (Real.log q9)))) }) 5 (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) 33 rfl rfl
                                         have q20 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7))
                                         have q21 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 q20)
                                         have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 7 _ 33 rfl rfl) _ _ q19 (@Tropic.Op.subRow _ _ _)) _
                                           (@Tropic.Lin.req _ _ _ _ q13 _ _ (@Tropic.spot_intro _ _ 7 _ 33 rfl rfl) (@Mist.Rule.eq_log q4 q8 (@Slack.mul_apply _ _ w)))
                                         have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q16 _ q21) _ q22
                                         have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 8 _ 33 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro _ _ 9 _ 33 rfl rfl) rfl)) _
                                           (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 10 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 11 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 9 _ 33 rfl rfl) (@Tropic.Op.subRow _ _ _))
                                         have q25 := Mist.Rule.eq_log _ _ (Slack.mul_apply (cm 2) ca w)
                                         have q26 := Tropic.Lin.req _ _ _ _ q17 _ _ (@Tropic.spot_intro _ _ 11 _ 33 rfl rfl) q25
                                         have q27 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                     fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                     (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                           Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                           (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                           (Real.log q11) (Real.log q9)))) }) 12 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) 33 rfl rfl
                                         have q28 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                     fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                     (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                           Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                           (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                           (Real.log q11) (Real.log q9)))) }) 13 (Real.log q11) 33 rfl rfl
                                         have q29 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q7)
                                         have q30 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q9)
                                         have q31 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 14 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 8 _ 33 rfl rfl) _ _ q28 q30
                                         have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q27 _ _ q18 _ _ q28 q29) _ q31
                                         have q33 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q26 _ q32)
                                         have q34 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q33)
                                         have q36 := Slack.mul_apply (cm 2 * ca) (Slack.arch 2 ^ 2 :) w
                                         have q37 := Mist.Rule.eq_sign _ _ false (Slack.pow_apply (Slack.arch 2) 2 w)
                                         have q38 := Tropic.Step.pow_even Mist.kit ((Slack.arch 2).toFun w) (Tropic.Op.pow Mist.kit ((Slack.arch 2).toFun w) 2) 1 rfl
                                         have q39 := @Iff.mpr (Tropic.Good Mist.kit true false q7) (Tropic.Good Mist.kit true false (Tropic.Op.pow Mist.kit ((Slack.arch 2).toFun w) 2)) q37 q38
                                         have q42 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q4)) (Tropic.Op.leSub Mist.kit q11 q4) (@Slack.one_le _ w)
                                         have q44 := fun (q35 : Tropic.Good Mist.kit false false q6) => have q40 := (Tropic.Step.prod_sign _ _ _ q8 (@Eq.refl ℝ q8) _ _ (Tropic.Step.of_zero Mist.kit q6 true q35) q39 :); have q41 := (@Iff.mpr
                                           (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true q36) q40 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q11 q4 true q42 q41) :)
                                         have q46 := Mist.Rule.eq_sign _ _ false (Slack.mul_apply (cm 2) ca w)
                                         have q48 := Mist.Rule.eq_sign _ _ true (Slack.mul_apply (cm 2) ca w)
                                         have q50 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q2)) (Tropic.Op.leSub Mist.kit q11 q2) (Slack.one_le ca w)
                                         have q52 := fun (q49 : ¬Tropic.Good Mist.kit true false q2) => have q51 := (Mist.Rule.bridge_nn q11 q2 true q50 (Tropic.Step.sign_cover _ _ q49) :); (Tropic.Step.pos_one _ q51 :)
                                         have q55 := Mist.Rule.eq_sign _ _ true q36
                                         have q59 := fun (q47 : ¬Tropic.Good Mist.kit true false q9) => have q53 := (Tropic.Step.prod_sign _ q9 _ q10 rfl true _ (Tropic.Step.sign_cover _ _ q47) (Classical.byContradiction q52) :);
                                           have q54 := (@Iff.mpr (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q10) q48 q53 :); have q56 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ q54 q39 :); have q57 := (@Iff.mpr
                                           (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q8) q55 q56 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q11 q4 true q42 q57) :)
                                         have q60 := Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Classical.byContradiction q59) (Classical.byContradiction q52)
                                         have q61 := @Iff.mpr (Tropic.Good Mist.kit true false q6) (Tropic.Good Mist.kit true false q10) q46 q60
                                         have q65 := fun (q45 : Tropic.Good Mist.kit false false q7) => have q62 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _ q61 (Tropic.Step.of_zero Mist.kit q7 true q45) :); have q63 := (@Iff.mpr
                                           (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign _ _ true q36) q62 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q11 q4 true q42 q63) :)
                                         have q66 := Tropic.Step.prod_nz Mist.kit q6 q7 q8 rfl q44 q65
                                         have q67 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) true (Mist.Rule.log_mul _ _ _ rfl q66)
                                         have q68 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                     fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                     (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                           Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                           (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                           (Real.log q11) (Real.log q9)))) }) 6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)) 33 rfl rfl
                                         have q69 := Tropic.Step.of_zero Mist.kit (Real.log q11) false Real.log_one
                                         have q70 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 13)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q28 q69) 2
                                         have q71 := Tropic.Lin.plus _ _ _ _ _ q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q68 q67)
                                         have q78 := fun (q72 : Tropic.Good Mist.kit false false q9) => have q73 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Tropic.Step.of_zero Mist.kit q9 true q72) (Classical.byContradiction q52) :);
                                           have q74 := (@Iff.mpr (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q10) q48 q73 :); have q75 := (Tropic.Step.prod_sign _ _ _ q8 (@Eq.refl ℝ q8) _ _ q74 q39 :);
                                           have q76 := (@Iff.mpr (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q8) q55 q75 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q11 q4 true q42 q76) :)
                                         have q81 := fun (q79 : Tropic.Good Mist.kit false false q2) => have q80 := (Mist.Rule.bridge_nn q11 q2 true q50 (Tropic.Step.of_zero Mist.kit q2 true q79) :); (Tropic.Step.pos_one _ q80 :)
                                         have q82 := Tropic.Step.prod_nz Mist.kit q9 q2 q10 rfl q78 q81
                                         have q83 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) (Real.log q10)) true (Mist.Rule.log_mul _ _ _ rfl q82)
                                         have q84 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                     fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                     (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                           Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                           (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                           (Real.log q11) (Real.log q9)))) }) 10 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) (Real.log q10)) 33 rfl rfl
                                         have q85 := @Iff.mp (1 ≤ q7) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q7)) (Tropic.Op.leSub Mist.kit q11 q7) (Slack.one_le (Slack.arch 2 ^ 2 :) w)
                                         have q86 := Mist.Rule.bridge_lr q11 q7 false q85 (Tropic.Step.pos_one Mist.kit)
                                         have q87 := @Iff.mp (1 ≤ q9) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q9)) (Tropic.Op.leSub Mist.kit q11 q9) (Slack.one_le (cm 2) w)
                                         have q88 := Mist.Rule.bridge_lr q11 q9 false q87 (Tropic.Step.pos_one Mist.kit)
                                         have q89 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4)
                                                                                     fun h => Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8))))
                                                                                     (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h =>
                                           Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) (Real.log q10))) (Tropic.fork Mist.kit 12
                                           (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit
                                           (Real.log q11) (Real.log q9)))) }) 14 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q9)) 33 rfl rfl
                                         have q90 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q27 q86) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))
                                           (Tropic.Lin.ofGood _ _ true q5 true _ _ q89 q88)
                                         have q91 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q84 q83) _ q90
                                         have q92 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q34 _ q71) _ q91
                                         have q98 := fun (q96 : Tropic.Good Mist.kit true true q4) => Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q11 q4 true q42 q96)
                                         have q100 := fun (q1 : ¬q2 ≤ q4) => have q95 := (fun (q93 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4)) => have q94 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                                           (Tropic.Op.sub Mist.kit q2 q4)) (Tropic.Op.leSub Mist.kit q2 q4) q93 :); (q1 q94 :) :);
                                           (Tropic.Lin.finish Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h =>
                                                                            Real.log q2)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7) (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.add Mist.kit
                                                                            (Real.log q6) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q7)) (Real.log q8)))) (Tropic.fork Mist.kit 10
                                              (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => Real.log q8) fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) fun h =>
                                              Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q2)) (Real.log q10))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Real.log q10) fun h =>
                                              Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q7)) (Tropic.fork Mist.kit 13 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q9)))) }) true q5 true
                                              (Tropic.Pack.spot (Nat.pow 33 0)) (@Tropic.spot_intro _ _ 0 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2))))) (Tropic.Pack.swap
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))))) (Tropic.Pack.plus
                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 33 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                              (Nat.pow 33 8)) (Tropic.Pack.spot (Nat.pow 33 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 10)) (Tropic.Pack.spot
                                              (Nat.pow 33 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 33 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 33 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 13))))))))
                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 13)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                              (Nat.pow 33 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))))) q92 0 (@Tropic.checked _ _ _ 33 rfl rfl)
                                              (Mist.Rule.bridge_s q2 q4 false q95 q98) :)
                                         exact Classical.byContradiction q100)
  refine ⟨c.one_le w, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    exact ⟨(inv_anti₀ ((cm 2).pos _) hcm).trans ((hm 2 w).1.lower x),
      ((hm 2 w).1.upper x).trans hcm⟩
  · exact fun n => ⟨_, (cm n).one_le _, fun x =>
      ⟨(hm n w).1.lower x, (hm n w).1.upper x⟩⟩
  · intro x y
    have hl := (ha w).1.lower (x,y)
    have hu := (ha w).1.upper (x,y)
    rw [X.size_prod, X.size_prod] at hl hu
    exact ⟨(inv_anti₀ (ca.pos _) hca).trans hl, hu.trans hca⟩
  · intro _ x y h
    exact (hm 2 w).1.const x y (h.trans_le (inv_anti₀ ((cm 2).pos _) hcm))
  · exact fun i d => ((hm 2 w).2 i d).trans hcm
  · exact fun i j d => ((ha w).2 (toLex (i,j)) d).trans hca
  · intro x y x' y'
    have h := (ha w).1.chord (x,y) (x',y')
    have hp := X.le_chord_prod X w (x+y,x-y) (x'+y',x'-y')
    have hq := X.chord_prod_le X w (x,y) (x',y')
    simp only at h hp hq
    unfold c
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := PV.chord X.toPV w (x + y) (x' + y')
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 := (cm 2 * ca * Slack.arch 2 ^ 2).toFun w
     let q5 : ℝ := Tropic.Op.sup Mist.kit (PV.chord X.toPV w x x') (PV.chord X.toPV w y y')
     let q6 : ℝ := Tropic.Op.mul Mist.kit q4 q5
     let q7 := Real.log q6
     let q8 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) q7
     let q9 := ca.toFun w
     let q10 := PV.chord (PV.prod X.toPV X.toPV) w (x, y) (x', y')
     let q11 : ℝ := Tropic.Op.mul Mist.kit q9 q10
     let q12 := PV.chord (PV.prod X.toPV X.toPV) w (x + y, x - y) (x' + y', x' - y')
     let q13 := PV.chord X.toPV w (x - y) (x' - y')
     let q14 : ℝ := Tropic.Op.sup Mist.kit q2 q13
     let q15 := World.loss w 2
     let q16 : ℝ := Tropic.Op.mul Mist.kit q15 q12
     let q17 : ℝ := Tropic.Op.mul Mist.kit q15 q5
     let q18 := (cm 2 * ca).toFun w
     let q19 := (Slack.arch 2 ^ 2).toFun w
     let q20 : ℝ := Tropic.Op.mul Mist.kit q18 q19
     let q21 := (cm 2).toFun w
     let q22 : ℝ := Tropic.Op.mul Mist.kit q21 q9
     let q23 := (Slack.arch 2).toFun w
     let q24 : ℝ := Tropic.Op.pow Mist.kit q23 2
     let q25 : ℝ := Tropic.Step.one Mist.kit
     have q26 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7) 89 rfl rfl
     have q27 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 4 q7 89 rfl rfl
     have q28 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 2 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) 89 rfl rfl
     have q29 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7
     have q30 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 5 q8 89 rfl rfl
     have q31 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 6 (Real.log q2) 89 rfl rfl
     have q32 := Tropic.Lin.radd _ _ _ _ q30 _ _ q27 _ _ q31 (Tropic.Op.subRow Mist.kit (Real.log q2) q7)
     have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q26 _ _ q27 _ _ q28 q29) _ (Tropic.Lin.rzNeg _ _ _ q32)
     have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 89 rfl rfl) rfl)) _ q33
     have q35 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 10 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) 89 rfl rfl
     have q36 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 11 (Real.log q11) 89 rfl rfl
     have q37 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 9 (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) 89 rfl rfl
     have q38 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)
     have q39 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q35 _ _ q36 _ _ q37 q38)
     have q40 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 12 (Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q11)) 89 rfl rfl
     have q41 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 13 (Real.log q12) 89 rfl rfl
     have q42 := Tropic.Op.subRow Mist.kit (Real.log q12) (Real.log q11)
     have q43 := Tropic.Lin.rzPlus _ _ _ q39 _ (Tropic.Lin.radd _ _ _ _ q40 _ _ q36 _ _ q41 q42)
     have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 7 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ _ 8 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ _ 9 _ 89 rfl rfl) rfl) _ q43
     have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 16 _ 89 rfl rfl) _ _ q41 _ _ (@Tropic.spot_intro _ _ 17 _ 89 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _
       (@Tropic.spot_intro _ _ 18 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ _ 19 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ _ 17 _ 89 rfl rfl) (@Tropic.Op.subRow _ _ _)))
     have q46 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 14 (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)) 89 rfl rfl
     have q47 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 15 (Real.log q14) 89 rfl rfl
     have q48 := Tropic.Op.subRow Mist.kit (Real.log q14) (Real.log q2)
     have q49 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q46 _ _ q31 _ _ q47 q48)
     have q50 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 16 (Real.log q15) 89 rfl rfl
     have q51 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 1 (Real.log q5) 89 rfl rfl
     have q52 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 21 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) 89 rfl rfl
     have q53 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5))
     have q54 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 22 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ _ 23 _ 89 rfl rfl) _ _ q52 (@Tropic.Op.subRow _ _ _))
     have q55 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q50 _ _ q51 _ _ q52 q53) _ q54
     have q56 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 20 (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) 89 rfl rfl
     have q57 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 19 (Real.log q16) 89 rfl rfl
     have q58 := Tropic.Op.subRow Mist.kit (Real.log q14) (Real.log q16)
     have q59 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q56 _ _ q57 _ _ q47 q58) _ q55
     have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q49 _ q45) _ q59
     have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q34 _ q44) _ q60
     have q62 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 25 (Real.log q18) 89 rfl rfl
     have q63 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 26 (Real.log q19) 89 rfl rfl
     have q64 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 27 (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) 89 rfl rfl
     have q65 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
     have q66 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q62 _ _ q63 _ _ q64 q65)
     have q67 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 28 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ _ 29 _ 89 rfl rfl) _ _ q64 (@Tropic.Op.subRow _ _ _)
     have q68 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 24 (Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)) 89 rfl rfl
     have q69 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 23 (Real.log q17) 89 rfl rfl
     have q70 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 8 (Real.log q10) 89 rfl rfl
     have q71 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log q17)
     have q72 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q68 _ _ q69 _ _ q70 q71) _ (Tropic.Lin.rzPlus _ _ _ q66 _ q67)
     have q73 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 30 (Real.log q21) 89 rfl rfl
     have q74 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 7 (Real.log q9) 89 rfl rfl
     have q75 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 31 (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) 89 rfl rfl
     have q76 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9))
     have q77 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q73 _ _ q74 _ _ q75 q76)
     have q78 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 32 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ _ 33 _ 89 rfl rfl) _ _ q75 (@Tropic.Op.subRow _ _ _)
     have q79 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ _ 29 _ 89 rfl rfl) (@Mist.Rule.eq_log q4 q20 (@Slack.mul_apply _ _ w))) _
       (Tropic.Lin.rzPlus _ _ _ q77 _ q78)
     have q80 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 34 _ 89 rfl rfl) _ _ (@Tropic.spot_intro _ _ 35 _ 89 rfl rfl) 1 2 (@Mist.Rule.log_pow q23 2)) _ (@Tropic.Lin.req _ _ _ _ q63 _ _
       (@Tropic.spot_intro _ _ 34 _ 89 rfl rfl) (@Mist.Rule.eq_log q19 q24 (@Slack.pow_apply _ _ w)))
     have q81 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ _ _ _ q62 _ _ (@Tropic.spot_intro _ _ 33 _ 89 rfl rfl) (@Mist.Rule.eq_log q18 q22 (@Slack.mul_apply _ ca w))) _ q80
     have q82 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 38 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) 89 rfl rfl
     have q83 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                 (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                 (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                 (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                 Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 39 (Real.log (Tropic.Op.sup Mist.kit q25 q15)) 89 rfl rfl
     have q84 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)
     have q85 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q82 _ _ q50 _ _ q83 q84)
     have q86 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ _ 35 _ 89 rfl rfl) _ _ q83 (@Mist.Rule.eq_log q23 _ (@Slack.arch_apply _ w))) 2
     have q87 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q85 2) _ q86
     have q88 := Tropic.Op.subRow Mist.kit (Real.log q25) (Real.log q21)
     have q89 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 36 _ 89 rfl rfl) _ _ q73 _ _ (@Tropic.spot_intro _ _ 37 _ 89 rfl rfl) q88
     have q90 := Tropic.Lin.rzPlus _ _ _ q81 _ (Tropic.Lin.rzPlus _ _ _ q89 _ q87)
     have q91 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q72 _ q79) _ q90
     have q92 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q61 _ q91)
     have q94 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q25 q4)) (Tropic.Op.leSub Mist.kit q25 q4) (@Slack.one_le _ w)
     have q96 := fun (q93 : Tropic.Good Mist.kit false false q4) => have q95 := (Mist.Rule.bridge_nn q25 q4 true q94 (Tropic.Step.of_zero Mist.kit q4 true q93) :); (Tropic.Step.pos_one _ q95 :)
     have q101 := Slack.mul_apply (cm 2 * ca) (Slack.arch 2 ^ 2 :) w
     have q102 := Mist.Rule.eq_sign _ _ false (Slack.mul_apply (cm 2) ca w)
     have q104 := Mist.Rule.eq_sign _ _ true (Slack.mul_apply (cm 2) ca w)
     have q106 := Mist.Rule.eq_sign _ _ false (Slack.pow_apply (Slack.arch 2) 2 w)
     have q107 := @Iff.mpr (Tropic.Good Mist.kit true false q19) (Tropic.Good Mist.kit true false q24) q106 (Tropic.Step.pow_even Mist.kit q23 q24 1 rfl)
     have q111 := fun (q103 : ¬Tropic.Good Mist.kit true false q22) => have q105 := (@Iff.mpr (Tropic.Good Mist.kit true true q18) (Tropic.Good Mist.kit true true q22) q104 (Tropic.Step.sign_cover _ _ q103) :);
       have q108 := (Tropic.Step.prod_sign _ _ _ q20 (@Eq.refl ℝ q20) _ _ q105 q107 :); have q109 := (@Iff.mpr (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q20) (Mist.Rule.eq_sign _ _ true q101) q108 :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q25 q4 true q94 q109) :)
     have q112 := @Iff.mpr (Tropic.Good Mist.kit true false q18) (Tropic.Good Mist.kit true false q22) q102 (Classical.byContradiction q111)
     have q113 := Tropic.Step.prod_sign _ _ _ q20 rfl _ _ q112 q107
     have q114 := @Iff.mpr (Tropic.Good Mist.kit true false q4) (Tropic.Good Mist.kit true false q20) (Mist.Rule.eq_sign _ _ false q101) q113
     have q115 := Tropic.Op.maxY Mist.kit (PV.chord X.toPV w x x') (PV.chord X.toPV w y y')
     have q116 := Mist.Rule.bridge_nn q5 (PV.chord X.toPV w y y') false q115 (PV.chord_nonneg X.toPV w y y')
     have q117 := Tropic.Step.prod_sign Mist.kit q4 q5 q6 (@Eq.refl ℝ q6) false false q114 q116
     have q119 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q15)) (Tropic.Op.leSub Mist.kit q13 q15) (PV.chord_le X.toPV w (x - y) (x' - y'))
     have q121 := fun (q118 : ¬Tropic.Good Mist.kit true false q15) => Mist.Rule.bridge_np q13 q15 true q119 q118 (PV.chord_nonneg X.toPV w (x - y) (x' - y'))
     have q123 := PV.chord_nonneg (PV.prod X.toPV X.toPV) w (x, y) (x', y')
     have q125 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q11)) (Tropic.Op.leSub Mist.kit q12 q11) h
     have q127 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q14 q16)) (Tropic.Op.leSub Mist.kit q14 q16) hp
     have q131 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q17)) (Tropic.Op.leSub Mist.kit q10 q17) hq
     have q170 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                  (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                  (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                  (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                  Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                  (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 18 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) 89 rfl rfl
     have q175 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                  (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                  (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                  (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                  Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                  (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 22 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Real.log q17)) 89 rfl rfl
     have q184 := Tropic.Step.of_zero Mist.kit (Real.log q25) false Real.log_one
     have q185 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                  (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                  (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                  (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                  Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                  (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 37 (Real.log q25) 89 rfl rfl
     have q192 := fun (q188 : Tropic.Good Mist.kit false false q18) => have q189 := (Tropic.Step.prod_sign _ _ _ q20 rfl _ _ (Tropic.Step.of_zero Mist.kit q18 true q188) q107 :); have q190 := (@Iff.mpr (Tropic.Good Mist.kit true true q4)
       (Tropic.Good Mist.kit true true q20) (Mist.Rule.eq_sign _ _ true q101) q189 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q25 q4 true q94 q190) :)
     have q200 := Mist.Rule.eq_sign _ _ true (Slack.pow_apply (Slack.arch 2) 2 w)
     have q204 := Mist.Rule.eq_sign _ (Tropic.Op.sup Mist.kit q25 q15) true (Slack.arch_apply 2 w)
     have q210 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                  (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                  (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                  (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                  Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                  (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 28 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Real.log q20)) 89 rfl rfl
     have q220 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                  (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                  (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                  (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                  Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                  (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 32 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) 89 rfl rfl
     have q222 := @Iff.mp (1 ≤ q21) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q25 q21)) (Tropic.Op.leSub Mist.kit q25 q21) (Slack.one_le (cm 2) w)
     have q223 := Mist.Rule.bridge_lr q25 q21 false q222 (Tropic.Step.pos_one Mist.kit)
     have q224 := Tropic.spot_intro Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                                  (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
                                                  (Real.log q5)) q7) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8
                                                  (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                                  Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12)
                                                  (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h => Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h =>
                                                  Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
       (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18)
       fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19))
       (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35
       (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log
       (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log (Tropic.Op.sup Mist.kit q25 q15)))))) }) 36 (Tropic.Op.sub Mist.kit (Real.log q25) (Real.log q21)) 89 rfl rfl
     have q233 := fun (q1 : ¬q2 ≤ q4 * max (PV.chord X.toPV w x x') (PV.chord X.toPV w y y')) => have q100 := (fun (q98 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) => have q99 := (@Iff.mpr _
       (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) (Tropic.Op.leSub Mist.kit q2 q6) q98 :); (q1 q99 :) :); have q129 := (fun (q122 : ¬Tropic.Good Mist.kit true false q9) =>
       have q124 := (Tropic.Step.prod_sign Mist.kit q9 q10 q11 rfl true false (Tropic.Step.sign_cover _ _ q122) q123 :); have q126 := (Tropic.Step.prod_sign Mist.kit q15 q12 q16 (@Eq.refl ℝ q16) false true (Classical.byContradiction q121)
       (Mist.Rule.bridge_nn q12 q11 true q125 q124) :); (Mist.Rule.bridge_np q14 q2 false (Tropic.Op.maxX Mist.kit q2 q13) (Mist.Rule.bridge_pn q2 q6 false q100 q117) (Mist.Rule.bridge_nn q14 q16 true q127 q126) :) :); have q135 := (fun
       (q97 : Tropic.Good Mist.kit false false q5) => have q130 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _ (Classical.byContradiction q121) (Tropic.Step.of_zero Mist.kit q5 true q97) :);
       have q132 := (Tropic.Step.prod_sign Mist.kit q9 q10 q11 (@Eq.refl ℝ q11) false true (Classical.byContradiction q129) (Mist.Rule.bridge_nn q10 q17 true q131 q130) :); have q133 := (Tropic.Step.prod_sign Mist.kit q15 q12 q16
       (@Eq.refl ℝ q16) false true (Classical.byContradiction q121) (Mist.Rule.bridge_nn q12 q11 true q125 q132) :); (Mist.Rule.bridge_np q14 q2 false (Tropic.Op.maxX Mist.kit q2 q13) (Mist.Rule.bridge_pn q2 q6 false q100 q117)
       (Mist.Rule.bridge_nn q14 q16 true q127 q133) :) :); have q136 := (Tropic.Step.prod_nz Mist.kit q4 q5 q6 rfl q96 q135 :); have q137 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
       (Real.log q5)) q7) true (Mist.Rule.log_mul _ _ _ rfl q136) :); have q142 := (fun (q138 : Tropic.Good Mist.kit false false q9) => have q139 := (Tropic.Step.prod_sign Mist.kit q9 q10 q11 (@Eq.refl ℝ q11) true false
       (Tropic.Step.of_zero Mist.kit q9 true q138) q123 :); have q140 := (Tropic.Step.prod_sign Mist.kit q15 q12 q16 (@Eq.refl ℝ q16) false true (Classical.byContradiction q121) (Mist.Rule.bridge_nn q12 q11 true q125 q139) :);
       (Mist.Rule.bridge_np q14 q2 false (Tropic.Op.maxX Mist.kit q2 q13) (Mist.Rule.bridge_pn q2 q6 false q100 q117) (Mist.Rule.bridge_nn q14 q16 true q127 q140) :) :); have q147 := (fun (q143 : Tropic.Good Mist.kit false false q10) =>
       have q144 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _ (Classical.byContradiction q129) (Tropic.Step.of_zero Mist.kit q10 true q143) :); have q145 := (Tropic.Step.prod_sign Mist.kit q15 q12 q16 (@Eq.refl ℝ q16) false true
       (Classical.byContradiction q121) (Mist.Rule.bridge_nn q12 q11 true q125 q144) :); (Mist.Rule.bridge_np q14 q2 false (Tropic.Op.maxX Mist.kit q2 q13) (Mist.Rule.bridge_pn q2 q6 false q100 q117)
       (Mist.Rule.bridge_nn q14 q16 true q127 q145) :) :); have q148 := (Tropic.Step.prod_nz Mist.kit q9 q10 q11 rfl q142 q147 :); have q149 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9)
       (Real.log q10)) (Real.log q11)) false (Mist.Rule.log_mul _ _ _ rfl q148) :); have q150 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 3))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q26 q137) (Tropic.Pack.spot
       (Nat.pow 89 10)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q35 q149) :); have q154 := (fun (q151 : Tropic.Good Mist.kit true true q12) => have q152 := (Tropic.Step.prod_sign _ _ _ q16 rfl _ _ (Classical.byContradiction q121) q151 :);
       (Mist.Rule.bridge_np q14 q2 false (Tropic.Op.maxX Mist.kit q2 q13) (Mist.Rule.bridge_pn q2 q6 false q100 q117) (Mist.Rule.bridge_nn q14 q16 true q127 q152) :) :); have q155 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q40
       (Mist.Rule.bridge_lr q12 q11 false q125 q154) :); have q156 := (Mist.Rule.bridge_l q14 q2 false (Tropic.Op.maxX Mist.kit q2 q13) (Mist.Rule.bridge_pn q2 q6 false q100 q117) :); have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 89 12))) q155 (Tropic.Pack.spot (Nat.pow 89 14)) (Tropic.Lin.ofGood _ _ true q8 false _ _ q46 q156) :); have q163 := (fun (q158 : Tropic.Good Mist.kit false false q15) =>
       have q159 := (Tropic.Step.prod_sign Mist.kit q15 q5 q17 (@Eq.refl ℝ q17) true false (Tropic.Step.of_zero Mist.kit q15 true q158) q116 :); have q160 := (Tropic.Step.prod_sign Mist.kit q9 q10 q11 (@Eq.refl ℝ q11) false true
       (Classical.byContradiction q129) (Mist.Rule.bridge_nn q10 q17 true q131 q159) :); have q161 := (Tropic.Step.prod_sign Mist.kit q15 q12 q16 (@Eq.refl ℝ q16) false true (Classical.byContradiction q121)
       (Mist.Rule.bridge_nn q12 q11 true q125 q160) :); (Mist.Rule.bridge_np q14 q2 false (Tropic.Op.maxX Mist.kit q2 q13) (Mist.Rule.bridge_pn q2 q6 false q100 q117) (Mist.Rule.bridge_nn q14 q16 true q127 q161) :) :); have q167 := (fun
       (q164 : Tropic.Good Mist.kit false false q12) => have q165 := (Tropic.Step.prod_sign _ _ _ q16 rfl _ _ (Classical.byContradiction q121) (Tropic.Step.of_zero Mist.kit q12 true q164) :); (Mist.Rule.bridge_np q14 q2 false
       (Tropic.Op.maxX Mist.kit q2 q13) (Mist.Rule.bridge_pn q2 q6 false q100 q117) (Mist.Rule.bridge_nn q14 q16 true q127 q165) :) :); have q168 := (Tropic.Step.prod_nz Mist.kit q15 q12 q16 rfl q163 q167 :);
       have q169 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16)) false (Mist.Rule.log_mul _ _ _ rfl q168) :); have q171 := (Mist.Rule.bridge_np q14 q2 false
       (Tropic.Op.maxX Mist.kit q2 q13) (Mist.Rule.bridge_pn q2 q6 false q100 q117) :); have q172 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q56 (Mist.Rule.bridge_lr q14 q16 false q127 q171) :); have q173 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 89 18)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q170 q169) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 20))) q172 :); have q174 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q92 _ q150) _
       (Tropic.Lin.plus _ _ _ _ _ q157 _ q173) :); have q176 := (Tropic.Step.prod_nz Mist.kit q15 q5 q17 rfl q163 q135 :); have q177 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15)
       (Real.log q5)) (Real.log q17)) false (Mist.Rule.log_mul _ _ _ rfl q176) :); have q182 := (fun (q178 : Tropic.Good Mist.kit true true q10) => have q179 := (Tropic.Step.prod_sign _ _ _ q11 rfl _ _
       (Classical.byContradiction q129) q178 :); have q180 := (Tropic.Step.prod_sign Mist.kit q15 q12 q16 (@Eq.refl ℝ q16) false true (Classical.byContradiction q121) (Mist.Rule.bridge_nn q12 q11 true q125 q179) :);
       (Mist.Rule.bridge_np q14 q2 false (Tropic.Op.maxX Mist.kit q2 q13) (Mist.Rule.bridge_pn q2 q6 false q100 q117) (Mist.Rule.bridge_nn q14 q16 true q127 q180) :) :); have q183 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q68
       (Mist.Rule.bridge_lr q10 q17 false q131 q182) :); have q186 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 24))) q183 (Tropic.Pack.spot (Nat.pow 89 37)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q185 q184) :);
       have q187 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 89 22)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q175 q177) _ q186 :); have q199 := (fun (q194 : Tropic.Good Mist.kit true true q15) =>
       have q195 := (Tropic.Step.prod_sign Mist.kit q15 q5 q17 (@Eq.refl ℝ q17) true false q194 q116 :); have q196 := (Tropic.Step.prod_sign Mist.kit q9 q10 q11 (@Eq.refl ℝ q11) false true (Classical.byContradiction q129)
       (Mist.Rule.bridge_nn q10 q17 true q131 q195) :); have q197 := (Tropic.Step.prod_sign Mist.kit q15 q12 q16 (@Eq.refl ℝ q16) false true (Classical.byContradiction q121) (Mist.Rule.bridge_nn q12 q11 true q125 q196) :);
       (Mist.Rule.bridge_np q14 q2 false (Tropic.Op.maxX Mist.kit q2 q13) (Mist.Rule.bridge_pn q2 q6 false q100 q117) (Mist.Rule.bridge_nn q14 q16 true q127 q197) :) :); have q207 := (fun (q193 : Tropic.Good Mist.kit false false q19) =>
       have q201 := (@Iff.mp (Tropic.Good Mist.kit true true q19) (Tropic.Good Mist.kit true true q24) q200 (Tropic.Step.of_zero Mist.kit q19 true q193) :); have q202 := (Tropic.Step.sign_zero _ _
       (Tropic.Step.pow_even Mist.kit q23 q24 1 rfl) q201 :); have q203 := (@Iff.mp (Tropic.Good Mist.kit false false q24) (Tropic.Good Mist.kit false false q23) (Tropic.Step.pow_zero_link Mist.kit q23 q24 1 rfl) q202 :);
       have q205 := (@Iff.mp (Tropic.Good Mist.kit true true q23) (Tropic.Good Mist.kit true true (Tropic.Op.sup Mist.kit q25 q15)) q204 (Tropic.Step.of_zero Mist.kit q23 true q203) :); (Mist.Rule.bridge_np
       (Tropic.Op.sup Mist.kit q25 q15) q15 false (Tropic.Op.maxY Mist.kit q25 q15) q199 q205 :) :); have q208 := (Tropic.Step.prod_nz Mist.kit q18 q19 q20 rfl q192 q207 :); have q209 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Real.log q20)) true (Mist.Rule.log_mul _ _ _ rfl q208) :); have q217 := (fun (q211 : Tropic.Good Mist.kit false false q21) =>
       have q212 := (Tropic.Step.prod_sign _ _ _ q22 rfl _ _ (Tropic.Step.of_zero Mist.kit q21 true q211) (Classical.byContradiction q129) :); have q213 := (@Iff.mpr (Tropic.Good Mist.kit true true q18)
       (Tropic.Good Mist.kit true true q22) q104 q212 :); have q214 := (Tropic.Step.prod_sign _ _ _ q20 (@Eq.refl ℝ q20) _ _ q213 q107 :); have q215 := (@Iff.mpr (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q20)
       (Mist.Rule.eq_sign _ _ true q101) q214 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q25 q4 true q94 q215) :) :); have q218 := (Tropic.Step.prod_nz Mist.kit q21 q9 q22 rfl q217 q142 :); have q219 := (Tropic.Step.of_zero Mist.kit
       (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Real.log q22)) true (Mist.Rule.log_mul _ _ _ rfl q218) :); have q221 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 28)))
       (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q210 q209) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 32))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q220 q219) :); have q225 := (Mist.Rule.bridge_l (Tropic.Op.sup Mist.kit q25 q15) q15 false
       (Tropic.Op.maxY Mist.kit q25 q15) q199 :); have q226 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 89 38)) (Tropic.Lin.ofGood _ _ true q8 false _ _ q82 q225) 2 :); have q227 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 89 36))) (Tropic.Lin.ofGood _ _ true q8 true _ _ q224 q223) _ q226 :); have q228 := (Tropic.Lin.plus _ _ _ _ _ q187 _ (Tropic.Lin.plus _ _ _ _ _ q221 _ q227) :); have q231 := (fun
       (q229 : Tropic.Good Mist.kit true true q6) => Tropic.Step.prod_nz Mist.kit q4 q5 q6 rfl q96 q135 (Tropic.Step.sign_zero _ _ q117 q229) :);
       (Tropic.Lin.finish Mist.kit ({ base := 89, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5)
                                        (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7)
                                        fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q8) fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) (Tropic.fork Mist.kit 8 (fun h => Real.log q10)
                                        fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q10))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                        (Real.log q9) (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q11)) (Tropic.fork Mist.kit 13 (fun h =>
                                        Real.log q12) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q2)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Real.log q14) fun h => Real.log q15) (Tropic.fork Mist.kit 17
                                        (fun h => Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q12)) (Real.log q16))
                                        fun h => Real.log q16))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q16)) fun h =>
          Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Tropic.fork Mist.kit 22 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) (Real.log q5)) (Real.log q17)) (Tropic.fork Mist.kit 23 (fun h => Real.log q17)
          fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q17)))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q18) fun h => Real.log q19) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit
          (Real.log q18) (Real.log q19)) (Tropic.fork Mist.kit 28 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q18) (Real.log q19)) (Real.log q20)) fun h => Real.log q20)))) (Tropic.fork Mist.kit 34
          (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q21) (Real.log q9)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
          (Real.log q21) (Real.log q9)) (Real.log q22)) (Tropic.fork Mist.kit 33 (fun h => Real.log q22) fun h => Real.log q24))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Real.log q23) fun h => Tropic.Op.sub Mist.kit
          (Real.log q25) (Real.log q21)) (Tropic.fork Mist.kit 37 (fun h => Real.log q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.sup Mist.kit q25 q15)) (Real.log q15)) fun h => Real.log
          (Tropic.Op.sup Mist.kit q25 q15)))))) }) true q8 true (Tropic.Pack.spot (Nat.pow 89 5)) (@Tropic.spot_intro _ _ 5 _ 89 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 0)) (Tropic.Pack.spot (Nat.pow 89 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2)))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 3)) (Tropic.Pack.spot (Nat.pow 89 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 89 5)) (Tropic.Pack.spot (Nat.pow 89 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 7))
          (Tropic.Pack.spot (Nat.pow 89 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 10)) (Tropic.Pack.spot
          (Nat.pow 89 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 12)) (Tropic.Pack.spot (Nat.pow 89 11))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 89 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 14)) (Tropic.Pack.spot (Nat.pow 89 6))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 89 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 16)) (Tropic.Pack.spot (Nat.pow 89 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 17)))) (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 18)) (Tropic.Pack.spot (Nat.pow 89 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 17))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 89 20)) (Tropic.Pack.spot (Nat.pow 89 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 15)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 16))
          (Tropic.Pack.spot (Nat.pow 89 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 22)) (Tropic.Pack.spot (Nat.pow 89 23)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 21))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 24)) (Tropic.Pack.spot (Nat.pow 89 23)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 25)) (Tropic.Pack.spot (Nat.pow 89 26))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 89 27))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 28)) (Tropic.Pack.spot (Nat.pow 89 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 27)))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 29)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 30))
          (Tropic.Pack.spot (Nat.pow 89 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 31))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 32)) (Tropic.Pack.spot (Nat.pow 89 33))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 89 31))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 33)))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 89 34)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 89 35)) 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 26)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 89 34)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 36)) (Tropic.Pack.spot (Nat.pow 89 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 37)))) (Tropic.Pack.plus
          (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 38)) (Tropic.Pack.spot (Nat.pow 89 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 39))))) 2) (Tropic.Pack.times
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 35)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 39)))) 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 3))) (Tropic.Pack.spot (Nat.pow 89 10))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 12))) (Tropic.Pack.spot (Nat.pow 89 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 18)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 89 20)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 89 22)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 24))) (Tropic.Pack.spot (Nat.pow 89 37)))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 32)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 89 36))) (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 89 38)) 2))))) (Tropic.Lin.plus _ _ _ _ _ q174 _ q228) 0 (@Tropic.checked _ _ _ 89 rfl rfl) (Mist.Rule.bridge_s q2 q6 false q100 q231) :)
     exact Classical.byContradiction q233)

namespace MetricInput

variable {X} {w : World} {C : ℝ} (h : X.MetricInput w C)
include h

lemma gap_le (x y : X) : X.gap w x y ≤ C * X.chord w x y :=
  X.gap_le w fun z => by simpa [max_eq_left (X.chord_nonneg ..)] using h.add x z y z

omit h in
lemma gap_eq (h : X.MetricInput w 1) (x y : X) : X.gap w x y = X.chord w x y := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := gap X w x y
   let q3 := PV.chord X.toPV w x y
   let q4 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
   have q5 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
   let q6 : ℝ := Tropic.Op.mul Mist.kit (Tropic.Step.one Mist.kit) q3
   let q7 : (Tropic.Basis Mist.kit) := { base := 17, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2) fun h =>
                                           Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q2))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.add Mist.kit (Real.log
     (Tropic.Step.one Mist.kit)) (Real.log q3)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q3)) (Real.log q6)) (Tropic.fork Mist.kit 7 (fun h =>
     Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)))) }
   have q8 := Tropic.spot_intro Mist.kit q7 1 (Real.log q3) 17 rfl rfl
   have q9 := Tropic.spot_intro Mist.kit q7 2 (Real.log q2) 17 rfl rfl
   have q10 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q7 0 q4 17 rfl rfl) _ _ q8 _ _ q9 q5
   have q11 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q2)
   have q12 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q7 3 _ 17 rfl rfl) _ _ q9 _ _ q8 q11
   have q13 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q12)
   let q16 : ℝ := Tropic.Op.sub Mist.kit q2 q3
   have q18 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q7 _ _ (@Tropic.spot_intro _ q7 6 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ q7 7 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ q7 5 _ 17 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q19 := Tropic.spot_intro Mist.kit q7 8 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)) 17 rfl rfl
   have q20 := Tropic.spot_intro Mist.kit q7 7 (Real.log q6) 17 rfl rfl
   have q21 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q6)
   have q22 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q9 q21)
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q7 _ (@Tropic.Lin.rzNeg _ q7 _ q10) _ (@Tropic.Lin.radd _ q7 _ _ (@Tropic.spot_intro _ q7 4 _ 17 rfl rfl) _ _ q8 _ _ (@Tropic.spot_intro _ q7 5 _ 17 rfl rfl) rfl)) _ q22
   have q24 := Tropic.spot_intro Mist.kit q7 4 (Real.log (Tropic.Step.one Mist.kit)) 17 rfl rfl
   have q25 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
   have q26 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q23) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q24 q25)
   have q29 := fun (q27 : Tropic.Good Mist.kit false false (Tropic.Step.one Mist.kit)) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q27)
   have q33 := fun (q31 : ¬Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q31)
   have q35 := @Iff.mp (q2 ≤ 1 * q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) (Tropic.Op.leSub Mist.kit q2 q6) (gap_le h x y)
   have q49 := fun (q17 : ¬Tropic.Good Mist.kit true true q16) => have q37 := (fun (q30 : Tropic.Good Mist.kit false false q3) => have q34 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q33)
     (Tropic.Step.of_zero Mist.kit q3 true q30) :); (Mist.Rule.bridge_pn q2 q3 false q17 (PV.chord_nonneg X.toPV w x y) (Mist.Rule.bridge_nn q2 q6 true q35 q34) :) :); have q38 := (Mist.Rule.log_mul _ _ _ rfl
     (Tropic.Step.prod_nz _ _ _ _ rfl q29 q37) :); have q39 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q3)) (Real.log q6)) false q38 :);
     have q40 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro _ q7 6 _ 17 rfl rfl) q39 :); have q41 := (Mist.Rule.bridge_pn q2 q3 false q17 (PV.chord_nonneg X.toPV w x y) :); have q42 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q19
     (Mist.Rule.bridge_lr q2 q6 false q35 q41) :); have q43 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 6)) q40 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q42 :); have q47 := (fun
     (q44 : Tropic.Good Mist.kit true true q3) => have q45 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q33) q44 :); (Mist.Rule.bridge_pn q2 q3 false q17 (PV.chord_nonneg X.toPV w x y)
     (Mist.Rule.bridge_nn q2 q6 true q35 q45) :) :); (Tropic.Lin.finish Mist.kit q7 true q4 true (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro Mist.kit q7 0 q4 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))
                                                        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))))
                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8)))))
                                                        (Tropic.Lin.plus _ _ _ _ _ q26 _ q43) 0 (@Tropic.checked _ q7 _ 17 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q17 q47) :)
   have q54 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q2)) (Tropic.Op.leSub Mist.kit q3 q2) (chord_le_gap X w x y)
   have q56 := fun (q53 : ¬Tropic.Good Mist.kit true false q2) => Mist.Rule.bridge_np q3 q2 true q54 q53 (PV.chord_nonneg X.toPV w x y)
   have q65 := fun (q1 : ¬q2 = q3) => have q52 := (fun (q15 : Tropic.Good Mist.kit true false q16) => have q50 := (Tropic.Step.sign_zero _ _ q15 (Classical.byContradiction q49) :); have q51 := (@Iff.mpr _
     (Tropic.Good Mist.kit false false q16) (Tropic.Op.eqSub Mist.kit q2 q3) q50 :); (q1 q51 :) :); have q58 := (fun (q14 : Tropic.Good Mist.kit true true q3) => Mist.Rule.bridge_pn q2 q3 true q52 q14 (Classical.byContradiction q56) :);
     have q59 := (Tropic.Lin.ofGood _ _ true q4 true _ _ (@Tropic.spot_intro _ q7 3 _ 17 rfl rfl) (Mist.Rule.bridge_lr q3 q2 false q54 q58) :); have q60 := (Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 3))) q59 :); have q63 := (fun (q61 : Tropic.Good Mist.kit true true q2) => Mist.Rule.bridge_pn q2 q3 true q52 (Mist.Rule.bridge_nn q3 q2 true q54 q61) (Classical.byContradiction q56) :);
     (Tropic.Lin.finish Mist.kit q7 true q4 false (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
        (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 17 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) q60 0 (@Tropic.checked _ q7 _ 17 rfl rfl) (Mist.Rule.bridge_sr q2 q3 false q52 q63) :)
   exact Classical.byContradiction q65)

end MetricInput

end SAV.AV
