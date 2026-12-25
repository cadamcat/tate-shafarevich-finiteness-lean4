-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.Stamp
public import OAI.NumberTheory.ShaFiniteness.Jets.Cauchy
public import OAI.NumberTheory.ShaFiniteness.Jets.Based

/-!
## Fixed algebraic functions are bounded on suitable disks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC FF Filter Real

variable {E : Geo} {K : Amb} [NumberField K] {P : Pt}

namespace Stamp

variable (x : Stamp E)

def disk (P : Pt) : Disk E x.w :=
  ⟨P,(x.M^32)⁻¹, by (set_option backward.isDefEq.respectTransparency false in
                     have q2 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit x.M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32) 31 rfl
                     have q3 := @Eq.refl ℝ (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                     have q4 := RankCircuits.Tropic.Step.inv_good _ _ _ q3 false false
                     have q6 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                       (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                     have q9 := RankCircuits.Tropic.Step.inv_good _ _ _ q3 true false
                     have q10 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit x.M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32) 16 rfl
                     have q14 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (Geo.slack E x.w) x.M
                     have q15 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Geo.slack E x.w) x.M)) q14 (@slack E x)
                     have q18 := fun (q1 : (¬0 < (x.M ^ 32)⁻¹ :)) => have q8 := (fun (q5 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                       (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) => have q7 := (@Iff.mpr (0 < (x.M ^ 32)⁻¹ :) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                       (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) q6 q5 :); (q1 q7 :) :); have q11 := (RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q9 q10) (Classical.byContradiction q8) :); have q12 := (@Iff.mp
                       (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false x.M) q2 (Iff.mp q4 q11) :);
                       have q13 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit x.M true q12 :); have q16 := (RankCircuits.Mist.Rule.bridge_nn (Geo.slack E x.w) x.M true q15 q13 :); have q17 := (RankCircuits.Mist.Rule.bridge_nn
                       (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) (Geo.slack E x.w) true (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ _ _) (@And.left _ _ (@Geo.slack_basic E _))) q16 :); (RankCircuits.Tropic.Step.pos_one _ q17 :)
                     exact Classical.byContradiction q18), by (set_option backward.isDefEq.respectTransparency false in
                                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                               let q3 := World.loss x.w 2
                                                               let q4 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)
                                                               let q5 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q3 q4
                                                               let q6 := log q5
                                                               let q7 : ℝ := RankCircuits.Tropic.Step.one RankCircuits.Mist.kit
                                                               let q8 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 (log q7)
                                                               let q9 := Geo.slack E x.w
                                                               have q10 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                 ({ base := 337, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                      (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                      fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) fun h =>
                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6)))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                 (fun h => q8) fun h => log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q9) (log x.M)) fun h => log q9) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q3) (log q9)))) }) 0 (log
                                                                 (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) 337 rfl rfl
                                                               have q11 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                 ({ base := 337, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                      (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                      fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) fun h =>
                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6)))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                 (fun h => q8) fun h => log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q9) (log x.M)) fun h => log q9) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q3) (log q9)))) }) 1 (log x.M) 337 rfl rfl
                                                               have q12 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q10 _ _ q11 _ _ (RankCircuits.Mist.Rule.log_pow x.M 32)
                                                               have q13 := RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 2 _ 337 rfl rfl) _ _ q10 _ _
                                                                 (@RankCircuits.Tropic.spot_intro _ _ 3 _ 337 rfl rfl) (@RankCircuits.Mist.Rule.log_inv _))
                                                               have q14 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                 ({ base := 337, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                      (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                      fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) fun h =>
                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6)))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                 (fun h => q8) fun h => log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q9) (log x.M)) fun h => log q9) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q3) (log q9)))) }) 4 (log q3) 337 rfl rfl
                                                               have q15 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                 ({ base := 337, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                      (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                      fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) fun h =>
                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6)))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                 (fun h => q8) fun h => log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q9) (log x.M)) fun h => log q9) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q3) (log q9)))) }) 2 (log q4) 337 rfl rfl
                                                               have q16 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                 ({ base := 337, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                      (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                      fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) fun h =>
                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6)))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                 (fun h => q8) fun h => log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q9) (log x.M)) fun h => log q9) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q3) (log q9)))) }) 5
                                                                 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) 337 rfl rfl
                                                               have q17 := @Eq.refl ℝ (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4))
                                                               have q18 := RankCircuits.Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q17
                                                               have q19 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                 ({ base := 337, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                      (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                      fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) fun h =>
                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6)))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                 (fun h => q8) fun h => log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q9) (log x.M)) fun h => log q9) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q3) (log q9)))) }) 6
                                                                 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6) 337 rfl rfl
                                                               have q20 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                 ({ base := 337, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                      (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                      fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) fun h =>
                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6)))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                 (fun h => q8) fun h => log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q9) (log x.M)) fun h => log q9) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q3) (log q9)))) }) 7 q6 337 rfl rfl
                                                               have q21 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6
                                                               have q22 := RankCircuits.Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q16 q21
                                                               have q23 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q18 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q22)
                                                               have q24 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q12 _ q13) _ q23
                                                               have q25 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q6 (log q7)
                                                               have q26 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 8 q8 337 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 9 _ 337 rfl rfl) _ _ q20 q25
                                                               have q27 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q9) (log x.M)
                                                               have q28 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 10 _ 337 rfl rfl) _ _ q11 _ _ (@RankCircuits.Tropic.spot_intro _ _ 11 _ 337 rfl rfl) q27
                                                               have q29 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q26) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q28 32)
                                                               have q30 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q7) (log q9)
                                                               have q31 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                 ({ base := 337, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                      (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                      fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) fun h =>
                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6)))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                 (fun h => q8) fun h => log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q9) (log x.M)) fun h => log q9) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q3) (log q9)))) }) 12
                                                                 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9)) 337 rfl rfl
                                                               have q32 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                 ({ base := 337, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                      (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                      fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) fun h =>
                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6)))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                 (fun h => q8) fun h => log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q9) (log x.M)) fun h => log q9) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q3) (log q9)))) }) 11 (log q9) 337 rfl rfl
                                                               have q33 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                 ({ base := 337, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                      (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                      fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) fun h =>
                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6)))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                 (fun h => q8) fun h => log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q9) (log x.M)) fun h => log q9) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q3) (log q9)))) }) 9 (log q7) 337 rfl rfl
                                                               have q34 := RankCircuits.Tropic.Lin.radd _ _ _ _ q31 _ _ q32 _ _ q33 q30
                                                               have q35 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q3) (log q9)
                                                               have q36 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 13 _ 337 rfl rfl) _ _ q32 _ _ q14 q35
                                                               have q37 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q34 31) _ q36
                                                               have q38 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q24 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q29 _ q37)
                                                               let q41 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q5 q7
                                                               have q42 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q5 q7
                                                               have q45 := RankCircuits.Tropic.Step.pos_one RankCircuits.Mist.kit
                                                               have q47 := RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q4) true false
                                                               have q48 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit x.M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32) 16 rfl
                                                               have q53 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit x.M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32) 31 rfl
                                                               have q56 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q9 x.M
                                                               have q57 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q9 x.M)) q56 (@slack E x)
                                                               have q59 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q3 q9
                                                               have q60 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q3 q9)) q59 (@And.right _ _
                                                                 (@Geo.slack_basic E _))
                                                               have q68 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                               have q69 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                 ({ base := 337, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                      (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                      fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) fun h =>
                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6)))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                 (fun h => q8) fun h => log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q9) (log x.M)) fun h => log q9) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q3) (log q9)))) }) 3
                                                                 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 337 rfl rfl
                                                               have q70 := RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q69 (RankCircuits.Tropic.Step.of_zero _ _ true q68)
                                                               have q79 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                 ({ base := 337, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                      (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                      fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) fun h =>
                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6)))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                 (fun h => q8) fun h => log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q9) (log x.M)) fun h => log q9) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q3) (log q9)))) }) 10
                                                                 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q9) (log x.M)) 337 rfl rfl
                                                               have q82 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (log q7) false log_one
                                                               have q83 := RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q33 q82
                                                               have q84 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 337 9)) q83 32
                                                               have q85 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q7 q9
                                                               have q86 := @Iff.mp (1 ≤ q9) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q7 q9)) q85 (@And.left _ _
                                                                 (@Geo.slack_basic E _))
                                                               have q87 := RankCircuits.Mist.Rule.bridge_lr q7 q9 false q86 q45
                                                               have q88 := RankCircuits.Tropic.Lin.ofGood _ _ true q8 true _ _ q31 q87
                                                               have q89 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 337 12))) q88 31
                                                               have q95 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                 ({ base := 337, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                      (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                      fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) fun h =>
                                                                      RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6)))
                                                                      (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                 (fun h => q8) fun h => log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q9) (log x.M)) fun h => log q9) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h =>
                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q3) (log q9)))) }) 13
                                                                 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q3) (log q9)) 337 rfl rfl
                                                               have q103 := fun (q1 : (¬q3 * (x.M ^ 32)⁻¹ ≤ 1 :)) => have q44 := (fun (q40 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q41) => have q43 := (@Iff.mpr
                                                                 (q3 * (x.M ^ 32)⁻¹ ≤ 1 :) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q41) q42 (RankCircuits.Tropic.Step.sign_cover _ _ q40) :); (q1 q43 :) :); have q51 := (fun
                                                                 (q39 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) => have q46 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q3 true q39 :);
                                                                 have q49 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q5 (@Eq.refl ℝ q5) _ _ q46 (Iff.mpr q47 q48) :); (RankCircuits.Mist.Rule.bridge_np q5 q7 false
                                                                 (Classical.byContradiction q44) q45 q49 :) :); have q64 := (fun (q52 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q4) => have q54 := (@Iff.mp
                                                                 (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                                                                 (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false x.M) q53 (@Iff.mp _ _ (@RankCircuits.Tropic.Step.inv_good _ _ q4 (@Eq.refl ℝ q4) _ _) q52) :);
                                                                 have q55 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit x.M true q54 :); have q58 := (RankCircuits.Mist.Rule.bridge_nn q9 x.M true q57 q55 :);
                                                                 have q61 := (RankCircuits.Mist.Rule.bridge_nn q3 q9 true q60 q58 :); have q62 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q3 q4 q5
                                                                 (@Eq.refl ℝ q5) true false q61 (Iff.mpr q47 q48) :); (RankCircuits.Mist.Rule.bridge_np q5 q7 false (Classical.byContradiction q44) q45 q62 :) :);
                                                                 have q65 := (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q3 q4 q5 rfl q51 q64 :); have q66 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit
                                                                 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6) false
                                                                 (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q65) :); have q67 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q19 q66 :); have q71 := (RankCircuits.Tropic.Lin.plus _ _ _ _
                                                                 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 337 3))) q70 (RankCircuits.Tropic.Pack.spot (Nat.pow 337 6)) q67 :);
                                                                 have q72 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ (RankCircuits.Tropic.Lin.ofZero _ _ true q8 _ q38) _ q71 :); have q77 := (fun
                                                                 (q73 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q9) => have q74 := (RankCircuits.Mist.Rule.bridge_nn q3 q9 true q60 q73 :);
                                                                 have q75 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q3 q4 q5 (@Eq.refl ℝ q5) true false q74 (Iff.mpr q47 q48) :);
                                                                 (RankCircuits.Mist.Rule.bridge_np q5 q7 false (Classical.byContradiction q44) q45 q75 :) :); have q78 := (RankCircuits.Mist.Rule.bridge_lr q9 x.M false q57 q77 :);
                                                                 have q80 := (RankCircuits.Tropic.Lin.ofGood _ _ true q8 true _ _ q79 q78 :); have q81 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap
                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 337 10))) q80 32 :); have q93 := (fun (q90 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q3) =>
                                                                 have q91 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q5 rfl _ _ q90 (Iff.mpr q47 q48) :); (RankCircuits.Mist.Rule.bridge_np q5 q7 false
                                                                 (Classical.byContradiction q44) q45 q91 :) :); have q94 := (RankCircuits.Mist.Rule.bridge_lr q3 q9 false q60 q93 :);
                                                                 have q96 := (RankCircuits.Tropic.Lin.ofGood _ _ true q8 true _ _ q95 q94 :); have q97 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q89 (RankCircuits.Tropic.Pack.swap
                                                                 (RankCircuits.Tropic.Pack.spot (Nat.pow 337 13))) q96 :); have q98 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q84 _ q81) _ q97 :);
                                                                 have q100 := (fun (q99 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q41) => q1 (@Iff.mpr _ _ q42 q99) :);
                                                                 have q101 := (RankCircuits.Mist.Rule.bridge_s q5 q7 false q100 q45 :);
                                                                 (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit ({ base := 337, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log
                                                                                                                            (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1
                                                                                                                            (fun h => log x.M) fun h => log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                                                                            fun h => log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                                                                            RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) fun h =>
                                                                                                                            RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                                                                                                                            (log q4)) q6))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                                    (fun h => q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => q8) fun h => log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                    (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q9) (log x.M)) fun h => log q9)
                                                                    (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9)) fun h =>
                                                                    RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q3) (log q9)))) }) true q8 true (RankCircuits.Tropic.Pack.spot (Nat.pow 337 8))
                                                                    (@RankCircuits.Tropic.spot_intro _ _ 8 _ 337 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                                    (Nat.pow 337 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 337 1)) 32))) (RankCircuits.Tropic.Pack.swap
                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 337 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 337 0)))
                                                                    (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 337 3)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 337 4)) (RankCircuits.Tropic.Pack.spot (Nat.pow 337 2))) (RankCircuits.Tropic.Pack.swap
                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 337 5)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 337 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 337 7))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                    (Nat.pow 337 5))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                                    (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 337 8)) (RankCircuits.Tropic.Pack.spot (Nat.pow 337 9))) (RankCircuits.Tropic.Pack.swap
                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 337 7))))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 337 10)) (RankCircuits.Tropic.Pack.spot (Nat.pow 337 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                    (Nat.pow 337 11)))) 32)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 337 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 337 11))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                    (Nat.pow 337 9)))) 31) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 337 13)) (RankCircuits.Tropic.Pack.spot
                                                                    (Nat.pow 337 11))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 337 4))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 337 3))) (RankCircuits.Tropic.Pack.spot (Nat.pow 337 6)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                    (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 337 9)) 32) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 337 10))) 32)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                    (RankCircuits.Tropic.Pack.spot (Nat.pow 337 12))) 31) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 337 13))))))
                                                                    (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q72 _ q98) 0 (@RankCircuits.Tropic.checked _ _ _ 337 rfl rfl) q101 :)
                                                               exact Classical.byContradiction q103)⟩

@[simp] lemma radius : (x.disk P).r = (x.M^32)⁻¹ := rfl
@[simp] lemma center : (x.disk P).center = P := rfl

lemma tiny : (x.disk P).Tiny := by rw [Disk.Tiny,radius]; (set_option backward.isDefEq.respectTransparency false in
                                                           let q2 := Geo.slack E x.w
                                                           have q3 := RankCircuits.Mist.Rule.log_inv (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)
                                                           let q4 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)
                                                           let q5 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q2 32
                                                           let q6 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q4 q5
                                                           let q7 := log q6
                                                           let q8 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q7 (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit))
                                                           have q9 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                             ({ base := 211, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                  (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h =>
                                                                  log q5) fun h => log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) q7) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (log q2) (log x.M)))) }) 2 (log q4) 211 rfl rfl
                                                           have q10 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                             ({ base := 211, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                  (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h =>
                                                                  log q5) fun h => log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) q7) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (log q2) (log x.M)))) }) 0 (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) 211 rfl rfl
                                                           have q11 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                             ({ base := 211, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                  (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h =>
                                                                  log q5) fun h => log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) q7) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (log q2) (log x.M)))) }) 3 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 211 rfl rfl
                                                           have q12 := RankCircuits.Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 q3
                                                           have q13 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                             ({ base := 211, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                  (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h =>
                                                                  log q5) fun h => log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) q7) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (log q2) (log x.M)))) }) 4 (log q5) 211 rfl rfl
                                                           have q14 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                             ({ base := 211, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                  (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h =>
                                                                  log q5) fun h => log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) q7) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (log q2) (log x.M)))) }) 5 (log q2) 211 rfl rfl
                                                           have q15 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q13 _ _ q14 _ _ (RankCircuits.Mist.Rule.log_pow q2 32)
                                                           have q16 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q12) _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q15)
                                                           have q17 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rscale _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 0 _ 211 rfl rfl) _ _
                                                             (@RankCircuits.Tropic.spot_intro _ _ 1 _ 211 rfl rfl) 1 32 (@RankCircuits.Mist.Rule.log_pow _ 32)) _ q16
                                                           have q18 := RankCircuits.Tropic.Lin.radd _ _ _ _ q9 _ _ q13 _ _ (@RankCircuits.Tropic.spot_intro _ _ 6 _ 211 rfl rfl) rfl
                                                           have q19 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                             ({ base := 211, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                  (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h =>
                                                                  log q5) fun h => log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) q7) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (log q2) (log x.M)))) }) 7 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) q7) 211 rfl rfl
                                                           have q20 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                             ({ base := 211, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                  (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h =>
                                                                  log q5) fun h => log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) q7) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (log q2) (log x.M)))) }) 8 q7 211 rfl rfl
                                                           have q21 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                             ({ base := 211, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                  (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h =>
                                                                  log q5) fun h => log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) q7) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (log q2) (log x.M)))) }) 6 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) 211 rfl rfl
                                                           have q22 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) q7
                                                           have q23 := RankCircuits.Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q21 q22
                                                           have q24 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q18 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q23)
                                                           have q25 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q7 (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit))
                                                           have q26 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 9 q8 211 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 10 _ 211 rfl rfl) _ _ q20 q25
                                                           have q27 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q2) (log x.M)
                                                           have q28 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 11 _ 211 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 1 _ 211 rfl rfl) _ _ q14 q27
                                                           have q29 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q26) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q28 32)
                                                           have q30 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q17 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q24 _ q29)
                                                           have q31 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                           have q32 := RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q11 (RankCircuits.Tropic.Step.of_zero _ _ true q31)
                                                           have q33 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ (RankCircuits.Tropic.Lin.ofZero _ _ true q8 _ q30) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                             (Nat.pow 211 3))) q32
                                                           let q36 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)
                                                           have q37 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q6 (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)
                                                           have q40 := RankCircuits.Tropic.Step.pos_one RankCircuits.Mist.kit
                                                           have q41 := RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q4) true true
                                                           have q42 := RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q4) false false
                                                           have q44 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q2 q5 16 rfl
                                                           have q50 := RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q4) true false
                                                           have q51 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit x.M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32) 16 rfl
                                                           have q59 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2
                                                           have q60 := @Iff.mp (1 ≤ q2) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2)) q59 (@And.left _ _ (@Geo.slack_basic E _))
                                                           have q62 := fun (q58 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q2) => have q61 := (RankCircuits.Mist.Rule.bridge_nn
                                                             (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2 true q60 q58 :); (RankCircuits.Tropic.Step.pos_one _ q61 :)
                                                           have q63 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 x.M
                                                           have q64 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 x.M)) q63 (@slack E x)
                                                           have q65 := RankCircuits.Mist.Rule.bridge_lr q2 x.M false q64 q62
                                                           have q66 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                             ({ base := 211, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                  (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h =>
                                                                  log q5) fun h => log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) q7) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (log q2) (log x.M)))) }) 11 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M)) 211 rfl rfl
                                                           have q67 := RankCircuits.Tropic.Lin.ofGood _ _ true q8 true _ _ q66 q65
                                                           have q68 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 211 11))) q67 32
                                                           have q69 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) false log_one
                                                           have q70 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                             ({ base := 211, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                  (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q4))
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h =>
                                                                  log q5) fun h => log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                             RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) q7) fun h => q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q8)
                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                             (log q2) (log x.M)))) }) 10 (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) 211 rfl rfl
                                                           have q71 := RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q70 q69
                                                           have q72 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 211 10)) q71 _ q68
                                                           have q78 := fun (q1 : (¬(x.M ^ 32)⁻¹ * q2 ^ 32 ≤ 1 :)) => have q39 := (fun (q35 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q36) => have q38 := (@Iff.mpr
                                                             ((x.M ^ 32)⁻¹ * q2 ^ 32 ≤ 1 :) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q36) q37 (RankCircuits.Tropic.Step.sign_cover _ _ q35) :); (q1 q38 :) :); have q47 := (fun
                                                             (q34 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q4) => have q43 := (RankCircuits.Tropic.Step.of_zero _ _ true (Iff.mp q42 q34) :);
                                                             have q45 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false (Iff.mpr q41 q43) q44 :); (RankCircuits.Mist.Rule.bridge_np q6
                                                             (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) false (Classical.byContradiction q39) q40 q45 :) :); have q54 := (fun
                                                             (q48 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q5) => have q49 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q5 true q48 :);
                                                             have q52 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q6) _ _ (Iff.mpr q50 q51) q49 :); (RankCircuits.Mist.Rule.bridge_np q6
                                                             (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) false (Classical.byContradiction q39) q40 q52 :) :);
                                                             have q55 := (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q4 q5 q6 (@Eq.refl ℝ q6) q47 q54 :); have q56 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit
                                                             (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) q7) false (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q55) :);
                                                             have q57 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q19 q56 :); have q73 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot
                                                             (Nat.pow 211 7)) q57 _ q72 :); have q75 := (fun (q74 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q36) => q1 (@Iff.mpr _ _ q37 q74) :);
                                                             have q76 := (RankCircuits.Mist.Rule.bridge_s q6 (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) false q75 q40 :);
                                                             (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit ({ base := 211, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log
                                                                                                                        (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h =>
                                                                                                                        log x.M) fun h => log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h =>
                                                                                                                        RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q5)
                                                                                                                        fun h => log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
                                                                (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h =>
                                                                RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q4) (log q5)) q7) fun h => q7))
                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q8) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h => log
                                                                (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M)))) }) true q8 true
                                                                (RankCircuits.Tropic.Pack.spot (Nat.pow 211 9)) (@RankCircuits.Tropic.spot_intro _ _ 9 _ 211 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 211 0)) 1)
                                                                (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 211 1)) 32))) (RankCircuits.Tropic.Pack.plus
                                                                (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 211 2)) (RankCircuits.Tropic.Pack.spot
                                                                (Nat.pow 211 0))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 211 3))))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                                (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 211 4)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                                (Nat.pow 211 5)) 32)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                (RankCircuits.Tropic.Pack.spot (Nat.pow 211 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 211 4))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                (Nat.pow 211 6)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 211 7))
                                                                (RankCircuits.Tropic.Pack.spot (Nat.pow 211 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 211 6)))))) (RankCircuits.Tropic.Pack.plus
                                                                (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 211 9)) (RankCircuits.Tropic.Pack.spot
                                                                (Nat.pow 211 10))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 211 8))))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                                                                (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 211 11)) (RankCircuits.Tropic.Pack.spot (Nat.pow 211 1))) (RankCircuits.Tropic.Pack.swap
                                                                (RankCircuits.Tropic.Pack.spot (Nat.pow 211 5)))) 32)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 211 3)))) (RankCircuits.Tropic.Pack.plus
                                                                (RankCircuits.Tropic.Pack.spot (Nat.pow 211 7)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 211 10)) (RankCircuits.Tropic.Pack.times
                                                                (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 211 11))) 32)))) (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q33 _ q73) 0
                                                                (@RankCircuits.Tropic.checked _ _ _ 211 rfl rfl) q76 :)
                                                           exact Classical.byContradiction q78)

lemma smaller (n) [NeZero n] (Q) (h : Q ∈ (x.boost n).disk P) : Q ∈ x.disk P := by
  rw [Disk.mem_iff,radius,center,boost_M,boost_w] at h
  rw [Disk.mem_iff,radius,center]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := Model.rho E.toModel x.w (Q - P)
   let q3 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32
   let q4 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q3
   let q5 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (x.M ^ n) 32)
   let q6 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q5) (log q2)
   have q7 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit (({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                         (fun h => log q3) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h =>
                                                                         RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))))
                                                                         (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
     (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (x.M ^ n) 32)) fun h => log (x.M ^ n))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q5) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6)
     fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log x.M) (log (x.M ^ n))))) } : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit)) :) 0 (log q3) 209 rfl rfl
   have q8 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit (({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                         (fun h => log q3) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h =>
                                                                         RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))))
                                                                         (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
     (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (x.M ^ n) 32)) fun h => log (x.M ^ n))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q5) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6)
     fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log x.M) (log (x.M ^ n))))) } : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit)) :) 1 (log x.M) 209 rfl rfl
   have q9 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q7 _ _ q8 _ _ (RankCircuits.Mist.Rule.log_pow x.M 32)
   have q10 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 2 _ 209 rfl rfl) _ _ q7 _ _ (@RankCircuits.Tropic.spot_intro _ _ 3 _ 209 rfl rfl) (RankCircuits.Mist.Rule.log_inv q3)
   have q11 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit (({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                          (fun h => log q3) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h =>
                                                                          RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => log q2)
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (x.M ^ n) 32)) fun h => log (x.M ^ n))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q5)
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log x.M) (log (x.M ^ n))))) } : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit)) :) 4
     (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2)) 209 rfl rfl
   have q12 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit (({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                          (fun h => log q3) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h =>
                                                                          RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => log q2)
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (x.M ^ n) 32)) fun h => log (x.M ^ n))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q5)
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log x.M) (log (x.M ^ n))))) } : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit)) :) 5 (log q2) 209 rfl rfl
   have q13 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit (({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                          (fun h => log q3) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h =>
                                                                          RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => log q2)
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (x.M ^ n) 32)) fun h => log (x.M ^ n))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q5)
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log x.M) (log (x.M ^ n))))) } : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit)) :) 2 (log q4) 209 rfl rfl
   have q14 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q4) (log q2)
   have q15 := RankCircuits.Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q14
   have q16 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q9) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q10 _ q15)
   have q17 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit (({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                          (fun h => log q3) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h =>
                                                                          RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => log q2)
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (x.M ^ n) 32)) fun h => log (x.M ^ n))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q5)
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log x.M) (log (x.M ^ n))))) } : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit)) :) 6 (log
     (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (x.M ^ n) 32) :) 209 rfl rfl
   have q18 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit (({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                          (fun h => log q3) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h =>
                                                                          RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => log q2)
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (x.M ^ n) 32)) fun h => log (x.M ^ n))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q5)
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log x.M) (log (x.M ^ n))))) } : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit)) :) 7 (log
     (x.M ^ n) :) 209 rfl rfl
   have q19 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q17 _ _ q18 _ _ (RankCircuits.Mist.Rule.log_pow (x.M ^ n :) 32)
   have q20 := RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 8 _ 209 rfl rfl) _ _ q17 _ _ (@RankCircuits.Tropic.spot_intro _ _ 3 _ 209 rfl rfl)
     (@RankCircuits.Mist.Rule.log_inv _))
   have q21 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit (({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                          (fun h => log q3) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h =>
                                                                          RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => log q2)
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (x.M ^ n) 32)) fun h => log (x.M ^ n))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q5)
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log x.M) (log (x.M ^ n))))) } : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit)) :) 9 q6 209 rfl rfl
   have q22 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit (({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                          (fun h => log q3) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h =>
                                                                          RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => log q2)
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (x.M ^ n) 32)) fun h => log (x.M ^ n))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q5)
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log x.M) (log (x.M ^ n))))) } : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit)) :) 8 (log q5) 209 rfl rfl
   have q23 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q5) (log q2)
   have q24 := RankCircuits.Tropic.Lin.radd _ _ _ _ q21 _ _ q12 _ _ q22 q23
   have q25 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log x.M) (log (x.M ^ n) :)
   have q26 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 10 _ 209 rfl rfl) _ _ q18 _ _ q8 q25
   have q27 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q24) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q26 32)
   have q28 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q19 _ q20) _ q27
   have q29 := RankCircuits.Tropic.Lin.ofZero _ _ true q6 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q16 _ q28)
   have q30 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q4 q2
   have q32 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit q2 q4
   have q36 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit x.M q3 31 rfl
   have q37 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q3 q4 (@Eq.refl ℝ q4) false false
   have q38 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q3 q4 (@Eq.refl ℝ q4) true false
   have q39 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit x.M q3 16 rfl
   let q43 := Geo.slack E x.w
   have q44 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q43 x.M
   have q45 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q43 x.M)) q44 (@slack E x)
   have q48 := fun (q35 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q4) => have q40 := (RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q38 q39) q35 :); have q41 := (@Iff.mp
     (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false x.M) q36 (Iff.mp q37 q40) :);
     have q42 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit x.M true q41 :); have q46 := (RankCircuits.Mist.Rule.bridge_nn q43 x.M true q45 q42 :); have q47 := (RankCircuits.Mist.Rule.bridge_nn
     (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q43 true (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ _ _) (@And.left _ _ (@Geo.slack_basic E _))) q46 :); (RankCircuits.Tropic.Step.pos_one _ q47 :)
   have q53 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q43
   have q54 := @Iff.mp (1 ≤ q43) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q43)) q53 (@And.left _ _
     (@Geo.slack_basic E _))
   have q56 := fun (q51 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true x.M) => have q52 := (RankCircuits.Mist.Rule.bridge_nn q43 x.M true q45 q51 :); have q55 := (RankCircuits.Mist.Rule.bridge_nn
     (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q43 true q54 q52 :); (RankCircuits.Tropic.Step.pos_one _ q55 :)
   have q57 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit x.M (x.M ^ n :)
   have q58 := @IsOrderedRing.toPosMulMono _ _ _ instIsOrderedRing
   have q59 := @le_self_pow₀ _ _ _ _ _ Real.instZeroLEOneClass q58 (@one E x) (@NeZero.ne _ _ _ qi1)
   have q60 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit x.M (x.M ^ n)) :) q57 q59
   have q61 := RankCircuits.Mist.Rule.bridge_lr x.M (x.M ^ n :) false q60 q56
   have q62 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit (({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                          (fun h => log q3) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h =>
                                                                          RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => log q2)
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (x.M ^ n) 32)) fun h => log (x.M ^ n))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q5)
     (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log x.M) (log (x.M ^ n))))) } : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit)) :) 10
     (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log x.M) (log (x.M ^ n)) :) 209 rfl rfl
   have q63 := RankCircuits.Tropic.Lin.ofGood _ _ true q6 true _ _ q62 q61
   have q64 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 209 10))) q63 32
   have q67 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit q2 q5
   have q68 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q5 q2
   have q70 := fun (q66 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q5 q2)) => have q69 := (@Iff.mpr _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true
     (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q5 q2)) q68 q66 :); (Iff.mp q67 h q69 :)
   have q81 := fun (q1 : (¬q2 < (x.M ^ 32)⁻¹ :)) => have q33 := (fun (q31 : ¬RankCircuits.Tropic.Op.le RankCircuits.Mist.kit q4 q2) => q1 (Iff.mpr q32 q31) :); have q34 := (@Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true
     (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q4 q2)) q30 (Classical.byContradiction q33) :); have q49 := (RankCircuits.Mist.Rule.bridge_lr q4 q2 false q34 q48 :);
     have q50 := (RankCircuits.Tropic.Lin.ofGood _ _ true q6 true _ _ q11 q49 :); have q65 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 209 4))) q50 _ q64 :);
     have q78 := (fun (q71 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q2) => have q72 := (RankCircuits.Mist.Rule.bridge_nn q4 q2 true q34 q71 :); have q73 := (RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q38 q39) q72 :);
     have q74 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false x.M) q36 (Iff.mp q37 q73) :);
     have q75 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit x.M true q74 :); have q76 := (RankCircuits.Mist.Rule.bridge_nn q43 x.M true q45 q75 :); have q77 := (RankCircuits.Mist.Rule.bridge_nn
     (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q43 true q54 q76 :); (RankCircuits.Tropic.Step.pos_one _ q77 :) :); have q79 := (RankCircuits.Mist.Rule.bridge_s q5 q2 false q70 q78 :);
     (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit (({ base := 209, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                 (fun h => log q3) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h =>
                                                                 RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2))))
                                                                 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6
        (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (x.M ^ n) 32)) fun h => log (x.M ^ n))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q5) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h =>
        q6) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log x.M) (log (x.M ^ n))))) } : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit)) :) true q6 true (RankCircuits.Tropic.Pack.spot (Nat.pow 209 9))
        (@RankCircuits.Tropic.spot_intro _ _ 9 _ 209 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
        (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 209 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 209 1)) 32)))) (RankCircuits.Tropic.Pack.plus
        (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 209 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 209 0))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
        (Nat.pow 209 3)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 209 4)) (RankCircuits.Tropic.Pack.spot (Nat.pow 209 5))) (RankCircuits.Tropic.Pack.swap
        (RankCircuits.Tropic.Pack.spot (Nat.pow 209 2)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 209 6)) 1)
        (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 209 7)) 32))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
        (RankCircuits.Tropic.Pack.spot (Nat.pow 209 8)) (RankCircuits.Tropic.Pack.spot (Nat.pow 209 6))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 209 3)))))) (RankCircuits.Tropic.Pack.plus
        (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 209 9)) (RankCircuits.Tropic.Pack.spot (Nat.pow 209 5))) (RankCircuits.Tropic.Pack.swap
        (RankCircuits.Tropic.Pack.spot (Nat.pow 209 8))))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 209 10)) (RankCircuits.Tropic.Pack.spot
        (Nat.pow 209 7))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 209 1)))) 32)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 209 4)))
        (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 209 10))) 32))) (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q29 _ q65) 0 (@RankCircuits.Tropic.checked _ _ _ 209 rfl rfl) q79 :)
   exact Classical.byContradiction q81)

lemma param : (x.disk P).Holds (param E P) x.M :=
  x.tiny.param.mono (by rw [radius]; (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := Geo.slack E x.w
                                      let q3 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)
                                      let q4 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q2 12
                                      let q5 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q3 q4
                                      let q6 := log q5
                                      let q7 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 (log x.M)
                                      have q8 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 299, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q3))
                                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q4) fun h => log q2)))
                                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6) fun h => q6)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h =>
                                        q7) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log
                                        (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log q2)) fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 0 (log
                                        (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) 299 rfl rfl
                                      have q9 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 299, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q3))
                                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q4) fun h => log q2)))
                                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6) fun h => q6)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h =>
                                        q7) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log
                                        (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log q2)) fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 1 (log x.M) 299 rfl rfl
                                      have q10 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q8 _ _ q9 _ _ (RankCircuits.Mist.Rule.log_pow x.M 32)
                                      have q11 := RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 2 _ 299 rfl rfl) _ _ q8 _ _
                                        (@RankCircuits.Tropic.spot_intro _ _ 3 _ 299 rfl rfl) (@RankCircuits.Mist.Rule.log_inv _))
                                      have q12 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 299, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q3))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q4) fun h => log q2)))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6) fun h => q6)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h =>
                                        q7) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log
                                        (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log q2)) fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 4 (log q4) 299 rfl rfl
                                      have q13 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 299, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q3))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q4) fun h => log q2)))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6) fun h => q6)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h =>
                                        q7) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log
                                        (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log q2)) fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 5 (log q2) 299 rfl rfl
                                      have q14 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ (RankCircuits.Mist.Rule.log_pow q2 12)
                                      have q15 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 2 _ 299 rfl rfl) _ _ q12 _ _ (@RankCircuits.Tropic.spot_intro _ _ 6 _ 299 rfl rfl) rfl
                                      have q16 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                      have q17 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q10 _ q11) _ q16
                                      have q18 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 299, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q3))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q4) fun h => log q2)))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6) fun h => q6)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h =>
                                        q7) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log
                                        (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log q2)) fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 7 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6) 299 rfl rfl
                                      have q19 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 299, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q3))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q4) fun h => log q2)))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6) fun h => q6)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h =>
                                        q7) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log
                                        (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log q2)) fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 8 q6 299 rfl rfl
                                      have q20 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 299, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q3))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q4) fun h => log q2)))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6) fun h => q6)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h =>
                                        q7) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log
                                        (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log q2)) fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 6 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3)
                                        (log q4)) 299 rfl rfl
                                      have q21 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6
                                      have q22 := RankCircuits.Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 q21
                                      have q23 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q6 (log x.M)
                                      have q24 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 9 q7 299 rfl rfl) _ _ q9 _ _ q19 q23
                                      have q25 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q22) _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q24)
                                      have q26 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q2) (log x.M)
                                      have q27 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 10 _ 299 rfl rfl) _ _ q9 _ _ q13 q26
                                      have q28 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log q2)
                                      have q29 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 11 _ 299 rfl rfl) _ _ q13 _ _ (@RankCircuits.Tropic.spot_intro _ _ 12 _ 299 rfl rfl) q28
                                      have q30 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q27 33) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q29 21)
                                      have q31 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q17 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q25 _ q30)
                                      let q34 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q5 x.M
                                      have q35 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q5 x.M
                                      have q39 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 x.M
                                      have q40 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 x.M)) q39 (@slack E x)
                                      have q42 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2
                                      have q43 := @Iff.mp (1 ≤ q2) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2)) q42
                                        (@And.left _ _ (@Geo.slack_basic E _))
                                      have q45 := fun (q38 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true x.M) => have q41 := (RankCircuits.Mist.Rule.bridge_nn q2 x.M true q40 q38 :);
                                        have q44 := (RankCircuits.Mist.Rule.bridge_nn (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2 true q43 q41 :); (RankCircuits.Tropic.Step.pos_one _ q44 :)
                                      have q46 := RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q3) true true
                                      have q47 := RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q3) false false
                                      have q49 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit q2 q4 6 rfl
                                      have q55 := RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q3) true false
                                      have q56 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit x.M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32) 16 rfl
                                      have q63 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                      have q64 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 299, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q3))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q4) fun h => log q2)))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6) fun h => q6)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h =>
                                        q7) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log
                                        (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log q2)) fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 3
                                        (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 299 rfl rfl
                                      have q65 := RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q64 (RankCircuits.Tropic.Step.of_zero _ _ true q63)
                                      have q70 := fun (q68 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q2) => have q69 := (RankCircuits.Mist.Rule.bridge_nn
                                        (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2 true q43 q68 :); (RankCircuits.Tropic.Step.pos_one _ q69 :)
                                      have q71 := RankCircuits.Mist.Rule.bridge_lr q2 x.M false q40 q70
                                      have q72 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 299, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q3))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q4) fun h => log q2)))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6) fun h => q6)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h =>
                                        q7) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log
                                        (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log q2)) fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 10 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2)
                                        (log x.M)) 299 rfl rfl
                                      have q73 := RankCircuits.Tropic.Lin.ofGood _ _ true q7 true _ _ q72 q71
                                      have q74 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 299 10))) q73 33
                                      have q75 := RankCircuits.Tropic.Step.pos_one RankCircuits.Mist.kit
                                      have q76 := RankCircuits.Mist.Rule.bridge_lr (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2 false q43 q75
                                      have q77 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 299, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q3))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q4) fun h => log q2)))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6) fun h => q6)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h =>
                                        q7) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log
                                        (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log q2)) fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 11 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log
                                        (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log q2)) 299 rfl rfl
                                      have q78 := RankCircuits.Tropic.Lin.ofGood _ _ true q7 true _ _ q77 q76
                                      have q79 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 299 11))) q78 21
                                      have q80 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) false log_one
                                      have q81 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 299, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q3))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q4) fun h => log q2)))
                                                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6) fun h => q6)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h =>
                                        q7) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log
                                        (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log q2)) fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 12 (log
                                        (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) 299 rfl rfl
                                      have q82 := RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q81 q80
                                      have q83 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 299 12)) q82 21
                                      have q84 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q74 _ (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q83 _ q79)
                                      have q89 := fun (q1 : (¬(x.M ^ 32)⁻¹ * q2 ^ 12 ≤ x.M :)) => have q37 := (fun (q33 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q34) => have q36 := (@Iff.mpr _
                                        (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q34) q35 (RankCircuits.Tropic.Step.sign_cover _ _ q33) :); (q1 q36 :) :); have q52 := (fun
                                        (q32 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) => have q48 := (RankCircuits.Tropic.Step.of_zero _ _ true (Iff.mp q47 q32) :);
                                        have q50 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ false (Iff.mpr q46 q48) q49 :); (RankCircuits.Mist.Rule.bridge_np q5 x.M false (Classical.byContradiction q37) q45 q50 :) :);
                                        have q59 := (fun (q53 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q4) => have q54 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q4 true q53 :);
                                        have q57 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q5) _ _ (Iff.mpr q55 q56) q54 :); (RankCircuits.Mist.Rule.bridge_np q5 x.M false (Classical.byContradiction q37) q45 q57 :) :);
                                        have q60 := (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q3 q4 q5 (@Eq.refl ℝ q5) q52 q59 :); have q61 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit
                                        (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6) false (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q60) :);
                                        have q62 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q7 _ _ _ q18 q61 :); have q66 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                        (Nat.pow 299 3))) q65 (RankCircuits.Tropic.Pack.spot (Nat.pow 299 7)) q62 :); have q67 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ (RankCircuits.Tropic.Lin.ofZero _ _ true q7 _ q31) _ q66 :);
                                        have q86 := (fun (q85 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q34) => q1 (@Iff.mpr _ _ q35 q85) :); have q87 := (RankCircuits.Mist.Rule.bridge_s q5 x.M false q86 q45 :);
                                        (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit ({ base := 299, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h => log x.M) fun h => log q3)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                                   (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q4) fun h =>
                                                                                                   log q2))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                           RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q3) (log q4)) q6) fun h => q6)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h =>
                                           q7) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log
                                           (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log q2)) fun h => log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) true q7 true (RankCircuits.Tropic.Pack.spot (Nat.pow 299 9))
                                           (@RankCircuits.Tropic.spot_intro _ _ 9 _ 299 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                           (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 299 0)) 1) (RankCircuits.Tropic.Pack.swap
                                           (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 299 1)) 32))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                           (RankCircuits.Tropic.Pack.spot (Nat.pow 299 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 299 0))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 299 3))))))
                                           (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 299 4)) 1)
                                           (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 299 5)) 12)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                           (RankCircuits.Tropic.Pack.spot (Nat.pow 299 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 299 4))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 299 6))))))
                                           (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                           (Nat.pow 299 7)) (RankCircuits.Tropic.Pack.spot (Nat.pow 299 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 299 6))))) (RankCircuits.Tropic.Pack.swap
                                           (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 299 9)) (RankCircuits.Tropic.Pack.spot (Nat.pow 299 1))) (RankCircuits.Tropic.Pack.swap
                                           (RankCircuits.Tropic.Pack.spot (Nat.pow 299 8)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                           (RankCircuits.Tropic.Pack.spot (Nat.pow 299 10)) (RankCircuits.Tropic.Pack.spot (Nat.pow 299 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 299 5)))) 33)
                                           (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 299 11)) (RankCircuits.Tropic.Pack.spot (Nat.pow 299 5)))
                                           (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 299 12)))) 21)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                           (Nat.pow 299 3))) (RankCircuits.Tropic.Pack.spot (Nat.pow 299 7)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                           (Nat.pow 299 10))) 33) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 299 12)) 21) (RankCircuits.Tropic.Pack.times
                                           (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 299 11))) 21)))) (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q67 _ q84) 0 (@RankCircuits.Tropic.checked _ _ _ 299 rfl rfl) q87 :)
                                      exact Classical.byContradiction q89))

private lemma kernel (D : Divisor)
    (h : ∀ Q ∈ D.support, 1 ≤ E.rho x.w (P-Q) * x.M)
    (Y) (hy : Y ∈ x.disk P) :
    D Y = 0 ∧
    |log (Divisor.green E x.w D Y)| ≤
      (∑ Q ∈ D.support, (D Q).natAbs : ℕ) * log (x.M ^ 4) := by
  rw [Disk.mem_iff,radius,center] at hy
  have hl Q (hq : Q ∈ D.support) : (x.M^4)⁻¹ ≤ E.delta x.w (Y-Q) := by
    have := h Q hq
    rw [show P-Q = Y-Q - (Y-P) by abel] at this
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := E.delta x.w (Y - Q)
     have q3 := RankCircuits.Mist.Rule.log_inv (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 4)
     let q4 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 4)
     let q5 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2)
     let q6 := Model.rho E.toModel x.w (Y - Q - (Y - P))
     let q7 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q6 x.M
     let q8 : ℝ := RankCircuits.Tropic.Step.one RankCircuits.Mist.kit
     let q9 := Geo.slack E x.w
     let q10 := Model.rho E.toModel x.w (Y - Q)
     let q11 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q9 q10
     let q12 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q9 q2
     let q13 := Model.rho E.toModel x.w (Y - P)
     let q14 : ℝ := RankCircuits.Tropic.Op.sup RankCircuits.Mist.kit q10 q13
     have q15 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q16 := World.loss x.w 2
     let q17 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q16 q14
     let q18 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)
     let q19 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q18) (log q13)
     let q20 : (RankCircuits.Tropic.Basis RankCircuits.Mist.kit) := { base := 527, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log
                                                                        (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 4)) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log q4) fun h =>
                                                                        RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => q5)
                                                                        fun h => log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log q6) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h =>
                                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log x.M)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                        (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log x.M)) (log q7))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => log q7) fun h =>
                                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q8) (log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => log q8) fun h =>
                                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q9) (log x.M))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => log q9) fun h => log q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h =>
                                                                        RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q9) (log q10)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                                                        RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q9) (log q10)) (log q11)) fun h => log q11)))))
                                                                        (RankCircuits.Tropic.fork RankCircuits.Mist.kit 26 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 21 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19
       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q11)) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q9) (log q2))
       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q9) (log q2)) (log q12)) fun h => log q12))
       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 23 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 22 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q10) (log q12)) fun h =>
       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q14) (log q10)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 24 (fun h => log q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 25 (fun h => log q16) fun h =>
       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q16) (log q14))))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 31 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 28 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 27
       (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q16) (log q14)) (log q17)) fun h => log q17) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 29 (fun h =>
       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q17)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 30 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q16) (log q9)) fun h => log
       (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 33 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 32 (fun h => log q18) fun h => q19)
       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 34 (fun h => log q13) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 35 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q8)) fun h =>
       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q14) (log q13)))))) }
     have q21 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 2 (log q4) 527 rfl rfl
     have q22 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 0 (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 4)) 527 rfl rfl
     have q23 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 3 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 527 rfl rfl
     have q24 := RankCircuits.Tropic.Lin.radd _ _ _ _ q21 _ _ q22 _ _ q23 q3
     have q25 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q24) 2
     have q26 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rscale _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 0 _ 527 rfl rfl) _ _
       (@RankCircuits.Tropic.spot_intro _ _ 1 _ 527 rfl rfl) 1 4 (@RankCircuits.Mist.Rule.log_pow _ 4)) 2) _ q25
     have q27 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 4 q5 527 rfl rfl
     have q28 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 5 (log q2) 527 rfl rfl
     have q29 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q4) (log q2)
     have q30 := RankCircuits.Tropic.Lin.radd _ _ _ _ q27 _ _ q28 _ _ q21 q29
     have q31 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q30) 2
     have q32 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q31 _ (@RankCircuits.Tropic.Lin.rzTimes _ q20 _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ (@RankCircuits.Tropic.spot_intro _ q20 6 _ 527 rfl rfl) _ _
       (@RankCircuits.Tropic.spot_intro _ q20 1 _ 527 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q20 7 _ 527 rfl rfl) rfl) 2)
     have q33 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q20 _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ (@RankCircuits.Tropic.spot_intro _ q20 8 _ 527 rfl rfl) _ _
       (@RankCircuits.Tropic.spot_intro _ q20 9 _ 527 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q20 7 _ 527 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _))) 2
     have q34 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 11 (log q8) 527 rfl rfl
     have q35 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 10 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q8) (log q7)) 527 rfl rfl
     have q36 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 9 (log q7) 527 rfl rfl
     have q37 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q8) (log q7)
     have q38 := RankCircuits.Tropic.Lin.radd _ _ _ _ q35 _ _ q36 _ _ q34 q37
     have q39 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q33 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q38 2)
     have q40 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ (@RankCircuits.Tropic.spot_intro _ q20 13 _ 527 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q20 14 _ 527 rfl rfl) _ _
       (@RankCircuits.Tropic.spot_intro _ q20 15 _ 527 rfl rfl) rfl) _ (@RankCircuits.Tropic.Lin.rzNeg _ q20 _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ (@RankCircuits.Tropic.spot_intro _ q20 16 _ 527 rfl rfl) _ _
       (@RankCircuits.Tropic.spot_intro _ q20 17 _ 527 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q20 15 _ 527 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _)))
     have q41 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 1 (log x.M) 527 rfl rfl
     have q42 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 13 (log q9) 527 rfl rfl
     have q43 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q9) (log x.M)
     have q44 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q20 12 _ 527 rfl rfl) _ _ q41 _ _ q42 q43
     have q45 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q44 6) _ q40
     have q46 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q26 _ q32) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q39 _ q45)
     have q47 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 18 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q11)) 527 rfl rfl
     have q48 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 17 (log q11) 527 rfl rfl
     have q49 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q2) (log q11)
     have q50 := RankCircuits.Tropic.Lin.radd _ _ _ _ q47 _ _ q48 _ _ q28 q49
     have q51 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ q42 _ _ q28 _ _ (@RankCircuits.Tropic.spot_intro _ q20 19 _ 527 rfl rfl) rfl) 3
     have q52 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q20 _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ (@RankCircuits.Tropic.spot_intro _ q20 20 _ 527 rfl rfl) _ _
       (@RankCircuits.Tropic.spot_intro _ q20 21 _ 527 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q20 19 _ 527 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _))) 3
     have q53 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 22 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q10) (log q12)) 527 rfl rfl
     have q54 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 21 (log q12) 527 rfl rfl
     have q55 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 14 (log q10) 527 rfl rfl
     have q56 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q10) (log q12)
     have q57 := RankCircuits.Tropic.Lin.radd _ _ _ _ q53 _ _ q54 _ _ q55 q56
     have q58 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q52 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q57 3)
     have q59 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q50 _ q51) _ q58
     have q60 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 23 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q14) (log q10)) 527 rfl rfl
     have q61 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 24 (log q14) 527 rfl rfl
     have q62 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q14) (log q10)
     have q63 := RankCircuits.Tropic.Lin.radd _ _ _ _ q60 _ _ q55 _ _ q61 q62
     have q64 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ (@RankCircuits.Tropic.spot_intro _ q20 25 _ 527 rfl rfl) _ _ q61 _ _ (@RankCircuits.Tropic.spot_intro _ q20 26 _ 527 rfl rfl) rfl) 2
     have q65 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q63 2) _ q64
     have q66 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q20 _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ (@RankCircuits.Tropic.spot_intro _ q20 27 _ 527 rfl rfl) _ _
       (@RankCircuits.Tropic.spot_intro _ q20 28 _ 527 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ q20 26 _ 527 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _))) 2
     have q67 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 29 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q17)) 527 rfl rfl
     have q68 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 28 (log q17) 527 rfl rfl
     have q69 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 6 (log q6) 527 rfl rfl
     have q70 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q6) (log q17)
     have q71 := RankCircuits.Tropic.Lin.radd _ _ _ _ q67 _ _ q68 _ _ q69 q70
     have q72 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 25 (log q16) 527 rfl rfl
     have q73 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q16) (log q9)
     have q74 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ q20 30 _ 527 rfl rfl) _ _ q42 _ _ q72 q73
     have q75 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q71 2) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q74 2)
     have q76 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q65 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q66 _ q75)
     have q77 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q46 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q59 _ q76)
     have q78 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
     have q79 := RankCircuits.Tropic.Lin.ofGood _ _ _ q5 _ _ _ q23 (RankCircuits.Tropic.Step.of_zero _ _ true q78)
     have q80 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 3))) q79 2
     let q86 := Model.rho E.toModel x.w Q
     have q87 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q86 q8
     have q88 := @Iff.mp (q86 ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q86 q8)) q87 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ Q)))
     have q90 := fun (q85 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q8) => RankCircuits.Mist.Rule.bridge_np q86 q8 true q88 q85 (@And.left _ _ (@Model.rho_basic _ _ Q))
     have q91 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q8 q9
     have q92 := @Iff.mp (1 ≤ q9) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q8 q9)) q91 (@And.left _ _ (@Geo.slack_basic E _))
     have q94 := fun (q84 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q9) => RankCircuits.Mist.Rule.bridge_np q8 q9 true q92 q84 (Classical.byContradiction q90)
     have q95 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q9 x.M
     have q96 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q9 x.M)) q95 (@slack E x)
     have q98 := fun (q83 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false x.M) => RankCircuits.Mist.Rule.bridge_np q9 x.M true q96 q83 (Classical.byContradiction q94)
     have q100 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q8 q7
     have q101 := @Iff.mp (1 ≤ q6 * x.M) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q8 q7)) q100 this
     have q103 := fun (q81 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q6) => have q82 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q6 true q81 :);
       have q99 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q7 rfl _ _ q82 (Classical.byContradiction q98) :); have q102 := (RankCircuits.Mist.Rule.bridge_nn q8 q7 true q101 q99 :); (RankCircuits.Tropic.Step.pos_one _ q102 :)
     have q106 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit q13 q18
     have q107 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q18 q13
     have q109 := fun (q105 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q18 q13)) => have q108 := (@Iff.mpr _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true
       (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q18 q13)) q107 q105 :); (Iff.mp q106 hy q108 :)
     have q110 := RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q18) true true
     have q111 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit x.M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32) 31 rfl
     have q115 := fun (q104 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false x.M) => have q112 := (@Iff.mpr (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
       (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false x.M) q111 q104 :); have q113 := (Iff.mpr q110 (RankCircuits.Tropic.Step.of_zero _ _ true q112) :);
       (RankCircuits.Mist.Rule.bridge_pn q18 q13 false q109 (@And.left _ _ (@Model.rho_basic _ _ _)) q113 :)
     have q116 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q6 x.M q7 rfl q103 q115
     have q117 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log x.M)) (log q7)) false
       (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q116)
     have q118 := RankCircuits.Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@RankCircuits.Tropic.spot_intro _ q20 8 _ 527 rfl rfl) q117
     have q119 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 527 8)) q118 2
     have q120 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q80 _ q119
     have q121 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ (RankCircuits.Tropic.Lin.ofZero _ _ true q5 _ q77) _ q120
     have q122 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (log q8) false log_one
     have q123 := RankCircuits.Tropic.Lin.ofGood _ _ _ q5 _ _ _ q34 q122
     have q124 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 527 11)) q123 2
     have q125 := RankCircuits.Tropic.Step.pos_one RankCircuits.Mist.kit
     have q126 := RankCircuits.Mist.Rule.bridge_lr q8 q7 false q101 q125
     have q127 := RankCircuits.Tropic.Lin.ofGood _ _ true q5 true _ _ q35 q126
     have q128 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 10))) q127 2
     have q129 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q124 _ q128
     have q131 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q16 q9
     have q132 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q16 q9)) q131 (@And.right _ _ (@Geo.slack_basic E _))
     have q134 := RankCircuits.Tropic.Op.maxY RankCircuits.Mist.kit q10 q13
     have q135 := RankCircuits.Mist.Rule.bridge_nn q14 q13 false q134 (@And.left _ _ (@Model.rho_basic _ _ _))
     have q137 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q6 q17
     have q138 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 q17)) q137 (@And.left _ _ (@Model.rho_sub_rules _ _ _ _))
     have q142 := fun (q130 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q9) => have q133 := (RankCircuits.Mist.Rule.bridge_nn q16 q9 true q132 q130 :);
       have q136 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q16 q14 q17 rfl true false q133 q135 :); have q139 := (RankCircuits.Mist.Rule.bridge_nn q6 q17 true q138 q136 :);
       have q140 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q6 x.M q7 (@Eq.refl ℝ q7) true false q139 (Classical.byContradiction q98) :); have q141 := (RankCircuits.Mist.Rule.bridge_nn q8 q7 true q101 q140 :);
       (RankCircuits.Tropic.Step.pos_one _ q141 :)
     have q143 := RankCircuits.Mist.Rule.bridge_lr q9 x.M false q96 q142
     have q144 := RankCircuits.Tropic.Lin.ofGood _ _ true q5 true _ _ (@RankCircuits.Tropic.spot_intro _ q20 12 _ 527 rfl rfl) q143
     have q145 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 12))) q144 6
     have q152 := fun (q147 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q16) => have q148 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q16 q14 q17 rfl true false
       (RankCircuits.Tropic.Step.sign_cover _ _ q147) q135 :); have q149 := (RankCircuits.Mist.Rule.bridge_nn q6 q17 true q138 q148 :); have q150 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q6 x.M q7
       (@Eq.refl ℝ q7) true false q149 (Classical.byContradiction q98) :); have q151 := (RankCircuits.Mist.Rule.bridge_nn q8 q7 true q101 q150 :); (RankCircuits.Tropic.Step.pos_one _ q151 :)
     have q154 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 33 q19 527 rfl rfl
     have q155 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ q20 _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ (@RankCircuits.Tropic.spot_intro _ q20 8 _ 527 rfl rfl) _ _ q36 _ _
       (@RankCircuits.Tropic.spot_intro _ q20 7 _ 527 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _))) 31
     have q156 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q155 _ (@RankCircuits.Tropic.Lin.rzTimes _ q20 _ q38 31)
     have q157 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ q20 _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ q69 _ _ q41 _ _ (@RankCircuits.Tropic.spot_intro _ q20 7 _ 527 rfl rfl) rfl) 31) _ q156
     have q158 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 31 (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) 527 rfl rfl
     have q159 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q158 _ _ q41 _ _ (RankCircuits.Mist.Rule.log_pow x.M 32)
     have q160 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 32 (log q18) 527 rfl rfl
     have q161 := RankCircuits.Mist.Rule.log_inv (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)
     have q162 := RankCircuits.Tropic.Lin.radd _ _ _ _ q160 _ _ q158 _ _ q23 q161
     have q163 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 34 (log q13) 527 rfl rfl
     have q164 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q18) (log q13)
     have q165 := RankCircuits.Tropic.Lin.radd _ _ _ _ q154 _ _ q163 _ _ q160 q164
     have q166 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q162) _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q165)
     have q167 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q157 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q159 _ q166)
     have q168 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 35 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log q8)) 527 rfl rfl
     have q169 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q6) (log q8)
     have q170 := RankCircuits.Tropic.Lin.radd _ _ _ _ q168 _ _ q34 _ _ q69 q169
     have q171 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit q20 36 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q14) (log q13)) 527 rfl rfl
     have q172 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q14) (log q13)
     have q173 := RankCircuits.Tropic.Lin.radd _ _ _ _ q171 _ _ q163 _ _ q61 q172
     have q174 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q170 30) _ q173
     have q175 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.radd _ q20 _ _ q72 _ _ q61 _ _ (@RankCircuits.Tropic.spot_intro _ q20 26 _ 527 rfl rfl) rfl) _ (@RankCircuits.Tropic.Lin.rzNeg _ q20 _
       (@RankCircuits.Tropic.Lin.radd _ q20 _ _ (@RankCircuits.Tropic.spot_intro _ q20 27 _ 527 rfl rfl) _ _ q68 _ _ (@RankCircuits.Tropic.spot_intro _ q20 26 _ 527 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _)))
     have q176 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q175 _ (@RankCircuits.Tropic.Lin.rzPlus _ q20 _ q71 _ q74)
     have q177 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q44 _ q174) _ q176
     have q178 := RankCircuits.Tropic.Lin.ofZero _ _ true q19 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q167 _ q177)
     have q179 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q23 (RankCircuits.Tropic.Step.of_zero _ _ true q78)
     have q180 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q178 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 3))) q179
     have q181 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 527 8)) (@RankCircuits.Tropic.Lin.ofGood _ q20 _ q19 _ _ _ (@RankCircuits.Tropic.spot_intro _ q20 8 _ 527 rfl rfl) q117) 31
     have q182 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q34 q122
     have q183 := RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ q35 q126
     have q184 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 10))) q183 31
     have q185 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 527 11)) q182 _ q184
     have q186 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q181 _ q185
     have q187 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q180 _ q186
     have q188 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q6 q8
     have q189 := @Iff.mp (q6 ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 q8)) q188 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ _)))
     have q193 := fun (q190 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) => have q191 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q7 rfl _ _ q190 (Classical.byContradiction q98) :);
       have q192 := (RankCircuits.Mist.Rule.bridge_nn q8 q7 true q101 q191 :); (RankCircuits.Tropic.Step.pos_one _ q192 :)
     have q194 := RankCircuits.Mist.Rule.bridge_lr q6 q8 false q189 q193
     have q195 := RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ q168 q194
     have q196 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 35))) q195 30
     have q201 := RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ (@RankCircuits.Tropic.spot_intro _ q20 12 _ 527 rfl rfl) q143
     have q209 := fun (q203 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q16) => have q204 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q16 true q203 :);
       have q205 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q16 q14 q17 (@Eq.refl ℝ q17) true false q204 q135 :); have q206 := (RankCircuits.Mist.Rule.bridge_nn q6 q17 true q138 q205 :);
       have q207 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q6 x.M q7 (@Eq.refl ℝ q7) true false q206 (Classical.byContradiction q98) :); have q208 := (RankCircuits.Mist.Rule.bridge_nn q8 q7 true q101 q207 :);
       (RankCircuits.Tropic.Step.pos_one _ q208 :)
     have q216 := fun (q210 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q14) => have q211 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q14 true q210 :);
       have q212 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q17 rfl _ _ (Classical.byContradiction q152) q211 :); have q213 := (RankCircuits.Mist.Rule.bridge_nn q6 q17 true q138 q212 :);
       have q214 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q6 x.M q7 (@Eq.refl ℝ q7) true false q213 (Classical.byContradiction q98) :); have q215 := (RankCircuits.Mist.Rule.bridge_nn q8 q7 true q101 q214 :);
       (RankCircuits.Tropic.Step.pos_one _ q215 :)
     have q217 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q16 q14 q17 rfl q209 q216
     have q218 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q16) (log q14)) (log q17)) false
       (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q217)
     have q219 := RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@RankCircuits.Tropic.spot_intro _ q20 27 _ 527 rfl rfl) q218
     have q225 := fun (q220 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q16) => have q221 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q16 q14 q17 (@Eq.refl ℝ q17) true false q220 q135 :);
       have q222 := (RankCircuits.Mist.Rule.bridge_nn q6 q17 true q138 q221 :); have q223 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q6 x.M q7 (@Eq.refl ℝ q7) true false q222 (Classical.byContradiction q98) :);
       have q224 := (RankCircuits.Mist.Rule.bridge_nn q8 q7 true q101 q223 :); (RankCircuits.Tropic.Step.pos_one _ q224 :)
     have q226 := RankCircuits.Mist.Rule.bridge_lr q16 q9 false q132 q225
     have q227 := RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ (@RankCircuits.Tropic.spot_intro _ q20 30 _ 527 rfl rfl) q226
     have q228 := RankCircuits.Mist.Rule.bridge_lr q6 q17 false q138 q193
     have q229 := RankCircuits.Tropic.Lin.ofGood _ _ true q19 true _ _ q67 q228
     have q230 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 29))) q229 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 30))) q227
     have q231 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 527 27)) q219 _ q230
     have q243 := fun (q153 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q14 q10)) => have q197 := (RankCircuits.Tropic.Op.maxComp RankCircuits.Mist.kit q10 q13 q153 :);
       have q198 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q14) (log q13)) true (RankCircuits.Mist.Rule.bridge_eq _ _ q197) :);
       have q199 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q19 _ _ _ q171 q198 :); have q200 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q196 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 36))) q199 :);
       have q202 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 12))) q201 _ q200 :); have q232 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q202 _ q231 :);
       have q233 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q187 _ q232 :); have q240 := (fun (q234 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q13) => have q235 := (RankCircuits.Mist.Rule.bridge_nn q14 q13 true
       (RankCircuits.Tropic.Step.of_zero _ _ true q197) q234 :); have q236 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q16 q14 q17 (@Eq.refl ℝ q17) false true (Classical.byContradiction q152) q235 :);
       have q237 := (RankCircuits.Mist.Rule.bridge_nn q6 q17 true q138 q236 :); have q238 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q6 x.M q7 (@Eq.refl ℝ q7) true false q237 (Classical.byContradiction q98) :);
       have q239 := (RankCircuits.Mist.Rule.bridge_nn q8 q7 true q101 q238 :); (RankCircuits.Tropic.Step.pos_one _ q239 :) :); have q241 := (RankCircuits.Mist.Rule.bridge_s q18 q13 false q109 q240 :);
       (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q20 true q19 true (RankCircuits.Tropic.Pack.spot (Nat.pow 527 33)) q154 (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
          (Nat.pow 527 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 7)))) 31) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 8)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 9))) (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.spot (Nat.pow 527 7))))) 31) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 10)) (RankCircuits.Tropic.Pack.spot
          (Nat.pow 527 9))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 11)))) 31))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
          (Nat.pow 527 31)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 527 1)) 32))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 32)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 31))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 3)))))
          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 33)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 34))) (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.spot (Nat.pow 527 32)))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 12))
          (RankCircuits.Tropic.Pack.spot (Nat.pow 527 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 13)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 35)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 11))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 6)))) 30)
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 36)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 34))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
          (Nat.pow 527 24)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 25)) (RankCircuits.Tropic.Pack.spot
          (Nat.pow 527 24))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 26)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
          (Nat.pow 527 27)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 28))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 26)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 29)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 28))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 6))))
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 30)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
          (Nat.pow 527 25)))))))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 3)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 527 8)) 31)
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 11)) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 10))) 31)))) (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 12))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.spot (Nat.pow 527 35))) 30) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 36))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 27))
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 29))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 30))))))) q233 0
          (@RankCircuits.Tropic.checked _ q20 _ 527 rfl rfl) q241 :)
     have q244 := RankCircuits.Tropic.Step.of_zero _ _ true (Classical.byContradiction q243)
     have q246 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 q11
     have q247 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 q11)) q246 (@And.left _ _ (@Geo.delta_compare E _ _))
     have q250 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q10 q12
     have q251 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q10 q12)) q250 (@And.right _ _ (@Geo.delta_compare E _ _))
     have q258 := fun (q146 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q11) => have q245 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q11 true q146 :);
       have q248 := (RankCircuits.Mist.Rule.bridge_nn q2 q11 true q247 q245 :); have q249 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q9 q2 q12 (@Eq.refl ℝ q12) false true (Classical.byContradiction q94) q248 :);
       have q252 := (RankCircuits.Mist.Rule.bridge_nn q10 q12 true q251 q249 :); have q253 := (RankCircuits.Mist.Rule.bridge_nn q14 q10 true q244 q252 :); have q254 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q16 q14 q17
       (@Eq.refl ℝ q17) false true (Classical.byContradiction q152) q253 :); have q255 := (RankCircuits.Mist.Rule.bridge_nn q6 q17 true q138 q254 :); have q256 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q6 x.M q7
       (@Eq.refl ℝ q7) true false q255 (Classical.byContradiction q98) :); have q257 := (RankCircuits.Mist.Rule.bridge_nn q8 q7 true q101 q256 :); (RankCircuits.Tropic.Step.pos_one _ q257 :)
     have q259 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q9) (log q10)) (log q11)) false
       (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q258)
     have q260 := RankCircuits.Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@RankCircuits.Tropic.spot_intro _ q20 16 _ 527 rfl rfl) q259
     have q261 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q145 (RankCircuits.Tropic.Pack.spot (Nat.pow 527 16)) q260
     have q262 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q129 _ q261
     have q263 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q121 _ q262
     have q272 := fun (q264 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q2) => have q265 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q12 rfl _ _ (Classical.byContradiction q94) q264 :);
       have q266 := (RankCircuits.Mist.Rule.bridge_nn q10 q12 true q251 q265 :); have q267 := (RankCircuits.Mist.Rule.bridge_nn q14 q10 true q244 q266 :); have q268 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q16 q14 q17
       (@Eq.refl ℝ q17) false true (Classical.byContradiction q152) q267 :); have q269 := (RankCircuits.Mist.Rule.bridge_nn q6 q17 true q138 q268 :); have q270 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q6 x.M q7
       (@Eq.refl ℝ q7) true false q269 (Classical.byContradiction q98) :); have q271 := (RankCircuits.Mist.Rule.bridge_nn q8 q7 true q101 q270 :); (RankCircuits.Tropic.Step.pos_one _ q271 :)
     have q273 := RankCircuits.Mist.Rule.bridge_lr q2 q11 false q247 q272
     have q274 := RankCircuits.Tropic.Lin.ofGood _ _ true q5 true _ _ q47 q273
     have q282 := fun (q275 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q9) => have q276 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q9 true q275 :);
       have q277 := (RankCircuits.Mist.Rule.bridge_nn q16 q9 true q132 q276 :); have q278 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q16 q14 q17 rfl true false q277 q135 :);
       have q279 := (RankCircuits.Mist.Rule.bridge_nn q6 q17 true q138 q278 :); have q280 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q6 x.M q7 (@Eq.refl ℝ q7) true false q279 (Classical.byContradiction q98) :);
       have q281 := (RankCircuits.Mist.Rule.bridge_nn q8 q7 true q101 q280 :); (RankCircuits.Tropic.Step.pos_one _ q281 :)
     have q292 := fun (q283 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q2) => have q284 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q2 true q283 :);
       have q285 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q12 rfl _ _ (Classical.byContradiction q94) q284 :); have q286 := (RankCircuits.Mist.Rule.bridge_nn q10 q12 true q251 q285 :);
       have q287 := (RankCircuits.Mist.Rule.bridge_nn q14 q10 true q244 q286 :); have q288 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q16 q14 q17 (@Eq.refl ℝ q17) false true (Classical.byContradiction q152) q287 :);
       have q289 := (RankCircuits.Mist.Rule.bridge_nn q6 q17 true q138 q288 :); have q290 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q6 x.M q7 (@Eq.refl ℝ q7) true false q289 (Classical.byContradiction q98) :);
       have q291 := (RankCircuits.Mist.Rule.bridge_nn q8 q7 true q101 q290 :); (RankCircuits.Tropic.Step.pos_one _ q291 :)
     have q293 := RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q9 q2 q12 rfl q282 q292
     have q294 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q9) (log q2)) (log q12)) false
       (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q293)
     have q295 := RankCircuits.Tropic.Lin.ofGood _ _ _ q5 _ _ _ (@RankCircuits.Tropic.spot_intro _ q20 20 _ 527 rfl rfl) q294
     have q296 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 527 20)) q295 3
     have q303 := fun (q297 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q10) => have q298 := (RankCircuits.Mist.Rule.bridge_nn q14 q10 true q244 q297 :);
       have q299 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q16 q14 q17 (@Eq.refl ℝ q17) false true (Classical.byContradiction q152) q298 :); have q300 := (RankCircuits.Mist.Rule.bridge_nn q6 q17 true q138 q299 :);
       have q301 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q6 x.M q7 (@Eq.refl ℝ q7) true false q300 (Classical.byContradiction q98) :); have q302 := (RankCircuits.Mist.Rule.bridge_nn q8 q7 true q101 q301 :);
       (RankCircuits.Tropic.Step.pos_one _ q302 :)
     have q304 := RankCircuits.Mist.Rule.bridge_lr q10 q12 false q251 q303
     have q305 := RankCircuits.Tropic.Lin.ofGood _ _ true q5 true _ _ q53 q304
     have q306 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 22))) q305 3
     have q307 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q296 _ q306
     have q308 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 18))) q274 _ q307
     have q309 := RankCircuits.Mist.Rule.bridge_eq _ _ (Classical.byContradiction q243)
     have q310 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q14) (log q10)) true q309
     have q311 := RankCircuits.Tropic.Lin.ofGood _ _ _ q5 _ _ _ q60 q310
     have q312 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 23))) q311 2
     have q313 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 527 27)) (@RankCircuits.Tropic.Lin.ofGood _ q20 _ q5 _ _ _ (@RankCircuits.Tropic.spot_intro _ q20 27 _ 527 rfl rfl) q218) 2
     have q314 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q312 _ q313
     have q315 := RankCircuits.Tropic.Lin.ofGood _ _ true q5 true _ _ q67 q228
     have q316 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 29))) q315 2
     have q317 := RankCircuits.Tropic.Lin.ofGood _ _ true q5 true _ _ (@RankCircuits.Tropic.spot_intro _ q20 30 _ 527 rfl rfl) q226
     have q318 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 30))) q317 2
     have q319 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q316 _ q318
     have q320 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q314 _ q319
     have q321 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q308 _ q320
     have q322 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q263 _ q321
     have q324 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q4 q2
     have q329 := fun (q1 : (¬(x.M ^ 4)⁻¹ ≤ q2 :)) => have q326 := (fun (q323 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q4 q2)) => have q325 := (@Iff.mpr _
       (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q4 q2)) q324 q323 :); (q1 q325 :) :); have q327 := (RankCircuits.Mist.Rule.bridge_s q4 q2 false q326 q272 :);
       (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit q20 true q5 true (RankCircuits.Tropic.Pack.spot (Nat.pow 527 4)) (@RankCircuits.Tropic.spot_intro _ _ 4 _ 527 rfl rfl) (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 527 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
          (Nat.pow 527 1)) 4))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 2)) (RankCircuits.Tropic.Pack.spot
          (Nat.pow 527 0))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 3))))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 4)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 5))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 2))))) 2)
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 1))) (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.spot (Nat.pow 527 7)))) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 8)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 9))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 7))))) 2)
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 10)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 9))) (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.spot (Nat.pow 527 11)))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 12))
          (RankCircuits.Tropic.Pack.spot (Nat.pow 527 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 13)))) 6) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.spot (Nat.pow 527 13)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 14))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 15)))) (RankCircuits.Tropic.Pack.swap
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 16)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 17))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
          (Nat.pow 527 15))))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 18))
          (RankCircuits.Tropic.Pack.spot (Nat.pow 527 17))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 5)))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.spot (Nat.pow 527 13)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 5))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 19)))) 3)) (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 20)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 21)))
          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 19))))) 3) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 22))
          (RankCircuits.Tropic.Pack.spot (Nat.pow 527 21))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 14)))) 3))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 23)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 14))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
          (Nat.pow 527 24)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 25)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 24)))
          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 26)))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 27)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 28))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 26))))) 2)
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 29)) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 28)))
          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 6)))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 527 30))
          (RankCircuits.Tropic.Pack.spot (Nat.pow 527 13))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 25)))) 2)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 3))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 527 8)) 2))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 527 11)) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 10))) 2))
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 12))) 6) (RankCircuits.Tropic.Pack.spot (Nat.pow 527 16))))) (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 18))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 527 20)) 3)
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 22))) 3))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 23))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 527 27)) 2)) (RankCircuits.Tropic.Pack.plus
          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 527 29))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
          (Nat.pow 527 30))) 2))))) q322 1 (@RankCircuits.Tropic.checked _ q20 _ 527 rfl rfl) q327 :)
     exact Classical.byContradiction q329)
  constructor
  · by_contra ne
    have := hl Y (Finsupp.mem_support_iff.mpr ne)
    rw [sub_self,E.delta_zero] at this
    (set_option backward.isDefEq.respectTransparency false in
     have q2 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit x.M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 4) 3 rfl
     have q3 := @Eq.refl ℝ (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 4))
     have q4 := RankCircuits.Tropic.Step.inv_good _ _ _ q3 false false
     have q5 := RankCircuits.Tropic.Step.inv_good _ _ _ q3 true false
     have q6 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit x.M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 4) 2 rfl
     have q7 := RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q5 q6) this
     have q8 := @Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 4)) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false x.M) q2 (Iff.mp q4 q7)
     have q9 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit x.M true q8
     have q10 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (Geo.slack E x.w) x.M
     have q11 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Geo.slack E x.w) x.M)) q10 (@slack E x)
     have q12 := RankCircuits.Mist.Rule.bridge_nn (Geo.slack E x.w) x.M true q11 q9
     have q13 := RankCircuits.Mist.Rule.bridge_nn (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) (Geo.slack E x.w) true (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ _ _) (@And.left _ _ (@Geo.slack_basic E _))) q12
     have q14 := fun (q1 : ¬False) => RankCircuits.Tropic.Step.pos_one _ q13
     exact Classical.byContradiction q14)
  rw [Divisor.green,log_exp,Divisor.extend_apply,Nat.cast_sum,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun Q hq => ?_)
  beta_reduce
  rw [zsmul_eq_mul, abs_mul, show ((D Q).natAbs:ℝ) = |((D Q):ℝ)| by norm_cast; simp]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_,?_⟩) (abs_nonneg _)
  · rw [← log_inv]
    exact log_le_log (by (set_option backward.isDefEq.respectTransparency false in
                          have q2 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit x.M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 4) 3 rfl
                          have q3 := @Eq.refl ℝ (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 4))
                          have q4 := RankCircuits.Tropic.Step.inv_good _ _ _ q3 false false
                          have q6 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                            (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 4))
                          have q9 := RankCircuits.Tropic.Step.inv_good _ _ _ q3 true false
                          have q10 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit x.M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 4) 2 rfl
                          have q14 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (Geo.slack E x.w) x.M
                          have q15 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Geo.slack E x.w) x.M)) q14 (@slack E x)
                          have q18 := fun (q1 : (¬0 < (x.M ^ 4)⁻¹ :)) => have q8 := (fun (q5 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                            (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 4))) => have q7 := (@Iff.mpr (0 < (x.M ^ 4)⁻¹ :) (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                            (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 4))) q6 q5 :); (q1 q7 :) :); have q11 := (RankCircuits.Tropic.Step.sign_zero _ _ (Iff.mpr q9 q10) (Classical.byContradiction q8) :); have q12 := (@Iff.mp
                            (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 4)) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false x.M) q2 (Iff.mp q4 q11) :);
                            have q13 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit x.M true q12 :); have q16 := (RankCircuits.Mist.Rule.bridge_nn (Geo.slack E x.w) x.M true q15 q13 :);
                            have q17 := (RankCircuits.Mist.Rule.bridge_nn (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) (Geo.slack E x.w) true (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ _ _) (@And.left _ _
                            (@Geo.slack_basic E _))) q16 :); (RankCircuits.Tropic.Step.pos_one _ q17 :)
                          exact Classical.byContradiction q18)) (hl Q hq)
  · exact log_le_log (by (set_option backward.isDefEq.respectTransparency false in
                          let q2 := E.delta x.w (Y - Q)
                          let q3 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 4
                          have q4 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit x.M q3 3 rfl
                          have q5 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit x.M q3 2 rfl
                          let q6 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q3
                          have q7 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q3 q6 (@Eq.refl ℝ q6) true true
                          have q8 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q6 q2
                          have q9 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 q2)) q8 (hl _ hq)
                          have q11 := RankCircuits.Tropic.Op.ltNot RankCircuits.Mist.kit (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) q2
                          have q18 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (Geo.slack E x.w) x.M
                          have q19 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Geo.slack E x.w) x.M)) q18 (@slack E x)
                          have q22 := fun (q1 : ¬0 < q2) => have q13 := (fun (q10 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q2) => have q12 := (@Iff.mpr (0 < q2)
                            (¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q2) q11 q10 :); (q1 q12 :) :); have q14 := (RankCircuits.Mist.Rule.bridge_nn q6 q2 true q9 (Classical.byContradiction q13) :);
                            have q15 := (RankCircuits.Tropic.Step.sign_zero _ _ q5 (Iff.mp q7 q14) :); have q16 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3)
                            (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false x.M) q4 q15 :); have q17 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit x.M true q16 :); have q20 := (RankCircuits.Mist.Rule.bridge_nn
                            (Geo.slack E x.w) x.M true q19 q17 :); have q21 := (RankCircuits.Mist.Rule.bridge_nn (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) (Geo.slack E x.w) true (@Iff.mp _ _ (@RankCircuits.Tropic.Op.leSub _ _ _)
                            (@And.left _ _ (@Geo.slack_basic E _))) q20 :); (RankCircuits.Tropic.Step.pos_one _ q21 :)
                          exact Classical.byContradiction q22)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := E.delta x.w (Y - Q)
                                                                     let q3 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 4
                                                                     have q4 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q2) (log q3)
                                                                     let q5 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q3)
                                                                     let q6 := Geo.slack E x.w
                                                                     let q7 := Model.rho E.toModel x.w (Y - Q)
                                                                     let q8 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q6 q7
                                                                     let q9 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q6 q2
                                                                     let q10 : ℝ := RankCircuits.Tropic.Step.one RankCircuits.Mist.kit
                                                                     have q11 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                       ({ base := 149, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q3) fun h => log x.M)
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5) fun h => log q2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q6) fun h => log q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                            RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q8) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => log q9) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log x.M))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q10)) fun h =>
                                                                       log q10)))) }) 2 q5 149 rfl rfl
                                                                     have q12 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                       ({ base := 149, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q3) fun h => log x.M)
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5) fun h => log q2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q6) fun h => log q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                            RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q8) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => log q9) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log x.M))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q10)) fun h => log q10)))) }) 0
                                                                       (log q3) 149 rfl rfl
                                                                     have q13 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                       ({ base := 149, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q3) fun h => log x.M)
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5) fun h => log q2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q6) fun h => log q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                            RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q8) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => log q9) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log x.M))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q10)) fun h => log q10)))) }) 3
                                                                       (log q2) 149 rfl rfl
                                                                     have q14 := RankCircuits.Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q4
                                                                     have q15 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q14) 2
                                                                     have q16 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.rscale _ _ _ _
                                                                       (@RankCircuits.Tropic.spot_intro _ _ 0 _ 149 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 1 _ 149 rfl rfl) 1 4 (@RankCircuits.Mist.Rule.log_pow _ 4)) 2) _ q15
                                                                     have q17 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                       ({ base := 149, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q3) fun h => log x.M)
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5) fun h => log q2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q6) fun h => log q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                            RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q8) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => log q9) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log x.M))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q10)) fun h => log q10)))) }) 7
                                                                       (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)) 149 rfl rfl
                                                                     have q18 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                       ({ base := 149, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q3) fun h => log x.M)
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5) fun h => log q2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q6) fun h => log q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                            RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q8) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => log q9) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log x.M))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q10)) fun h => log q10)))) }) 8
                                                                       (log q8) 149 rfl rfl
                                                                     have q19 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                       ({ base := 149, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q3) fun h => log x.M)
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5) fun h => log q2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q6) fun h => log q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                            RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q8) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => log q9) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log x.M))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q10)) fun h => log q10)))) }) 6
                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) 149 rfl rfl
                                                                     have q20 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)
                                                                     have q21 := RankCircuits.Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 q20
                                                                     have q22 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q21) 5
                                                                     have q23 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                       ({ base := 149, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q3) fun h => log x.M)
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5) fun h => log q2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q6) fun h => log q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                            RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q8) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => log q9) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log x.M))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q10)) fun h => log q10)))) }) 9
                                                                       (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q8)) 149 rfl rfl
                                                                     have q24 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q2) (log q8)
                                                                     have q25 := RankCircuits.Tropic.Lin.radd _ _ _ _ q23 _ _ q18 _ _ q13 q24
                                                                     have q26 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q22 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q25 5)
                                                                     have q27 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _
                                                                       (@RankCircuits.Tropic.spot_intro _ _ 4 _ 149 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 5 _ 149 rfl rfl) _ _
                                                                       (@RankCircuits.Tropic.spot_intro _ _ 6 _ 149 rfl rfl) rfl) 5) _ q26
                                                                     have q28 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                       ({ base := 149, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q3) fun h => log x.M)
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5) fun h => log q2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q6) fun h => log q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                            RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q8) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => log q9) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log x.M))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q10)) fun h => log q10)))) }) 11
                                                                       (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9)) 149 rfl rfl
                                                                     have q29 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                       ({ base := 149, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q3) fun h => log x.M)
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5) fun h => log q2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q6) fun h => log q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                            RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q8) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => log q9) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log x.M))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q10)) fun h => log q10)))) }) 12
                                                                       (log q9) 149 rfl rfl
                                                                     have q30 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                       ({ base := 149, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q3) fun h => log x.M)
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5) fun h => log q2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q6) fun h => log q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                            RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q8) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => log q9) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log x.M))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q10)) fun h => log q10)))) }) 10
                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) 149 rfl rfl
                                                                     have q31 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9)
                                                                     have q32 := RankCircuits.Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q30 q31
                                                                     have q33 := RankCircuits.Tropic.Lin.rzTimes _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q32) 3
                                                                     have q34 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzTimes _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _
                                                                       (@RankCircuits.Tropic.spot_intro _ _ 4 _ 149 rfl rfl) _ _ q13 _ _ (@RankCircuits.Tropic.spot_intro _ _ 10 _ 149 rfl rfl) rfl) 3) _ q33
                                                                     have q35 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q6) (log x.M)
                                                                     have q36 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                       ({ base := 149, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q3) fun h => log x.M)
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5) fun h => log q2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q6) fun h => log q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                            RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q8) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => log q9) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log x.M))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q10)) fun h => log q10)))) }) 14
                                                                       (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log x.M)) 149 rfl rfl
                                                                     have q37 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                       ({ base := 149, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q3) fun h => log x.M)
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5) fun h => log q2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q6) fun h => log q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                            RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q8) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => log q9) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log x.M))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q10)) fun h => log q10)))) }) 1
                                                                       (log x.M) 149 rfl rfl
                                                                     have q38 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                       ({ base := 149, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q3) fun h => log x.M)
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5) fun h => log q2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q6) fun h => log q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                            RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q8) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => log q9) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log x.M))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q10)) fun h => log q10)))) }) 4
                                                                       (log q6) 149 rfl rfl
                                                                     have q39 := RankCircuits.Tropic.Lin.radd _ _ _ _ q36 _ _ q37 _ _ q38 q35
                                                                     have q40 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                       ({ base := 149, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q3) fun h => log x.M)
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5) fun h => log q2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q6) fun h => log q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                            RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q8) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => log q9) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log x.M))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q10)) fun h => log q10)))) }) 15
                                                                       (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q10)) 149 rfl rfl
                                                                     have q41 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                       ({ base := 149, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q3) fun h => log x.M)
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5) fun h => log q2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q6) fun h => log q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                            RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q8) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => log q9) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log x.M))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q10)) fun h => log q10)))) }) 16
                                                                       (log q10) 149 rfl rfl
                                                                     have q42 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                       ({ base := 149, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q3) fun h => log x.M)
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5) fun h => log q2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q6) fun h => log q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                            RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q8) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => log q9) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log x.M))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q10)) fun h => log q10)))) }) 5
                                                                       (log q7) 149 rfl rfl
                                                                     have q43 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q7) (log q10)
                                                                     have q44 := RankCircuits.Tropic.Lin.radd _ _ _ _ q40 _ _ q41 _ _ q42 q43
                                                                     have q45 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q39 8) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q44 2)
                                                                     have q46 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                       ({ base := 149, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q3) fun h => log x.M)
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5) fun h => log q2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q6) fun h => log q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                            RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q8) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                       RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => log q9) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log x.M))
                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q10)) fun h => log q10)))) }) 13
                                                                       (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9)) 149 rfl rfl
                                                                     have q47 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q7) (log q9)
                                                                     have q48 := RankCircuits.Tropic.Lin.radd _ _ _ _ q46 _ _ q29 _ _ q42 q47
                                                                     have q49 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q48 3) _ q45
                                                                     have q50 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q16 _ q27) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q34 _ q49)
                                                                     let q53 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 q3
                                                                     have q54 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 q3
                                                                     have q57 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit x.M q3 2 rfl
                                                                     let q60 := Model.rho E.toModel x.w Q
                                                                     have q61 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q60 q10
                                                                     have q62 := @Iff.mp (q60 ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q60 q10)) q61 (@And.left _ _
                                                                       (@And.right _ _ (@Model.rho_basic _ _ Q)))
                                                                     have q64 := fun (q59 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q10) => RankCircuits.Mist.Rule.bridge_np q60 q10 true q62 q59 (@And.left _ _
                                                                       (@Model.rho_basic _ _ Q))
                                                                     have q65 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q10 q6
                                                                     have q66 := @Iff.mp (1 ≤ q6) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q10 q6)) q65 (@And.left _ _
                                                                       (@Geo.slack_basic E _))
                                                                     have q68 := fun (q58 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q6) => RankCircuits.Mist.Rule.bridge_np q10 q6 true q66 q58
                                                                       (Classical.byContradiction q64)
                                                                     have q75 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q7 q9
                                                                     have q76 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q7 q9)) q75 (@And.right _ _
                                                                       (@Geo.delta_compare E _ _))
                                                                     have q79 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 q8
                                                                     have q80 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 q8)) q79 (@And.left _ _
                                                                       (@Geo.delta_compare E _ _))
                                                                     have q126 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q6 x.M
                                                                     have q127 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 x.M)) q126 (@slack E x)
                                                                     have q132 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q7 q10
                                                                     have q133 := @Iff.mp (q7 ≤ 1) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q7 q10)) q132 (@And.left _ _
                                                                       (@And.right _ _ (@Model.rho_basic _ _ _)))
                                                                     have q137 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (log q10) true log_one
                                                                     have q138 := RankCircuits.Tropic.Lin.ofGood _ _ _ q5 _ _ _ q41 q137
                                                                     have q139 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 149 16))) q138 2
                                                                     have q144 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit x.M q3 3 rfl
                                                                     have q156 := fun (q1 : (¬q2 ≤ x.M ^ 4 :)) => have q56 := (fun (q52 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q53) => have q55 := (@Iff.mpr _
                                                                       (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q53) q54 q52 :); (q1 q55 :) :); have q72 := (fun
                                                                       (q70 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q53) => have q71 := (@Iff.mpr _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q53) q54
                                                                       (RankCircuits.Tropic.Step.sign_cover _ _ q70) :); (q1 q71 :) :); have q73 := (RankCircuits.Mist.Rule.bridge_nn q2 q3 false (Classical.byContradiction q72) q57 :);
                                                                       have q83 := (fun (q51 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q6) =>
                                                                       have q69 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q6 true q51 :); have q74 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q6 q2 q9
                                                                       (@Eq.refl ℝ q9) true false q69 q73 :); have q77 := (RankCircuits.Mist.Rule.bridge_nn q7 q9 true q76 q74 :);
                                                                       have q78 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q6 q7 q8 (@Eq.refl ℝ q8) false true (Classical.byContradiction q68) q77 :);
                                                                       have q81 := (RankCircuits.Mist.Rule.bridge_nn q2 q8 true q80 q78 :); (RankCircuits.Mist.Rule.bridge_pn q2 q3 false q56 q57 q81 :) :); have q89 := (fun
                                                                       (q84 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q7) => have q85 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q7 true q84 :);
                                                                       have q86 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q8 rfl _ _ (Classical.byContradiction q68) q85 :);
                                                                       have q87 := (RankCircuits.Mist.Rule.bridge_nn q2 q8 true q80 q86 :); (RankCircuits.Mist.Rule.bridge_pn q2 q3 false q56 q57 q87 :) :);
                                                                       have q90 := (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q6 q7 q8 rfl q83 q89 :); have q91 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)) false
                                                                       (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q90) :); have q92 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q5 _ _ _ q17 q91 :);
                                                                       have q93 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 149 7)) q92 5 :); have q94 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _
                                                                       (RankCircuits.Tropic.Lin.ofZero _ _ true q5 _ q50) _ q93 :); have q95 := (RankCircuits.Mist.Rule.bridge_pn q2 q3 false q56 q57 :);
                                                                       have q96 := (RankCircuits.Mist.Rule.bridge_lr q2 q8 false q80 q95 :); have q97 := (RankCircuits.Tropic.Lin.ofGood _ _ true q5 true _ _ q23 q96 :);
                                                                       have q98 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 149 9))) q97 5 :); have q105 := (fun
                                                                       (q99 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q9) => have q100 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q9 true q99 :);
                                                                       have q101 := (RankCircuits.Mist.Rule.bridge_nn q7 q9 true q76 q100 :); have q102 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q6 q7 q8
                                                                       (@Eq.refl ℝ q8) false true (Classical.byContradiction q68) q101 :); have q103 := (RankCircuits.Mist.Rule.bridge_nn q2 q8 true q80 q102 :);
                                                                       (RankCircuits.Mist.Rule.bridge_pn q2 q3 false q56 q57 q103 :) :); have q106 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit
                                                                       (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9)) false
                                                                       (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q105) :); have q107 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q5 _ _ _ q28 q106 :);
                                                                       have q108 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 149 11)) q107 3 :);
                                                                       have q109 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q98 _ q108 :); have q110 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q94 _ q109 :); have q115 := (fun
                                                                       (q111 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q7) => have q112 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q8 rfl _ _
                                                                       (Classical.byContradiction q68) q111 :); have q113 := (RankCircuits.Mist.Rule.bridge_nn q2 q8 true q80 q112 :);
                                                                       (RankCircuits.Mist.Rule.bridge_pn q2 q3 false q56 q57 q113 :) :); have q116 := (RankCircuits.Mist.Rule.bridge_lr q7 q9 false q76 q115 :);
                                                                       have q117 := (RankCircuits.Tropic.Lin.ofGood _ _ true q5 true _ _ q46 q116 :); have q118 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap
                                                                       (RankCircuits.Tropic.Pack.spot (Nat.pow 149 13))) q117 3 :); have q125 := (fun (q119 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q6) =>
                                                                       have q120 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q6 q2 q9 (@Eq.refl ℝ q9) true false q119 q73 :);
                                                                       have q121 := (RankCircuits.Mist.Rule.bridge_nn q7 q9 true q76 q120 :); have q122 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q6 q7 q8
                                                                       (@Eq.refl ℝ q8) false true (Classical.byContradiction q68) q121 :); have q123 := (RankCircuits.Mist.Rule.bridge_nn q2 q8 true q80 q122 :);
                                                                       (RankCircuits.Mist.Rule.bridge_pn q2 q3 false q56 q57 q123 :) :); have q128 := (RankCircuits.Mist.Rule.bridge_lr q6 x.M false q127 q125 :);
                                                                       have q129 := (RankCircuits.Tropic.Lin.ofGood _ _ true q5 true _ _ q36 q128 :); have q130 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap
                                                                       (RankCircuits.Tropic.Pack.spot (Nat.pow 149 14))) q129 8 :); have q131 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q118 _ q130 :);
                                                                       have q134 := (RankCircuits.Mist.Rule.bridge_lr q7 q10 false q133 q115 :); have q135 := (RankCircuits.Tropic.Lin.ofGood _ _ true q5 true _ _ q40 q134 :);
                                                                       have q136 := (RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 149 15))) q135 2 :);
                                                                       have q140 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q139 _ q136 :); have q141 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q131 _ q140 :);
                                                                       have q142 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q110 _ q141 :); have q153 := (fun (q143 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q3) =>
                                                                       have q145 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q3) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false x.M) q144
                                                                       (RankCircuits.Tropic.Step.sign_zero _ _ q57 q143) :); have q146 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit x.M true q145 :);
                                                                       have q147 := (RankCircuits.Mist.Rule.bridge_nn q6 x.M true q127 q146 :);
                                                                       have q148 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q6 q2 q9 rfl true false q147 q73 :);
                                                                       have q149 := (RankCircuits.Mist.Rule.bridge_nn q7 q9 true q76 q148 :); have q150 := (RankCircuits.Tropic.Step.prod_sign RankCircuits.Mist.kit q6 q7 q8
                                                                       (@Eq.refl ℝ q8) false true (Classical.byContradiction q68) q149 :); have q151 := (RankCircuits.Mist.Rule.bridge_nn q2 q8 true q80 q150 :);
                                                                       (RankCircuits.Mist.Rule.bridge_pn q2 q3 false q56 q57 q151 :) :); have q154 := (RankCircuits.Mist.Rule.bridge_s q2 q3 false q56 q153 :);
                                                                       (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit
                                                                          ({ base := 149, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q3) fun h => log x.M)
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => q5) fun h => log q2)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => log q6) fun h => log q7) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                               RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => log q8) fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log q8)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                          RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                          (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q2)) (log q9))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => log q9) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q9))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q6) (log x.M))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q7) (log q10)) fun h => log q10)))) }) true q5 true
                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 149 2)) (@RankCircuits.Tropic.spot_intro _ _ 2 _ 149 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 149 0)) 1) (RankCircuits.Tropic.Pack.swap
                                                                          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 149 1)) 4))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 149 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 149 0)))
                                                                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 149 3))))) 2)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 149 4)) (RankCircuits.Tropic.Pack.spot (Nat.pow 149 5)))
                                                                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 149 6)))) 5) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 149 7))
                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 149 8))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 149 6))))) 5) (RankCircuits.Tropic.Pack.times
                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 149 9)) (RankCircuits.Tropic.Pack.spot (Nat.pow 149 8)))
                                                                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 149 3)))) 5)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 149 4))
                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 149 3))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 149 10)))) 3) (RankCircuits.Tropic.Pack.times
                                                                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 149 11))
                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 149 12))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 149 10))))) 3))
                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                          (Nat.pow 149 13)) (RankCircuits.Tropic.Pack.spot (Nat.pow 149 12))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 149 5)))) 3)
                                                                          (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                          (Nat.pow 149 14)) (RankCircuits.Tropic.Pack.spot (Nat.pow 149 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 149 4)))) 8)
                                                                          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 149 15))
                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 149 16))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 149 5)))) 2)))))
                                                                          (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 149 7)) 5)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                          (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 149 9))) 5) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                                          (Nat.pow 149 11)) 3))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap
                                                                          (RankCircuits.Tropic.Pack.spot (Nat.pow 149 13))) 3) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                          (Nat.pow 149 14))) 8)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                          (Nat.pow 149 16))) 2) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 149 15))) 2)))) q142 1
                                                                          (@RankCircuits.Tropic.checked _ _ _ 149 rfl rfl) q154 :)
                                                                     exact Classical.byContradiction q156))

end Stamp

namespace Postage

lemma unit {f : FF E} (hf : f.Based K) (hp : P ∈ Defined E K) (h : f.Jump P 0) :
    ∀ᶠ x in postage E, (x.disk P).Holds f x.M := by
  obtain ⟨D,hd⟩ := exists_div h.ne
  have hp0 := (hd P).unique h
  have alg' Q (hq : Q ∈ D.support) : Q ∈ Algebraic E := by
    apply algebraic_of_finite_orbit D.support.finite_toSet
    intro s hs
    have he : D (E.auto s Q) = D Q := by
      apply (hd _).unique
      rw [← hf s (fun _ hz => hs _ (le_alg K hz)), jump_galois]
      exact hd _
    exact Finsupp.mem_support_iff.mpr (by rw [he]; exact Finsupp.mem_support_iff.mp hq)
  have hr : ∀ᶠ x in postage E, ∀ Q ∈ D.support, 1 ≤ E.rho x.w (P-Q) * x.M := by
    rw [eventually_all_finset]; exact fun Q hq => rho
      (sub_mem (Defined.algebraic K hp) (alg' Q hq))
      (sub_ne_zero.mpr (by rintro rfl; exact Finsupp.mem_support_iff.mp hq hp0))
  apply boost (8*(∑ Q ∈ D.support, (D Q).natAbs)+1)
  filter_upwards [hr, scalar E (le_alg K (hf.eval hp))] with x hx heval
  refine ⟨fun hy => ?_, ?_⟩
  · exact ((hd _).congr (x.kernel D hx _ (x.smaller _ _ hy)).1).reg
  intro Y hy
  rw [Stamp.boost_w, Stamp.boost_M]
  obtain ⟨hy0,hY⟩ := x.kernel D hx Y (x.smaller _ _ hy)
  obtain ⟨c,hc,k⟩ := hd.green_eq x.w
  have hP := (x.kernel D hx P (x.disk P).mem).2
  rw [k P hp0] at heval
  rw [k Y hy0, ← log_le_log_iff (mul_pos hc (Divisor.green_pos ..)) (pow_pos x.pos _),
    log_mul hc.ne' (Divisor.green_pos ..).ne', log_pow]
  have hv := log_le_log (mul_pos hc (Divisor.green_pos ..)) heval
  rw [log_mul hc.ne' (Divisor.green_pos ..).ne'] at hv
  rw [abs_le, log_pow] at hP hY
  push_cast at hP hY ⊢
  linarith only [hv,hP.1,hY.2]

lemma chart {L : Chart E P} (h : L.Based K) :
    ∀ᶠ x in postage E, (x.disk P).half.Holds L.t x.M ∧
      (x.disk P).half.Price L (x.M^47) := by
  have b := Chart.based_std h.point
  have j := jump_param E P
  filter_upwards [unit (h.t.div b.t) h.point ((L.jump.div j).congr (sub_self _)),
    unit (b.t.div h.t) h.point ((j.div L.jump).congr (sub_self _))] with x hx hx'
  constructor
  · have q := hx.mul x.tiny.param
    rw [Chart.std_t, Stamp.center, div_mul_cancel₀ _ j.ne] at q
    exact (q.restrict (x.disk P).half_sub).mono (by rw [Stamp.radius]; (set_option backward.isDefEq.respectTransparency false in
                                                                        let qq2 := Geo.slack E x.w
                                                                        let qq3 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                          (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12)
                                                                        let qq4 := log qq3
                                                                        let qq5 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit x.M qq3
                                                                        let qq6 := log qq5
                                                                        let qq7 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit qq6 (log x.M)
                                                                        have qq8 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                          ({ base := 297, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                               (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12)) fun h => log qq2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                               RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) fun h =>
                                                                               RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) qq4)))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h =>
                                                                          qq4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) qq6) fun h => qq6))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => qq7) fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log qq2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log qq2)) fun h => log
                                                                          (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 0 (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) 297 rfl rfl
                                                                        have qq9 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                          ({ base := 297, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                               (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12)) fun h => log qq2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                               RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) fun h =>
                                                                               RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) qq4)))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h =>
                                                                          qq4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) qq6) fun h => qq6))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => qq7) fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log qq2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log qq2)) fun h => log
                                                                          (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 1 (log x.M) 297 rfl rfl
                                                                        have qq10 := RankCircuits.Tropic.Lin.rscale _ _ _ _ qq8 _ _ qq9 _ _ (RankCircuits.Mist.Rule.log_pow x.M 32)
                                                                        have qq11 := RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 2 _ 297 rfl rfl) _ _ qq8 _ _
                                                                          (@RankCircuits.Tropic.spot_intro _ _ 3 _ 297 rfl rfl) (@RankCircuits.Mist.Rule.log_inv _))
                                                                        have qq12 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                          ({ base := 297, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                               (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12)) fun h => log qq2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                               RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) fun h =>
                                                                               RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) qq4)))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h =>
                                                                          qq4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) qq6) fun h => qq6))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => qq7) fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log qq2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log qq2)) fun h => log
                                                                          (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 2 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                          (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) 297 rfl rfl
                                                                        have qq13 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                          ({ base := 297, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                               (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12)) fun h => log qq2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                               RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) fun h =>
                                                                               RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) qq4)))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h =>
                                                                          qq4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) qq6) fun h => qq6))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => qq7) fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log qq2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log qq2)) fun h => log
                                                                          (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 4 (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12)) 297 rfl rfl
                                                                        have qq14 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                          ({ base := 297, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                               (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12)) fun h => log qq2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                               RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) fun h =>
                                                                               RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) qq4)))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h =>
                                                                          qq4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) qq6) fun h => qq6))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => qq7) fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log qq2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log qq2)) fun h => log
                                                                          (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 6 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                          (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) 297 rfl rfl
                                                                        have qq15 := @Eq.refl ℝ (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                          (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12)))
                                                                        have qq16 := RankCircuits.Tropic.Lin.radd _ _ _ _ qq12 _ _ qq13 _ _ qq14 qq15
                                                                        have qq17 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                          ({ base := 297, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                               (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12)) fun h => log qq2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                               RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) fun h =>
                                                                               RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) qq4)))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h =>
                                                                          qq4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) qq6) fun h => qq6))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => qq7) fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log qq2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log qq2)) fun h => log
                                                                          (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 7 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log
                                                                          (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log
                                                                          (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) qq4) 297 rfl rfl
                                                                        have qq18 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                          ({ base := 297, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                               (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12)) fun h => log qq2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                               RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) fun h =>
                                                                               RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) qq4)))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h =>
                                                                          qq4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) qq6) fun h => qq6))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => qq7) fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log qq2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log qq2)) fun h => log
                                                                          (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 8 qq4 297 rfl rfl
                                                                        have qq19 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log
                                                                          (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log
                                                                          (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) qq4
                                                                        have qq20 := RankCircuits.Tropic.Lin.radd _ _ _ _ qq17 _ _ qq18 _ _ qq14 qq19
                                                                        have qq21 := RankCircuits.Tropic.Lin.rzPlus _ _ _ qq16 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ qq20)
                                                                        have qq22 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.rscale _ _ _ _
                                                                          (@RankCircuits.Tropic.spot_intro _ _ 4 _ 297 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 5 _ 297 rfl rfl) 1 12 (@RankCircuits.Mist.Rule.log_pow qq2 12))) _ qq21
                                                                        have qq23 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ qq10 _ qq11) _ qq22
                                                                        have qq24 := RankCircuits.Tropic.Lin.radd _ _ _ _ qq9 _ _ qq18 _ _ (@RankCircuits.Tropic.spot_intro _ _ 9 _ 297 rfl rfl) rfl
                                                                        have qq25 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                          ({ base := 297, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                               (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12)) fun h => log qq2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                               RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) fun h =>
                                                                               RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) qq4)))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h =>
                                                                          qq4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) qq6) fun h => qq6))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => qq7) fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log qq2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log qq2)) fun h => log
                                                                          (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 10 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                          (log x.M) qq4) qq6) 297 rfl rfl
                                                                        have qq26 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                          ({ base := 297, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                               (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12)) fun h => log qq2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                               RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) fun h =>
                                                                               RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) qq4)))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h =>
                                                                          qq4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) qq6) fun h => qq6))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => qq7) fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log qq2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log qq2)) fun h => log
                                                                          (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 11 qq6 297 rfl rfl
                                                                        have qq27 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                          ({ base := 297, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                               (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12)) fun h => log qq2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                               RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) fun h =>
                                                                               RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) qq4)))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h =>
                                                                          qq4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) qq6) fun h => qq6))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => qq7) fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log qq2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log qq2)) fun h => log
                                                                          (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 9 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) 297 rfl rfl
                                                                        have qq28 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) qq6
                                                                        have qq29 := RankCircuits.Tropic.Lin.radd _ _ _ _ qq25 _ _ qq26 _ _ qq27 qq28
                                                                        have qq30 := RankCircuits.Tropic.Lin.rzPlus _ _ _ qq24 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ qq29)
                                                                        have qq31 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log qq2) (log x.M)
                                                                        have qq32 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 13 _ 297 rfl rfl) _ _ qq9 _ _
                                                                          (@RankCircuits.Tropic.spot_intro _ _ 5 _ 297 rfl rfl) qq31
                                                                        have qq33 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log qq2)
                                                                        have qq34 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                          ({ base := 297, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                               (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12)) fun h => log qq2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                               RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) fun h =>
                                                                               RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) qq4)))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h =>
                                                                          qq4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) qq6) fun h => qq6))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => qq7) fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log qq2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log qq2)) fun h => log
                                                                          (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 14 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log
                                                                          (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log qq2)) 297 rfl rfl
                                                                        have qq35 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                          ({ base := 297, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                               (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12)) fun h => log qq2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                               RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) fun h =>
                                                                               RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) qq4)))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h =>
                                                                          qq4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) qq6) fun h => qq6))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => qq7) fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log qq2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log qq2)) fun h => log
                                                                          (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 5 (log qq2) 297 rfl rfl
                                                                        have qq36 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                          ({ base := 297, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                               (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12)) fun h => log qq2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                               RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) fun h =>
                                                                               RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) qq4)))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h =>
                                                                          qq4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) qq6) fun h => qq6))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => qq7) fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log qq2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log qq2)) fun h => log
                                                                          (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 15 (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) 297 rfl rfl
                                                                        have qq37 := RankCircuits.Tropic.Lin.radd _ _ _ _ qq34 _ _ qq35 _ _ qq36 qq33
                                                                        have qq38 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ qq32 32) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ qq37 20)
                                                                        have qq39 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit qq6 (log x.M)
                                                                        have qq40 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 12 qq7 297 rfl rfl) _ _ qq9 _ _ qq26 qq39
                                                                        have qq41 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ qq40) _ qq38
                                                                        have qq42 := RankCircuits.Tropic.Lin.rzPlus _ _ _ qq23 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ qq30 _ qq41)
                                                                        have qq43 := RankCircuits.Tropic.Lin.ofZero _ _ true qq7 _ qq42
                                                                        let qq46 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit qq5 x.M
                                                                        have qq47 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit qq5 x.M
                                                                        have qq51 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit qq2 x.M
                                                                        have qq52 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit qq2 x.M)) qq51 (@Stamp.slack E x)
                                                                        have qq54 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) qq2
                                                                        have qq55 := @Iff.mp (1 ≤ qq2) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                          (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) qq2)) qq54 (@And.left _ _ (@Geo.slack_basic E _))
                                                                        have qq57 := fun (qq50 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true x.M) => have qq53 := (RankCircuits.Mist.Rule.bridge_nn qq2 x.M true qq52 qq50 :);
                                                                          have qq56 := (RankCircuits.Mist.Rule.bridge_nn (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) qq2 true qq55 qq53 :); (RankCircuits.Tropic.Step.pos_one _ qq56 :)
                                                                        have qq64 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                        have qq65 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                          ({ base := 297, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                               (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12)) fun h => log qq2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                               RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) fun h =>
                                                                               RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) qq4)))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h =>
                                                                          qq4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) qq6) fun h => qq6))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => qq7) fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log qq2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log qq2)) fun h => log
                                                                          (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 3 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 297 rfl rfl
                                                                        have qq66 := RankCircuits.Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq65 (RankCircuits.Tropic.Step.of_zero _ _ true qq64)
                                                                        have qq77 := fun (qq75 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true qq2) => have qq76 := (RankCircuits.Mist.Rule.bridge_nn
                                                                          (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) qq2 true qq55 qq75 :); (RankCircuits.Tropic.Step.pos_one _ qq76 :)
                                                                        have qq78 := RankCircuits.Mist.Rule.bridge_lr qq2 x.M false qq52 qq77
                                                                        have qq79 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                          ({ base := 297, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                               (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) fun h =>
                                                                               RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                               (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12)) fun h => log qq2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                               RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) fun h =>
                                                                               RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                               (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) qq4)))
                                                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h =>
                                                                          qq4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) qq6) fun h => qq6))
                                                                          (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => qq7) fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log qq2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h =>
                                                                          RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log qq2)) fun h => log
                                                                          (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) 13 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log qq2) (log x.M)) 297 rfl rfl
                                                                        have qq80 := RankCircuits.Tropic.Lin.ofGood _ _ true qq7 true _ _ qq79 qq78
                                                                        have qq81 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297 13))) qq80 32
                                                                        have qq83 := RankCircuits.Tropic.Step.pos_one RankCircuits.Mist.kit
                                                                        have qq84 := RankCircuits.Mist.Rule.bridge_lr (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) qq2 false qq55 qq83
                                                                        have qq85 := RankCircuits.Tropic.Lin.ofGood _ _ true qq7 true _ _ qq34 qq84
                                                                        have qq86 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297 14))) qq85 20
                                                                        have qq87 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) false log_one
                                                                        have qq88 := RankCircuits.Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq36 qq87
                                                                        have qq89 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 297 15)) qq88 20
                                                                        have qq90 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ qq89 _ qq86
                                                                        have qq97 := fun (qq1 : (¬x.M * ((x.M ^ 32)⁻¹ * qq2 ^ 12) ≤ x.M :)) => have qq49 := (fun (qq45 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false qq46) =>
                                                                          have qq48 := (@Iff.mpr _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true qq46) qq47 (RankCircuits.Tropic.Step.sign_cover _ _ qq45) :); (qq1 qq48 :) :);
                                                                          have qq61 := (fun (qq44 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false qq3) =>
                                                                          have qq58 := (RankCircuits.Tropic.Step.prod_right RankCircuits.Mist.kit x.M qq3 qq5 rfl qq44 :);
                                                                          have qq59 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit qq5 true qq58 :); (RankCircuits.Mist.Rule.bridge_np qq5 x.M false
                                                                          (Classical.byContradiction qq49) qq57 qq59 :) :); have qq62 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit
                                                                          (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                          (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) qq4) false
                                                                          (RankCircuits.Mist.Rule.log_mul _ _ _ rfl qq61) :); have qq63 := (RankCircuits.Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq17 qq62 :);
                                                                          have qq67 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297 3))) qq66 (RankCircuits.Tropic.Pack.spot
                                                                          (Nat.pow 297 7)) qq63 :); have qq68 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ qq43 _ qq67 :); have qq72 := (fun
                                                                          (qq69 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false qq5) => have qq70 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit qq5 true qq69 :);
                                                                          (RankCircuits.Mist.Rule.bridge_np qq5 x.M false (Classical.byContradiction qq49) qq57 qq70 :) :); have qq73 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit
                                                                          (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) qq6) false
                                                                          (RankCircuits.Mist.Rule.log_mul _ _ _ rfl qq72) :); have qq74 := (RankCircuits.Tropic.Lin.ofGood _ _ _ qq7 _ _ _ qq25 qq73 :);
                                                                          have qq82 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 297 10)) qq74 _ qq81 :);
                                                                          have qq91 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ qq82 _ qq90 :); have qq92 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ qq68 _ qq91 :); have qq94 := (fun
                                                                          (qq93 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true qq46) => qq1 (@Iff.mpr _ _ qq47 qq93) :);
                                                                          have qq95 := (RankCircuits.Mist.Rule.bridge_s qq5 x.M false qq94 qq57 :);
                                                                          (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit
                                                                             ({ base := 297, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log
                                                                                  (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) fun h => log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                                  (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) fun h =>
                                                                                  RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                  (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12)) fun h => log qq2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                                  RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                                  (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) fun h =>
                                                                                  RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                                                                                  (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit qq2 12))) qq4)))
                                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                             (fun h => qq4) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (fun h =>
                                                                             RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log x.M) qq4) qq6) fun h => qq6))
                                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12 (fun h => qq7) fun h =>
                                                                             RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log qq2) (log x.M)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h =>
                                                                             RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)) (log qq2)) fun h => log
                                                                             (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit)))) }) true qq7 true (RankCircuits.Tropic.Pack.spot (Nat.pow 297 12))
                                                                             (@RankCircuits.Tropic.spot_intro _ _ 12 _ 297 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                             (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                                             (Nat.pow 297 0)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 297 1)) 32)))
                                                                             (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 297 2))
                                                                             (RankCircuits.Tropic.Pack.spot (Nat.pow 297 0))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297 3)))))) (RankCircuits.Tropic.Pack.plus
                                                                             (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 297 4)) 1)
                                                                             (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 297 5)) 12)))) (RankCircuits.Tropic.Pack.plus
                                                                             (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 297 2)) (RankCircuits.Tropic.Pack.spot (Nat.pow 297 4)))
                                                                             (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297 6)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                                                             (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 297 7)) (RankCircuits.Tropic.Pack.spot (Nat.pow 297 8))) (RankCircuits.Tropic.Pack.swap
                                                                             (RankCircuits.Tropic.Pack.spot (Nat.pow 297 6)))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                             (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 297 1)) (RankCircuits.Tropic.Pack.spot (Nat.pow 297 8))) (RankCircuits.Tropic.Pack.swap
                                                                             (RankCircuits.Tropic.Pack.spot (Nat.pow 297 9)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                             (RankCircuits.Tropic.Pack.spot (Nat.pow 297 10)) (RankCircuits.Tropic.Pack.spot (Nat.pow 297 11))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                             (Nat.pow 297 9)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                             (RankCircuits.Tropic.Pack.spot (Nat.pow 297 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 297 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                             (Nat.pow 297 11))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                             (RankCircuits.Tropic.Pack.spot (Nat.pow 297 13)) (RankCircuits.Tropic.Pack.spot (Nat.pow 297 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                             (Nat.pow 297 5)))) 32) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot
                                                                             (Nat.pow 297 14)) (RankCircuits.Tropic.Pack.spot (Nat.pow 297 5))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297 15)))) 20)))))
                                                                             (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297 3))) (RankCircuits.Tropic.Pack.spot (Nat.pow 297 7))))
                                                                             (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 297 10)) (RankCircuits.Tropic.Pack.times
                                                                             (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 297 13))) 32)) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                             (RankCircuits.Tropic.Pack.spot (Nat.pow 297 15)) 20) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                             (Nat.pow 297 14))) 20)))) qq92 0 (@RankCircuits.Tropic.checked _ _ _ 297 rfl rfl) qq95 :)
                                                                        exact Classical.byContradiction qq97))
  · exact (x.tiny.half.price.change (hx'.restrict (x.disk P).half_sub)).mono
      (by rw [Disk.half_r,Stamp.radius]; (set_option backward.isDefEq.respectTransparency false in
                                          let q2 := Geo.slack E x.w
                                          have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let q4 := World.loss x.w 2
                                          let q5 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q2 13
                                          let q6 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)
                                          let q7 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4
                                          let q8 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q6 q4
                                          let q9 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q5 q8
                                          let q10 := log q9
                                          let q11 : ℝ := RankCircuits.Tropic.Op.mul RankCircuits.Mist.kit q9 x.M
                                          let q12 := log q11
                                          let q13 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 47
                                          let q14 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q12 (log q13)
                                          have q15 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 191, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q5) fun h =>
                                                                                                                log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                                                                (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => log x.M)
                                                                                                                fun h => log q6))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log q7)
                                                                                                                fun h => log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                (log q6) (log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                                                (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)) fun h => log q8))))
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log
                                            (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10)
                                            fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                            RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => q12) fun h =>
                                            log q13)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4)
                                            (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M))))) }) 2 (log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) 191 rfl rfl
                                          have q16 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 191, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q5) fun h =>
                                                                                                                log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                                                                (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => log x.M)
                                                                                                                fun h => log q6))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log q7)
                                                                                                                fun h => log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                (log q6) (log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                                                (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)) fun h => log q8))))
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log
                                            (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10)
                                            fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                            RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => q12) fun h =>
                                            log q13)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4)
                                            (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M))))) }) 3 (log x.M) 191 rfl rfl
                                          have q17 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q15 _ _ q16 _ _ (RankCircuits.Mist.Rule.log_pow x.M 32)
                                          have q18 := RankCircuits.Mist.Rule.log_inv (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)
                                          have q19 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 4 _ 191 rfl rfl) _ _ q15 _ _ (@RankCircuits.Tropic.spot_intro _ _ 5 _ 191 rfl rfl) q18
                                          have q20 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q17) _ q19
                                          have q21 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.rscale _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 0 _ 191 rfl rfl) _ _
                                            (@RankCircuits.Tropic.spot_intro _ _ 1 _ 191 rfl rfl) 1 13 (@RankCircuits.Mist.Rule.log_pow q2 13))) _ q20
                                          have q22 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 191, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q5) fun h =>
                                                                                                                log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                                                                (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => log x.M)
                                                                                                                fun h => log q6))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log q7)
                                                                                                                fun h => log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                (log q6) (log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                                                (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)) fun h => log q8))))
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log
                                            (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10)
                                            fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                            RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => q12) fun h =>
                                            log q13)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4)
                                            (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M))))) }) 6 (log q7) 191 rfl rfl
                                          have q23 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 191, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q5) fun h =>
                                                                                                                log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                                                                (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => log x.M)
                                                                                                                fun h => log q6))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log q7)
                                                                                                                fun h => log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                (log q6) (log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                                                (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)) fun h => log q8))))
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log
                                            (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10)
                                            fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                            RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => q12) fun h =>
                                            log q13)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4)
                                            (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M))))) }) 7 (log q4) 191 rfl rfl
                                          have q24 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 191, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q5) fun h =>
                                                                                                                log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                                                                (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => log x.M)
                                                                                                                fun h => log q6))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log q7)
                                                                                                                fun h => log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                (log q6) (log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                                                (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)) fun h => log q8))))
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log
                                            (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10)
                                            fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                            RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => q12) fun h =>
                                            log q13)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4)
                                            (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M))))) }) 5 (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) 191 rfl rfl
                                          have q25 := RankCircuits.Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ q24 (RankCircuits.Mist.Rule.log_inv q4)
                                          have q26 := RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 4 _ 191 rfl rfl) _ _ q22 _ _
                                            (@RankCircuits.Tropic.spot_intro _ _ 8 _ 191 rfl rfl) rfl)
                                          have q27 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 9 _ 191 rfl rfl) _ _
                                            (@RankCircuits.Tropic.spot_intro _ _ 10 _ 191 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 8 _ 191 rfl rfl) (@RankCircuits.Tropic.Op.subRow _ _ _)) _ (@RankCircuits.Tropic.Lin.rzNeg _ _ _
                                            (@RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 11 _ 191 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 10 _ 191 rfl rfl) _ _ q24
                                            (@RankCircuits.Mist.Rule.log_inv q8)))
                                          have q28 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q25 _ q26) _ q27
                                          have q29 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 191, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q5) fun h =>
                                                                                                                log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                                                                (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => log x.M)
                                                                                                                fun h => log q6))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log q7)
                                                                                                                fun h => log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                (log q6) (log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                                                (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)) fun h => log q8))))
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log
                                            (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10)
                                            fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                            RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => q12) fun h =>
                                            log q13)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4)
                                            (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M))))) }) 0 (log q5) 191 rfl rfl
                                          have q30 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 191, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q5) fun h =>
                                                                                                                log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                                                                (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => log x.M)
                                                                                                                fun h => log q6))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log q7)
                                                                                                                fun h => log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                (log q6) (log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                                                (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)) fun h => log q8))))
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log
                                            (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10)
                                            fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                            RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => q12) fun h =>
                                            log q13)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4)
                                            (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M))))) }) 11 (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) 191 rfl rfl
                                          have q31 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 191, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q5) fun h =>
                                                                                                                log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                                                                (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => log x.M)
                                                                                                                fun h => log q6))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log q7)
                                                                                                                fun h => log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                (log q6) (log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                                                (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)) fun h => log q8))))
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log
                                            (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10)
                                            fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                            RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => q12) fun h =>
                                            log q13)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4)
                                            (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M))))) }) 12 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log
                                            (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) 191 rfl rfl
                                          have q32 := @Eq.refl ℝ (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)))
                                          have q33 := RankCircuits.Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ q31 q32
                                          have q34 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 191, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q5) fun h =>
                                                                                                                log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                                                                (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => log x.M)
                                                                                                                fun h => log q6))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log q7)
                                                                                                                fun h => log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                (log q6) (log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                                                (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)) fun h => log q8))))
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log
                                            (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10)
                                            fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                            RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => q12) fun h =>
                                            log q13)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4)
                                            (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M))))) }) 13 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                            (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) 191 rfl rfl
                                          have q35 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 191, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q5) fun h =>
                                                                                                                log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                                                                (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => log x.M)
                                                                                                                fun h => log q6))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log q7)
                                                                                                                fun h => log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                (log q6) (log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                                                (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)) fun h => log q8))))
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log
                                            (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10)
                                            fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                            RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => q12) fun h =>
                                            log q13)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4)
                                            (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M))))) }) 14 q10 191 rfl rfl
                                          have q36 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10
                                          have q37 := RankCircuits.Tropic.Lin.radd _ _ _ _ q34 _ _ q35 _ _ q31 q36
                                          have q38 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q33 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q37)
                                          have q39 := RankCircuits.Tropic.Lin.radd _ _ _ _ q35 _ _ q16 _ _ (@RankCircuits.Tropic.spot_intro _ _ 15 _ 191 rfl rfl) rfl
                                          have q40 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 191, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q5) fun h =>
                                                                                                                log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                                                                (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => log x.M)
                                                                                                                fun h => log q6))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log q7)
                                                                                                                fun h => log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                (log q6) (log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                                                (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)) fun h => log q8))))
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log
                                            (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10)
                                            fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                            RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => q12) fun h =>
                                            log q13)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4)
                                            (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M))))) }) 16 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12) 191 rfl rfl
                                          have q41 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 191, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q5) fun h =>
                                                                                                                log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                                                                (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => log x.M)
                                                                                                                fun h => log q6))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log q7)
                                                                                                                fun h => log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                (log q6) (log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                                                (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)) fun h => log q8))))
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log
                                            (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10)
                                            fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                            RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => q12) fun h =>
                                            log q13)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4)
                                            (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M))))) }) 17 q12 191 rfl rfl
                                          have q42 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 191, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q5) fun h =>
                                                                                                                log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                                                                (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => log x.M)
                                                                                                                fun h => log q6))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h =>
                                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log q7)
                                                                                                                fun h => log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                                                                                                (log q6) (log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                                                (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)) fun h => log q8))))
                                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log
                                            (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10)
                                            fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                            RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => q12) fun h =>
                                            log q13)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4)
                                            (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M))))) }) 15 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) 191 rfl rfl
                                          have q43 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12
                                          have q44 := RankCircuits.Tropic.Lin.radd _ _ _ _ q40 _ _ q41 _ _ q42 q43
                                          have q45 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q39 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q44)
                                          have q46 := RankCircuits.Tropic.Lin.rscale _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 18 _ 191 rfl rfl) _ _ q16 _ _ (RankCircuits.Mist.Rule.log_pow x.M 47)
                                          have q47 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q12 (log q13)
                                          have q48 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 19 q14 191 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 18 _ 191 rfl rfl) _ _ q41 q47
                                          have q49 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q46 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q48)
                                          have q50 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q4) (log q2)
                                          have q51 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 20 _ 191 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 1 _ 191 rfl rfl) _ _ q23 q50
                                          have q52 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (log q2) (log x.M)
                                          have q53 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 21 _ 191 rfl rfl) _ _ q16 _ _ (@RankCircuits.Tropic.spot_intro _ _ 1 _ 191 rfl rfl) q52
                                          have q54 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q51 _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q53 14)
                                          have q55 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q38 _ q45) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q49 _ q54)
                                          have q56 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q21 _ q28) _ q55
                                          have q57 := RankCircuits.Tropic.Lin.ofZero _ _ true q14 _ q56
                                          have q58 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q6 q4
                                          have q61 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q11 q13
                                          have q64 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit x.M q13 23 rfl false
                                          have q66 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit q2 q5 6 rfl false
                                          have q68 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2
                                          have q69 := @Iff.mp (1 ≤ q2) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2)) q68
                                            (@And.left _ _ (@Geo.slack_basic E _))
                                          have q70 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit q2 q5 6 rfl true
                                          have q73 := fun (q67 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q5) => have q71 := (Iff.mp q70 (RankCircuits.Tropic.Step.sign_cover _ _ q67) :);
                                            have q72 := (RankCircuits.Mist.Rule.bridge_nn (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2 true q69 q71 :); (RankCircuits.Tropic.Step.pos_one _ q72 :)
                                          have q74 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 x.M
                                          have q75 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 x.M)) q74 (@Stamp.slack E x)
                                          have q77 := fun (q65 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false x.M) => RankCircuits.Mist.Rule.bridge_np q2 x.M true q75 q65 (Iff.mp q66 (Classical.byContradiction q73))
                                          have q78 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q5 q8
                                          have q79 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q4 q7 rfl true false
                                          have q81 := RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q6) true false
                                          have q82 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit x.M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32) 16 rfl
                                          have q83 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q4 q7 rfl true true
                                          have q86 := @Eq.refl ℝ (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)
                                          have q87 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q8 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8) q86 true true
                                          have q93 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q8 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8) q86 true false
                                          have q95 := RankCircuits.Tropic.Step.pow_odd RankCircuits.Mist.kit x.M q13 23 rfl true
                                          have q96 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit x.M q13 46 rfl
                                          have q97 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit x.M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32) 31 rfl
                                          have q105 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q4 q7 rfl false false
                                          have q114 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 191, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q5) fun h =>
                                                                                                                 log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                                                                 (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => log x.M)
                                                                                                                 fun h => log q6))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                                                                 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                                                                 log q7) fun h => log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h =>
                                                                                                                 RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h =>
                                                                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8))
                                                                                                                 fun h => log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log
                                            (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10)
                                            fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                            RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => q12) fun h =>
                                            log q13)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4)
                                            (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M))))) }) 9 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit
                                            (log q6) (log q7)) (log q8)) 191 rfl rfl
                                          have q116 := @Eq.refl ℝ (RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                          have q117 := RankCircuits.Tropic.Lin.ofGood _ _ _ q14 _ _ _ q24 (RankCircuits.Tropic.Step.of_zero _ _ false q116)
                                          have q143 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q4 q2
                                          have q144 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q4 q2)) q143 (@And.right _ _ (@Geo.slack_basic E _))
                                          have q146 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 191, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q5) fun h =>
                                                                                                                 log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                                                                 (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => log x.M)
                                                                                                                 fun h => log q6))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                                                                 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                                                                 log q7) fun h => log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h =>
                                                                                                                 RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h =>
                                                                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8))
                                                                                                                 fun h => log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log
                                            (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10)
                                            fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                            RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => q12) fun h =>
                                            log q13)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4)
                                            (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M))))) }) 20 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4) (log q2)) 191 rfl rfl
                                          have q150 := fun (q148 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q2) => have q149 := (RankCircuits.Mist.Rule.bridge_nn
                                            (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2 true q69 q148 :); (RankCircuits.Tropic.Step.pos_one _ q149 :)
                                          have q151 := RankCircuits.Mist.Rule.bridge_lr q2 x.M false q75 q150
                                          have q152 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit ({ base := 191, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                                 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q5) fun h =>
                                                                                                                 log q2) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log
                                                                                                                 (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => log x.M)
                                                                                                                 fun h => log q6))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                                                                 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                                                                 log q7) fun h => log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8 (fun h =>
                                                                                                                 RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h =>
                                                                                                                 RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8))
                                                                                                                 fun h => log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                            (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log
                                            (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10)
                                            fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                            RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => q12) fun h =>
                                            log q13)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q4)
                                            (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M))))) }) 21 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M)) 191 rfl rfl
                                          have q153 := RankCircuits.Tropic.Lin.ofGood _ _ true q14 true _ _ q152 q151
                                          have q154 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 191 21))) q153 14
                                          have q164 := fun (q1 : (¬q2 ^ 13 / ((x.M ^ 32)⁻¹ / q4) * x.M ≤ x.M ^ 47 :)) => have q63 := (fun (q60 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true
                                            (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q11 q13)) => have q62 := (@Iff.mpr _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true
                                            (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q11 q13)) q61 q60 :); (q1 q62 :) :); have q91 := (fun (q80 : ¬RankCircuits.Tropic.Good RankCircuits.Mist.kit true false q4) =>
                                            have q84 := (Iff.mpr q83 (RankCircuits.Tropic.Step.sign_cover _ _ q80) :); have q85 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q8 q58 _ _ (Iff.mpr q81 q82) q84 :);
                                            have q88 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q9 q78 _ _ (Classical.byContradiction q73) (Iff.mpr q87 q85) :); have q89 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true _ q88
                                            (Classical.byContradiction q77) :); (RankCircuits.Mist.Rule.bridge_pn q11 q13 false q63 (Iff.mpr q64 (Classical.byContradiction q77)) q89 :) :);
                                            have q92 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q8 q58 _ _ (Iff.mpr q81 q82) (Iff.mpr q79 (Classical.byContradiction q91)) :);
                                            have q94 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q9 q78 _ _ (Classical.byContradiction q73) (Iff.mpr q93 q92) :); have q103 := (fun
                                            (q59 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q6) => have q98 := (@Iff.mp (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false
                                            (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false x.M) q97 (@Iff.mp _ _ (@RankCircuits.Tropic.Step.inv_good _ _ q6
                                            (@Eq.refl ℝ q6) _ _) q59) :); have q99 := (@Iff.mpr (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q13) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false x.M) q96 q98 :);
                                            have q100 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q13 true q99 :); have q101 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false _ q94 (Iff.mp q95 q100) :);
                                            (RankCircuits.Mist.Rule.bridge_pn q11 q13 false q63 (Iff.mpr q64 (Classical.byContradiction q77)) q101 :) :); have q111 := (fun
                                            (q104 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q7) => have q106 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q4 true (Iff.mp q105 q104) :);
                                            have q107 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q8 q58 _ _ (Iff.mpr q81 q82) (Iff.mpr q83 q106) :); have q108 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q9 q78 _ _
                                            (Classical.byContradiction q73) (Iff.mpr q87 q107) :); have q109 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true _ q108 (Classical.byContradiction q77) :);
                                            (RankCircuits.Mist.Rule.bridge_pn q11 q13 false q63 (Iff.mpr q64 (Classical.byContradiction q77)) q109 :) :);
                                            have q112 := (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q6 q7 q8 q58 q103 q111 :); have q113 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)) true (RankCircuits.Mist.Rule.log_mul _ _ _ q58 q112) :);
                                            have q115 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q14 _ _ _ q114 q113 :); have q118 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 191 5)) q117
                                            (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 191 9))) q115 :); have q119 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q57 _ q118 :); have q124 := (fun
                                            (q120 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q9) => have q121 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q9 true q120 :);
                                            have q122 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl _ _ q121 (Classical.byContradiction q77) :); (RankCircuits.Mist.Rule.bridge_pn q11 q13 false q63 (Iff.mpr q64
                                            (Classical.byContradiction q77)) q122 :) :); have q125 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) false (RankCircuits.Mist.Rule.log_mul _ _ _ q78 q124) :);
                                            have q126 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q14 _ _ _ q34 q125 :); have q132 := (fun (q127 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false x.M) => have q128 := (@Iff.mpr
                                            (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q13) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false x.M) q96 q127 :);
                                            have q129 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q13 true q128 :); have q130 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q11) false _ q94 (Iff.mp q95 q129) :);
                                            (RankCircuits.Mist.Rule.bridge_pn q11 q13 false q63 (Iff.mpr q64 (Classical.byContradiction q77)) q130 :) :); have q133 := (RankCircuits.Tropic.Step.prod_nz RankCircuits.Mist.kit q9 x.M q11
                                            (@Eq.refl ℝ q11) q124 q132 :); have q134 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                            (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12) false (RankCircuits.Mist.Rule.log_mul _ _ _ rfl q133) :);
                                            have q135 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q14 _ _ _ q40 q134 :); have q136 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 191 13)) q126
                                            (RankCircuits.Tropic.Pack.spot (Nat.pow 191 16)) q135 :); have q142 := (fun (q137 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q4) =>
                                            have q138 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q8 q58 _ _ (Iff.mpr q81 q82) (@Iff.mpr _ _ q83 q137) :); have q139 := (RankCircuits.Tropic.Step.prod_sign _ _ _ q9 q78 _ _
                                            (Classical.byContradiction q73) (Iff.mpr q87 q138) :); have q140 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl true _ q139 (Classical.byContradiction q77) :);
                                            (RankCircuits.Mist.Rule.bridge_pn q11 q13 false q63 (Iff.mpr q64 (Classical.byContradiction q77)) q140 :) :); have q145 := (RankCircuits.Mist.Rule.bridge_lr q4 q2 false q144 q142 :);
                                            have q147 := (RankCircuits.Tropic.Lin.ofGood _ _ true q14 true _ _ q146 q145 :); have q155 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                            (Nat.pow 191 20))) q147 _ q154 :); have q156 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q136 _ q155 :); have q157 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q119 _ q156 :); have q161 := (fun
                                            (q158 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q13) => have q159 := (RankCircuits.Tropic.Step.prod_sign _ _ _ _ rfl false _ q94 (@Iff.mp _ _ q95 q158) :);
                                            (RankCircuits.Mist.Rule.bridge_pn q11 q13 false q63 (Iff.mpr q64 (Classical.byContradiction q77)) q159 :) :); have q162 := (RankCircuits.Mist.Rule.bridge_s q11 q13 false q63 q161 :);
                                            (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit ({ base := 191, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4
                                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => log q5) fun h => log q2)
                                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (fun h => log x.M) fun h => log q6))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7
                                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (fun h => RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit)
                                                                                                       (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => log q7) fun h => log q4)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                                                       (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h =>
                                                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q6) (log q7)) (log q8)) fun h =>
                                                                                                       log q8)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 15 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 12
                                               (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8)) fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log
                                               (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 13 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                               (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (log q5) (log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q8))) q10) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 14 (fun h => q10)
                                               fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 18 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 16 (fun h =>
                                               RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit q10 (log x.M)) q12) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 17 (fun h => q12) fun h =>
                                               log q13)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 19 (fun h => q14) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 20 (fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                               (log q4) (log q2)) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (log q2) (log x.M))))) }) true q14 true (RankCircuits.Tropic.Pack.spot (Nat.pow 191 19))
                                               (@RankCircuits.Tropic.spot_intro _ _ 19 _ 191 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                               (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 191 0)) 1)
                                               (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 191 1)) 13)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
                                               (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 191 2)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times
                                               (RankCircuits.Tropic.Pack.spot (Nat.pow 191 3)) 32)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 191 4))
                                               (RankCircuits.Tropic.Pack.spot (Nat.pow 191 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 191 5)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                               (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 191 6)) (RankCircuits.Tropic.Pack.spot (Nat.pow 191 7))) (RankCircuits.Tropic.Pack.swap
                                               (RankCircuits.Tropic.Pack.spot (Nat.pow 191 5)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 191 4))
                                               (RankCircuits.Tropic.Pack.spot (Nat.pow 191 6))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 191 8)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                               (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 191 9)) (RankCircuits.Tropic.Pack.spot (Nat.pow 191 10))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                               (Nat.pow 191 8)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 191 11)) (RankCircuits.Tropic.Pack.spot
                                               (Nat.pow 191 10))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 191 5)))))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                               (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 191 0)) (RankCircuits.Tropic.Pack.spot (Nat.pow 191 11)))
                                               (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 191 12)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                               (RankCircuits.Tropic.Pack.spot (Nat.pow 191 13)) (RankCircuits.Tropic.Pack.spot (Nat.pow 191 14))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 191 12))))))
                                               (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 191 14)) (RankCircuits.Tropic.Pack.spot (Nat.pow 191 3)))
                                               (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 191 15)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                               (RankCircuits.Tropic.Pack.spot (Nat.pow 191 16)) (RankCircuits.Tropic.Pack.spot (Nat.pow 191 17))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 191 15)))))))
                                               (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 191 18)) 1)
                                               (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 191 3)) 47))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus
                                               (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 191 19)) (RankCircuits.Tropic.Pack.spot (Nat.pow 191 18))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                               (Nat.pow 191 17)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 191 20))
                                               (RankCircuits.Tropic.Pack.spot (Nat.pow 191 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 191 7)))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus
                                               (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 191 21)) (RankCircuits.Tropic.Pack.spot (Nat.pow 191 3))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                               (Nat.pow 191 1)))) 14))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 191 5)) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 191 9)))))
                                               (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 191 13)) (RankCircuits.Tropic.Pack.spot (Nat.pow 191 16))) (RankCircuits.Tropic.Pack.plus
                                               (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 191 20))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                               (Nat.pow 191 21))) 14)))) q157 0 (@RankCircuits.Tropic.checked _ _ _ 191 rfl rfl) q162 :)
                                          exact Classical.byContradiction q164))

end Postage
end OAI.NumberTheory.ShaFiniteness.Jets
