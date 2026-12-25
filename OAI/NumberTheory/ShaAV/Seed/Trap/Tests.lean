-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Seed.Trap.Construction
public import OAI.NumberTheory.ShaAV.Disc.Basic
public import OAI.NumberTheory.ShaAV.NN.Theory
import OAI.NumberTheory.ShaAV.Mark.Transverse
import OAI.NumberTheory.ShaAV.Mark.JetAnalytic
import OAI.NumberTheory.ShaAV.Metric.Group

/-!
# Disc estimates for local trapping

Here we check the local analytic input to `Construction`, uniformly at all
nonarchimedean worlds. Take the discs from `DiscKit` around arbitrary points,
with a smaller uniform radius r that can be as small as desired. In particular
on each such disc, if we trivialize via a maximal coordinate and normalize
to agree with our given frame at the disc center, the metric weight is constant,
by the properties in `MetricKit`. Sections then have Taylor series in these
trivializations, with Cauchy bounds from the supremum of `fee`. We use derivatives
in directions of unit size as our tests. Vanishing of all the derivatives of
the section tuple along some such direction (at a common zero) is exactly the
failure of transversality, by the jet criterion `Mark.jet_transverse_iff`.
-/

noncomputable section
namespace SAV.Trap

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

variable {X : AV} {w : World} {p : X.Params} {r : ℝ}

private structure Chart (p : X.Params) (w : World) (r : ℝ) : Prop where
  pos : 0 < r
  small : r < 1
  larger : ∃ ρ, p.Disc w ρ ∧ r * X.slack w ≤ ρ

namespace Chart

variable (h : Chart p w r)
include h

private lemma disc : p.Disc w r := by
  obtain ⟨ρ, hd, le⟩ := h.larger
  exact hd.shrink h.pos (by (set_option backward.isDefEq.respectTransparency false in
                             have q2 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log ρ)
                             let q3 := Tropic.Op.sub Mist.kit (Real.log r) (Real.log ρ)
                             let q4 := (AV.slack X).toFun w
                             let q5 := Real.log q4
                             let q6 := Tropic.Op.add Mist.kit (Real.log r) q5
                             let q7 := Tropic.Op.mul Mist.kit r q4
                             let q8 := Real.log q7
                             let q9 := Tropic.Op.sub Mist.kit q6 q8
                             let q10 := Tropic.Step.one Mist.kit
                             let q11 : (Tropic.Basis Mist.kit) := { base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q3) fun h => Real.log ρ) (Tropic.fork Mist.kit 2 (fun h => Real.log r)
                                                                      (Tropic.fork Mist.kit 3 (fun h => q5) fun h => q6))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q9) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                               Tropic.Op.sub Mist.kit q8 (Real.log ρ)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) q5) fun h => Real.log q10))) }
                             have q12 := Tropic.spot_intro Mist.kit q11 1 (Real.log ρ) 21 rfl rfl
                             have q13 := Tropic.spot_intro Mist.kit q11 2 (Real.log r) 21 rfl rfl
                             have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q11 0 q3 21 rfl rfl) _ _ q12 _ _ q13 q2
                             have q15 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro Mist.kit q11 3 q5 21 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q11 4 q6 21 rfl rfl) rfl
                             have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzNeg _ _ _ q15)
                             have q17 := Tropic.Lin.radd Mist.kit q11 q9 (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro Mist.kit q11 5 q9 21 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 21 6))
                               (Tropic.spot_intro Mist.kit q11 6 q8 21 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro Mist.kit q11 4 q6 21 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
                             have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q11 7 _ 21 rfl rfl) _ _ q12 _ _ (Tropic.spot_intro Mist.kit q11 6 q8 21 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log ρ))
                             have q19 := Tropic.spot_intro Mist.kit q11 9 (Real.log q10) 21 rfl rfl
                             have q20 := Tropic.spot_intro Mist.kit q11 8 (Tropic.Op.sub Mist.kit (Real.log q10) q5) 21 rfl rfl
                             have q21 := Tropic.Lin.radd _ _ _ _ q20 _ _ (Tropic.spot_intro Mist.kit q11 3 q5 21 rfl rfl) _ _ q19 (Tropic.Op.subRow Mist.kit (Real.log q10) q5)
                             have q22 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q21)
                             have q23 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q22)
                             have q25 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
                             have q27 := fun (q24 : Tropic.Good Mist.kit false false r) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q25 (pos h) (Tropic.Step.of_zero Mist.kit r true q24)
                             have q29 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q4)) (Tropic.Op.leSub Mist.kit q10 q4) (Slack.one_le (AV.slack X) w)
                             have q31 := fun (q28 : Tropic.Good Mist.kit false false q4) => have q30 := (Mist.Rule.bridge_nn q10 q4 true q29 (Tropic.Step.of_zero Mist.kit q4 true q28) :); (Tropic.Step.pos_one _ q30 :)
                             have q32 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit r q4 q7 rfl q27 q31)
                             have q33 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro Mist.kit q11 5 q9 21 rfl rfl) (Tropic.Step.of_zero Mist.kit q9 true q32)
                             have q34 := Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q33
                             have q38 := fun (q36 : ¬Tropic.Good Mist.kit true false r) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q25 (pos h) (Tropic.Step.sign_cover _ _ q36)
                             have q41 := fun (q39 : ¬Tropic.Good Mist.kit true false q4) => have q40 := (Mist.Rule.bridge_nn q10 q4 true q29 (Tropic.Step.sign_cover _ _ q39) :); (Tropic.Step.pos_one _ q40 :)
                             have q42 := Tropic.Step.prod_sign _ _ _ q7 rfl _ _ (Classical.byContradiction q38) (Classical.byContradiction q41)
                             have q44 := fun (q35 : Tropic.Good Mist.kit true true q7) => Tropic.Step.prod_nz Mist.kit r q4 q7 (@Eq.refl ℝ q7) q27 q31 (Tropic.Step.sign_zero _ _ q42 q35)
                             have q45 := Mist.Rule.bridge_lr q7 ρ false (@Iff.mp _ _ (@Tropic.Op.leSub _ q7 ρ) le) q44
                             have q46 := Tropic.spot_intro Mist.kit q11 7 (Tropic.Op.sub Mist.kit q8 (Real.log ρ)) 21 rfl rfl
                             have q47 := Tropic.Step.of_zero Mist.kit (Real.log q10) false Real.log_one
                             have q48 := Mist.Rule.bridge_lr q10 q4 false q29 (Tropic.Step.pos_one Mist.kit)
                             have q49 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q19 q47) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))
                               (Tropic.Lin.ofGood _ _ true q3 true _ _ q20 q48)
                             have q50 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Lin.ofGood _ _ true q3 true _ _ q46 q45) _ q49
                             have q57 := fun (q54 : Tropic.Good Mist.kit true true ρ) => have q55 := (Mist.Rule.bridge_nn q7 ρ true (@Iff.mp _ _ (@Tropic.Op.leSub _ q7 ρ) le) q54 :);
                               (Tropic.Step.prod_nz Mist.kit r q4 q7 (@Eq.refl ℝ q7) q27 q31 (Tropic.Step.sign_zero _ _ q42 q55) :)
                             have q59 := fun (q1 : ¬r ≤ ρ) => have q53 := (fun (q51 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r ρ)) => have q52 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r ρ))
                               (Tropic.Op.leSub Mist.kit r ρ) q51 :); (q1 q52 :) :); (Tropic.Lin.finish Mist.kit q11 true q3 true (Tropic.Pack.spot (Nat.pow 21 0)) (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot
                                                                                        (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                        (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 3)))
                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))
                                                                                        (Tropic.Lin.plus _ _ _ _ _ q34 _ q50) 0 (@Tropic.checked _ q11 _ 21 rfl rfl) (Mist.Rule.bridge_s r ρ false q53 q57) :)
                             exact Classical.byContradiction q59))

variable [X.Standard] [X.Algebraic]

private lemma near (x : X) {z} (hz : w.sup z < r) :
    X.chord w (x + p.disc w z) x < (X.slack w)⁻¹ := by
  obtain ⟨ρ, hd, le⟩ := h.larger
  have hz' : w.sup z < ρ := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := World.sup w z
                                let q3 := Real.log q2
                                let q4 := (AV.slack X).toFun w
                                let q5 := Real.log q4
                                let q6 := Tropic.Op.add Mist.kit (Real.log r) q5
                                let q7 := Tropic.Op.mul Mist.kit r q4
                                let q8 := Real.log q7
                                let q9 := Tropic.Op.sub Mist.kit q6 q8
                                let q10 := Tropic.Op.sub Mist.kit (Real.log r) q3
                                let q11 := Tropic.Step.one Mist.kit
                                let q12 : (Tropic.Basis Mist.kit) := { base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log ρ) q3) (Tropic.fork Mist.kit 1
                                                                         (fun h => q3) fun h => Real.log ρ)) (Tropic.fork Mist.kit 3 (fun h => Real.log r) (Tropic.fork Mist.kit 4 (fun h => q5) fun h => q6))) (Tropic.fork Mist.kit 8
                                  (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => q8) fun h => Tropic.Op.sub Mist.kit q8 (Real.log ρ))) (Tropic.fork Mist.kit 9 (fun h => q10) (Tropic.fork Mist.kit 10 (fun h =>
                                  Tropic.Op.sub Mist.kit (Real.log q11) q5) fun h => Real.log q11))) }
                                have q13 := Tropic.spot_intro Mist.kit q12 3 (Real.log r) 25 rfl rfl
                                have q14 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro Mist.kit q12 4 q5 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 5 q6 25 rfl rfl) (@Eq.refl ℝ q6)
                                have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 6 q9 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 7 q8 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 5 q6 25 rfl rfl)
                                  (Tropic.Op.subRow Mist.kit q6 q8)
                                have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                have q17 := Tropic.spot_intro Mist.kit q12 0 (Tropic.Op.sub Mist.kit (Real.log ρ) q3) 25 rfl rfl
                                have q18 := Tropic.spot_intro Mist.kit q12 2 (Real.log ρ) 25 rfl rfl
                                have q19 := Tropic.Lin.radd Mist.kit q12 (Tropic.Op.sub Mist.kit (Real.log ρ) q3) (Tropic.Pack.spot (Nat.pow 25 0)) q17 q3 (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro Mist.kit q12 1 q3 25 rfl rfl)
                                  (Real.log ρ) (Tropic.Pack.spot (Nat.pow 25 2)) q18 (Tropic.Op.subRow Mist.kit (Real.log ρ) q3)
                                have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 9 q10 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 1 q3 25 rfl rfl) _ _ q13 (Tropic.Op.subRow Mist.kit (Real.log r) q3)
                                have q21 := Tropic.Lin.rzNeg Mist.kit q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) q20
                                have q22 := Tropic.spot_intro Mist.kit q12 11 (Real.log q11) 25 rfl rfl
                                have q23 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 10 _ 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 4 q5 25 rfl rfl) _ _ q22 (Tropic.Op.subRow Mist.kit (Real.log q11) q5)
                                have q24 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 8 _ 25 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro Mist.kit q12 7 q8 25 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log ρ))
                                have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
                                have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q16) _ q25
                                have q34 := fun (q32 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q2)) => have q33 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q2))
                                  (Tropic.Op.leSub Mist.kit r q2) q32 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q2 r) hz q33 :)
                                have q35 := @Finite.of_fintype (Fin (AV.g X)) (Fin.fintype (AV.g X))
                                have q37 := fun (q31 : Tropic.Good Mist.kit false false r) => Mist.Rule.bridge_pn r q2 false q34 (@World.sup_nonneg w _ q35 z) (Tropic.Step.of_zero Mist.kit r true q31)
                                have q39 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q4)) (Tropic.Op.leSub Mist.kit q11 q4) (Slack.one_le (AV.slack X) w)
                                have q41 := fun (q38 : Tropic.Good Mist.kit false false q4) => have q40 := (Mist.Rule.bridge_nn q11 q4 true q39 (Tropic.Step.of_zero Mist.kit q4 true q38) :); (Tropic.Step.pos_one _ q40 :)
                                have q44 := fun (q42 : ¬Tropic.Good Mist.kit true false r) => Mist.Rule.bridge_pn r q2 false q34 (@World.sup_nonneg w _ q35 z) (Tropic.Step.sign_cover _ _ q42)
                                have q47 := fun (q45 : ¬Tropic.Good Mist.kit true false q4) => have q46 := (Mist.Rule.bridge_nn q11 q4 true q39 (Tropic.Step.sign_cover _ _ q45) :); (Tropic.Step.pos_one _ q46 :)
                                have q48 := Tropic.Step.prod_sign _ _ _ q7 rfl _ _ (Classical.byContradiction q44) (Classical.byContradiction q47)
                                have q51 := fun (q30 : Tropic.Good Mist.kit true true ρ) => have q49 := (Mist.Rule.bridge_nn q7 ρ true (@Iff.mp _ _ (@Tropic.Op.leSub _ q7 ρ) le) q30 :);
                                  (Tropic.Step.prod_nz Mist.kit r q4 q7 (@Eq.refl ℝ q7) q37 q41 (Tropic.Step.sign_zero _ _ q48 q49) :)
                                have q53 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit r q4 q7 rfl q37 q41)
                                have q54 := Tropic.Lin.ofGood Mist.kit q12 true q10 true q9 (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro Mist.kit q12 6 q9 25 rfl rfl) (Tropic.Step.of_zero Mist.kit q9 true q53)
                                have q59 := fun (q57 : Tropic.Good Mist.kit true true q7) => Tropic.Step.prod_nz Mist.kit r q4 q7 (@Eq.refl ℝ q7) q37 q41 (Tropic.Step.sign_zero _ _ q48 q57)
                                have q60 := Mist.Rule.bridge_lr q7 ρ false (@Iff.mp _ _ (@Tropic.Op.leSub _ q7 ρ) le) q59
                                have q61 := Tropic.spot_intro Mist.kit q12 8 (Tropic.Op.sub Mist.kit q8 (Real.log ρ)) 25 rfl rfl
                                have q62 := Tropic.Step.of_zero Mist.kit (Real.log q11) false Real.log_one
                                have q63 := Tropic.Lin.ofGood Mist.kit q12 true q10 false (Real.log q11) (Tropic.Pack.spot (Nat.pow 25 11)) q22 q62
                                have q64 := Mist.Rule.bridge_lr q11 q4 false q39 (Tropic.Step.pos_one Mist.kit)
                                have q65 := Tropic.spot_intro Mist.kit q12 10 (Tropic.Op.sub Mist.kit (Real.log q11) q5) 25 rfl rfl
                                have q66 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Lin.ofGood _ _ true q10 true _ _ q65 q64)
                                have q67 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Lin.ofGood _ _ true q10 true _ _ q61 q60) _ q66
                                have q73 := fun (q1 : ¬q2 < ρ) => have q28 := (fun (q27 : ¬Tropic.Op.le Mist.kit ρ q2) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q2 ρ) q27) :); have q29 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                                  (Tropic.Op.sub Mist.kit ρ q2)) (Tropic.Op.leSub Mist.kit ρ q2) (Classical.byContradiction q28) :); have q52 := (Tropic.Lin.ofGood _ _ true q10 true _ _ q17 (Mist.Rule.bridge_lr ρ q2 false q29 q51) :);
                                  have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q54 :); have q56 := (Tropic.Lin.plus _ _ _ _ _
                                  (Tropic.Lin.ofZero _ _ true q10 _ q26) _ q55 :); have q71 := (fun (q68 : Tropic.Good Mist.kit true true q2) => have q69 := (Mist.Rule.bridge_nn q7 ρ true (@Iff.mp _ _ (@Tropic.Op.leSub _ q7 ρ) le)
                                  (Mist.Rule.bridge_nn ρ q2 true q29 q68) :); (Tropic.Step.prod_nz Mist.kit r q4 q7 (@Eq.refl ℝ q7) q37 q41 (Tropic.Step.sign_zero _ _ q48 q69) :) :);
                                  (Tropic.Lin.finish Mist.kit q12 true q10 true (Tropic.Pack.spot (Nat.pow 25 9)) (@Tropic.spot_intro _ _ 9 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot
                                     (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))))
                                     (Tropic.Lin.plus _ _ _ _ _ q56 _ q67) 0 (@Tropic.checked _ q12 _ 25 rfl rfl) (Mist.Rule.bridge_s r q2 false q34 q71) :)
                                exact Classical.byContradiction q73)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := PV.chord X.toPV w (x + AV.Params.disc p w z) x
   let q3 := (AV.slack X).toFun w
   let q4 := Tropic.Op.inv Mist.kit q3
   let q5 := Real.log q4
   let q6 := Real.log q2
   let q7 := Tropic.Op.inv Mist.kit ρ
   let q8 := World.sup w z
   let q9 := Real.log q8
   let q10 := Tropic.Op.add Mist.kit q9 (Real.log q7)
   let q11 := Tropic.Op.div Mist.kit q8 ρ
   let q12 := Real.log q11
   let q13 := Tropic.Op.sub Mist.kit q10 q12
   let q14 := Tropic.Op.mul Mist.kit r q3
   let q15 := Real.log q14
   let q16 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log r) (Real.log q3)) q15
   let q17 := Tropic.Op.sub Mist.kit (Real.log r) q9
   let q18 : (Tropic.Basis Mist.kit) := { base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                            Tropic.Step.zero Mist.kit) fun h => Tropic.Op.sub Mist.kit q5 q6)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q6) fun h => Real.log q7) (Tropic.fork Mist.kit 6 (fun h => Real.log ρ)
                                            (Tropic.fork Mist.kit 7 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q13) fun h => q12) (Tropic.fork Mist.kit 11 (fun h =>
     Tropic.Op.sub Mist.kit q6 q12) fun h => Real.log r)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.add Mist.kit (Real.log r) (Real.log q3)) fun h => q16) (Tropic.fork Mist.kit 15 (fun h => q15)
     (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit q15 (Real.log ρ)) fun h => q17)))) }
   have q19 := Tropic.spot_intro Mist.kit q18 5 (Real.log q7) 37 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 7 q9 37 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro Mist.kit q18 8 q10 37 rfl rfl) (@Eq.refl ℝ q10)
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 9 q13 37 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 10 q12 37 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 8 q10 37 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q12)
   have q22 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzNeg _ _ _ q21)
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 37 rfl rfl)
     (@Mist.Rule.log_inv ρ))) _ q22
   have q24 := Tropic.spot_intro Mist.kit q18 1 (Real.log q3) 37 rfl rfl
   have q25 := Tropic.spot_intro Mist.kit q18 2 (Tropic.Step.zero Mist.kit) 37 rfl rfl
   have q26 := Tropic.Lin.radd Mist.kit q18 q5 (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.spot_intro Mist.kit q18 0 q5 37 rfl rfl) (Real.log q3) (Tropic.Pack.spot (Nat.pow 37 1)) q24 (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot
     (Nat.pow 37 2)) q25 (Mist.Rule.log_inv q3)
   have q27 := Tropic.spot_intro Mist.kit q18 3 (Tropic.Op.sub Mist.kit q5 q6) 37 rfl rfl
   have q28 := Tropic.Lin.radd _ _ _ _ q27 _ _ (Tropic.spot_intro Mist.kit q18 4 q6 37 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 0 q5 37 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q6)
   have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q28) _ q23
   have q30 := Tropic.spot_intro Mist.kit q18 11 (Tropic.Op.sub Mist.kit q6 q12) 37 rfl rfl
   have q31 := Tropic.Lin.radd _ _ _ _ q30 _ _ (Tropic.spot_intro Mist.kit q18 10 q12 37 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 4 q6 37 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q12)
   have q32 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q18 _ _ (@Tropic.spot_intro _ q18 12 _ 37 rfl rfl) _ _ q24 _ _ (@Tropic.spot_intro _ q18 13 _ 37 rfl rfl) rfl)
   have q33 := Tropic.spot_intro Mist.kit q18 6 (Real.log ρ) 37 rfl rfl
   have q34 := Tropic.spot_intro Mist.kit q18 16 (Tropic.Op.sub Mist.kit q15 (Real.log ρ)) 37 rfl rfl
   have q35 := Tropic.Lin.radd _ _ _ _ q34 _ _ q33 _ _ (Tropic.spot_intro Mist.kit q18 15 q15 37 rfl rfl) (Tropic.Op.subRow Mist.kit q15 (Real.log ρ))
   have q36 := Tropic.spot_intro Mist.kit q18 12 (Real.log r) 37 rfl rfl
   have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 17 q17 37 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 7 q9 37 rfl rfl) _ _ q36 (Tropic.Op.subRow Mist.kit (Real.log r) q9)
   have q38 := Tropic.Lin.rzNeg Mist.kit q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))) q37
   have q39 := Tropic.spot_intro Mist.kit q18 13 (Tropic.Op.add Mist.kit (Real.log r) (Real.log q3)) 37 rfl rfl
   have q40 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log r) (Real.log q3)) q15
   have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 14 q16 37 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 15 q15 37 rfl rfl) _ _ q39 q40
   have q42 := Tropic.Lin.rzPlus _ _ _ q41 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q38)
   have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q31 _ q32) _ q42
   have q44 := Tropic.Lin.ofZero _ _ true q17 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q43)
   let q49 := Tropic.Step.one Mist.kit
   have q50 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q49 q3)) (Tropic.Op.leSub Mist.kit q49 q3) (Slack.one_le (AV.slack X) w)
   have q51 := Tropic.Step.inv_good Mist.kit q3 q4 rfl true true
   have q53 := fun (q48 : Tropic.Good Mist.kit true true q4) => have q52 := (Mist.Rule.bridge_nn q49 q3 true q50 (Iff.mp q51 q48) :); (Tropic.Step.pos_one _ q52 :)
   have q56 := Tropic.Step.inv_good Mist.kit ρ q7 rfl true false
   have q58 := @Finite.of_fintype (Fin (AV.g X)) (Fin.fintype (AV.g X))
   have q71 := Tropic.Step.inv_good Mist.kit ρ q7 rfl false false
   have q91 := fun (q89 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q8)) => have q90 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q8)) (Tropic.Op.leSub Mist.kit r q8) q89 :);
     (Iff.mp (Tropic.Op.ltNot Mist.kit q8 r) hz q90 :)
   have q93 := fun (q88 : Tropic.Good Mist.kit false false r) => Mist.Rule.bridge_pn r q8 false q91 (@World.sup_nonneg w _ q58 z) (Tropic.Step.of_zero Mist.kit r true q88)
   have q95 := Tropic.Step.inv_good Mist.kit q3 q4 rfl false false
   have q98 := fun (q94 : Tropic.Good Mist.kit false false q3) => have q96 := (Iff.mp q51 (Tropic.Step.of_zero _ _ true (Iff.mpr q95 q94)) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q49 q3 true q50 q96) :)
   have q99 := Tropic.Step.prod_nz Mist.kit r q3 q14 rfl q93 q98
   have q100 := Tropic.Step.of_zero Mist.kit q16 true (Mist.Rule.log_mul _ _ _ rfl q99)
   have q101 := Tropic.Lin.ofGood Mist.kit q18 true q17 true q16 (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.spot_intro Mist.kit q18 14 q16 37 rfl rfl) q100
   have q105 := fun (q103 : ¬Tropic.Good Mist.kit true false r) => Mist.Rule.bridge_pn r q8 false q91 (@World.sup_nonneg w _ q58 z) (Tropic.Step.sign_cover _ _ q103)
   have q106 := Tropic.Step.inv_good Mist.kit q3 q4 rfl true false
   have q109 := fun (q107 : ¬Tropic.Good Mist.kit true false q4) => have q108 := (Mist.Rule.bridge_nn q49 q3 true q50 (@Iff.mp _ _ q51 (@Tropic.Step.sign_cover _ q4 q107)) :); (Tropic.Step.pos_one _ q108 :)
   have q110 := Tropic.Step.prod_sign _ _ _ q14 rfl _ _ (Classical.byContradiction q105) (Iff.mp q106 (Classical.byContradiction q109))
   have q112 := fun (q102 : Tropic.Good Mist.kit true true q14) => Tropic.Step.prod_nz Mist.kit r q3 q14 (@Eq.refl ℝ q14) q93 q98 (Tropic.Step.sign_zero _ _ q110 q102)
   have q113 := Mist.Rule.bridge_lr q14 ρ false (@Iff.mp _ _ (@Tropic.Op.leSub _ q14 ρ) le) q112
   have q114 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14))) q101 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Lin.ofGood _ _ true q17 true _ _ q34 q113)
   have q124 := fun (q1 : ¬q2 < q3⁻¹) => have q46 := (fun (q45 : ¬Tropic.Op.le Mist.kit q4 q2) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ q2 q4) q45) :); have q47 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q2))
     (Tropic.Op.leSub Mist.kit q4 q2) (Classical.byContradiction q46) :); have q54 := (Tropic.Lin.ofGood _ _ true q17 true _ _ q27 (Mist.Rule.bridge_lr q4 q2 false q47 q53) :); have q64 := (fun (q57 : ¬Tropic.Good Mist.kit true false ρ) =>
     have q59 := (Iff.mpr (Tropic.Step.inv_good Mist.kit ρ q7 rfl true true) (Tropic.Step.sign_cover _ _ q57) :); have q60 := (Tropic.Step.prod_sign Mist.kit q8 q7 q11 (Tropic.Op.divRow Mist.kit q8 ρ) false true
     (@World.sup_nonneg w _ q58 z) q59 :); have q61 := (Mist.Rule.bridge_nn q2 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q11) (@AV.Params.Disc.add_lip_zero X p w z ρ hd qi1 qi2 x hz')) q60 :); have q62 := (Iff.mp q51
     (Mist.Rule.bridge_nn q4 q2 true q47 q61) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q49 q3 true q50 q62) :) :); have q69 := (fun (q55 : Tropic.Good Mist.kit false false q8) => have q65 := (Tropic.Step.prod_sign _ _ _ q11
     (Tropic.Op.divRow Mist.kit q8 ρ) _ _ (Tropic.Step.of_zero Mist.kit q8 true q55) (Iff.mpr q56 (Classical.byContradiction q64)) :); have q66 := (Mist.Rule.bridge_nn q2 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q11)
     (@AV.Params.Disc.add_lip_zero X p w z ρ hd qi1 qi2 x hz')) q65 :); have q67 := (Iff.mp q51 (Mist.Rule.bridge_nn q4 q2 true q47 q66) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q49 q3 true q50 q67) :) :); have q78 := (fun
     (q70 : Tropic.Good Mist.kit false false q7) => have q72 := (Tropic.Step.of_zero Mist.kit ρ true (Iff.mp q71 q70) :); have q73 := (Iff.mpr (Tropic.Step.inv_good Mist.kit ρ q7 rfl true true) q72 :);
     have q74 := (Tropic.Step.prod_sign Mist.kit q8 q7 q11 (Tropic.Op.divRow Mist.kit q8 ρ) false true (@World.sup_nonneg w _ q58 z) q73 :); have q75 := (Mist.Rule.bridge_nn q2 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q11)
     (@AV.Params.Disc.add_lip_zero X p w z ρ hd qi1 qi2 x hz')) q74 :); have q76 := (Iff.mp q51 (Mist.Rule.bridge_nn q4 q2 true q47 q75) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q49 q3 true q50 q76) :) :);
     have q79 := (Tropic.Step.prod_nz Mist.kit q8 q7 q11 (Tropic.Op.divRow Mist.kit q8 ρ) q69 q78 :); have q80 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q8 ρ) q79 :);
     have q81 := (Tropic.Lin.ofGood Mist.kit q18 true q17 false q13 (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.spot_intro Mist.kit q18 9 q13 37 rfl rfl) (Tropic.Step.of_zero Mist.kit q13 false q80) :); have q82 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))) q54 (Tropic.Pack.spot (Nat.pow 37 9)) q81 :); have q86 := (fun (q83 : Tropic.Good Mist.kit true true q2) => have q84 := (Iff.mp q51 (Mist.Rule.bridge_nn q4 q2 true q47 q83) :);
     (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q49 q3 true q50 q84) :) :); have q87 := (Mist.Rule.bridge_lr q2 q11 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q11) (@AV.Params.Disc.add_lip_zero X p w z ρ hd qi1 qi2 x hz')) q86 :);
     have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Lin.ofGood _ _ true q17 true _ _ q30 q87) _ q114 :); have q116 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q44 _ q82) _ q115 :); have q122 := (fun (q117 : Tropic.Good Mist.kit true true q8) => have q118 := (Tropic.Step.prod_sign _ _ _ q11 (Tropic.Op.divRow Mist.kit q8 ρ) _ _ q117 (Iff.mpr q56
     (Classical.byContradiction q64)) :); have q119 := (Mist.Rule.bridge_nn q2 q11 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q11) (@AV.Params.Disc.add_lip_zero X p w z ρ hd qi1 qi2 x hz')) q118 :); have q120 := (Iff.mp q51
     (Mist.Rule.bridge_nn q4 q2 true q47 q119) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q49 q3 true q50 q120) :) :);
     (Tropic.Lin.finish Mist.kit q18 true q17 true (Tropic.Pack.spot (Nat.pow 37 17)) (@Tropic.spot_intro _ _ 17 _ 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3)) (Tropic.Pack.spot
        (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 0))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))) (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 12))
        (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 14)) (Tropic.Pack.spot (Nat.pow 37 15)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 13)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 37 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))))))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.spot (Nat.pow 37 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 14)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 16)))))) q116 0 (@Tropic.checked _ q18 _ 37 rfl rfl) (Mist.Rule.bridge_s r q8 false q91 q122) :)
   exact Classical.byContradiction q124)

variable [MetricKit]

omit h in
private lemma compare (c x y : X) :
    centered X w c x y ≤ X.slack w * X.chord w y x ∧
    X.chord w y x ≤ X.slack w * centered X w c x y :=
  have e : c - x - (c - y) = y - x := by abel
  ⟨X.chord_of_sub_eq w e, X.chord_of_sub_eq w e.symm⟩

private lemma dist (c x : X) {z} (hz : w.sup z < r) :
    w.sup z * r ≤ centered X w c x (x + p.disc w z) ∧
    centered X w c x (x + p.disc w z) * r ≤ w.sup z := by
  obtain ⟨ρ, hd, le⟩ := h.larger
  have hz' : w.sup z < ρ := by (set_option backward.isDefEq.respectTransparency false in
                                let q2 := World.sup w z
                                let q3 := Real.log q2
                                let q4 := (AV.slack X).toFun w
                                let q5 := Real.log q4
                                let q6 := Tropic.Op.add Mist.kit (Real.log r) q5
                                let q7 := Tropic.Op.mul Mist.kit r q4
                                let q8 := Real.log q7
                                let q9 := Tropic.Op.sub Mist.kit q6 q8
                                let q10 := Tropic.Op.sub Mist.kit (Real.log r) q3
                                let q11 := Tropic.Step.one Mist.kit
                                let q12 : (Tropic.Basis Mist.kit) := { base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log ρ) q3) (Tropic.fork Mist.kit 1
                                                                         (fun h => q3) fun h => Real.log ρ)) (Tropic.fork Mist.kit 3 (fun h => Real.log r) (Tropic.fork Mist.kit 4 (fun h => q5) fun h => q6))) (Tropic.fork Mist.kit 8
                                  (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => q8) fun h => Tropic.Op.sub Mist.kit q8 (Real.log ρ))) (Tropic.fork Mist.kit 9 (fun h => q10) (Tropic.fork Mist.kit 10 (fun h =>
                                  Tropic.Op.sub Mist.kit (Real.log q11) q5) fun h => Real.log q11))) }
                                have q13 := Tropic.spot_intro Mist.kit q12 3 (Real.log r) 25 rfl rfl
                                have q14 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro Mist.kit q12 4 q5 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 5 q6 25 rfl rfl) (@Eq.refl ℝ q6)
                                have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 6 q9 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 7 q8 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 5 q6 25 rfl rfl)
                                  (Tropic.Op.subRow Mist.kit q6 q8)
                                have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                have q17 := Tropic.spot_intro Mist.kit q12 0 (Tropic.Op.sub Mist.kit (Real.log ρ) q3) 25 rfl rfl
                                have q18 := Tropic.spot_intro Mist.kit q12 2 (Real.log ρ) 25 rfl rfl
                                have q19 := Tropic.Lin.radd Mist.kit q12 (Tropic.Op.sub Mist.kit (Real.log ρ) q3) (Tropic.Pack.spot (Nat.pow 25 0)) q17 q3 (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.spot_intro Mist.kit q12 1 q3 25 rfl rfl)
                                  (Real.log ρ) (Tropic.Pack.spot (Nat.pow 25 2)) q18 (Tropic.Op.subRow Mist.kit (Real.log ρ) q3)
                                have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 9 q10 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 1 q3 25 rfl rfl) _ _ q13 (Tropic.Op.subRow Mist.kit (Real.log r) q3)
                                have q21 := Tropic.Lin.rzNeg Mist.kit q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) q20
                                have q22 := Tropic.spot_intro Mist.kit q12 11 (Real.log q11) 25 rfl rfl
                                have q23 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 10 _ 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 4 q5 25 rfl rfl) _ _ q22 (Tropic.Op.subRow Mist.kit (Real.log q11) q5)
                                have q24 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 8 _ 25 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro Mist.kit q12 7 q8 25 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log ρ))
                                have q25 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
                                have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q16) _ q25
                                have q34 := fun (q32 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q2)) => have q33 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q2))
                                  (Tropic.Op.leSub Mist.kit r q2) q32 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q2 r) hz q33 :)
                                have q35 := @Finite.of_fintype (Fin (AV.g X)) (Fin.fintype (AV.g X))
                                have q37 := fun (q31 : Tropic.Good Mist.kit false false r) => Mist.Rule.bridge_pn r q2 false q34 (@World.sup_nonneg w _ q35 z) (Tropic.Step.of_zero Mist.kit r true q31)
                                have q39 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q4)) (Tropic.Op.leSub Mist.kit q11 q4) (Slack.one_le (AV.slack X) w)
                                have q41 := fun (q38 : Tropic.Good Mist.kit false false q4) => have q40 := (Mist.Rule.bridge_nn q11 q4 true q39 (Tropic.Step.of_zero Mist.kit q4 true q38) :); (Tropic.Step.pos_one _ q40 :)
                                have q44 := fun (q42 : ¬Tropic.Good Mist.kit true false r) => Mist.Rule.bridge_pn r q2 false q34 (@World.sup_nonneg w _ q35 z) (Tropic.Step.sign_cover _ _ q42)
                                have q47 := fun (q45 : ¬Tropic.Good Mist.kit true false q4) => have q46 := (Mist.Rule.bridge_nn q11 q4 true q39 (Tropic.Step.sign_cover _ _ q45) :); (Tropic.Step.pos_one _ q46 :)
                                have q48 := Tropic.Step.prod_sign _ _ _ q7 rfl _ _ (Classical.byContradiction q44) (Classical.byContradiction q47)
                                have q51 := fun (q30 : Tropic.Good Mist.kit true true ρ) => have q49 := (Mist.Rule.bridge_nn q7 ρ true (@Iff.mp _ _ (@Tropic.Op.leSub _ q7 ρ) le) q30 :);
                                  (Tropic.Step.prod_nz Mist.kit r q4 q7 (@Eq.refl ℝ q7) q37 q41 (Tropic.Step.sign_zero _ _ q48 q49) :)
                                have q53 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit r q4 q7 rfl q37 q41)
                                have q54 := Tropic.Lin.ofGood Mist.kit q12 true q10 true q9 (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro Mist.kit q12 6 q9 25 rfl rfl) (Tropic.Step.of_zero Mist.kit q9 true q53)
                                have q59 := fun (q57 : Tropic.Good Mist.kit true true q7) => Tropic.Step.prod_nz Mist.kit r q4 q7 (@Eq.refl ℝ q7) q37 q41 (Tropic.Step.sign_zero _ _ q48 q57)
                                have q60 := Mist.Rule.bridge_lr q7 ρ false (@Iff.mp _ _ (@Tropic.Op.leSub _ q7 ρ) le) q59
                                have q61 := Tropic.spot_intro Mist.kit q12 8 (Tropic.Op.sub Mist.kit q8 (Real.log ρ)) 25 rfl rfl
                                have q62 := Tropic.Step.of_zero Mist.kit (Real.log q11) false Real.log_one
                                have q63 := Tropic.Lin.ofGood Mist.kit q12 true q10 false (Real.log q11) (Tropic.Pack.spot (Nat.pow 25 11)) q22 q62
                                have q64 := Mist.Rule.bridge_lr q11 q4 false q39 (Tropic.Step.pos_one Mist.kit)
                                have q65 := Tropic.spot_intro Mist.kit q12 10 (Tropic.Op.sub Mist.kit (Real.log q11) q5) 25 rfl rfl
                                have q66 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 11)) q63 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Lin.ofGood _ _ true q10 true _ _ q65 q64)
                                have q67 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Lin.ofGood _ _ true q10 true _ _ q61 q60) _ q66
                                have q73 := fun (q1 : ¬q2 < ρ) => have q28 := (fun (q27 : ¬Tropic.Op.le Mist.kit ρ q2) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q2 ρ) q27) :); have q29 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                                  (Tropic.Op.sub Mist.kit ρ q2)) (Tropic.Op.leSub Mist.kit ρ q2) (Classical.byContradiction q28) :); have q52 := (Tropic.Lin.ofGood _ _ true q10 true _ _ q17 (Mist.Rule.bridge_lr ρ q2 false q29 q51) :);
                                  have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) q52 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) q54 :); have q56 := (Tropic.Lin.plus _ _ _ _ _
                                  (Tropic.Lin.ofZero _ _ true q10 _ q26) _ q55 :); have q71 := (fun (q68 : Tropic.Good Mist.kit true true q2) => have q69 := (Mist.Rule.bridge_nn q7 ρ true (@Iff.mp _ _ (@Tropic.Op.leSub _ q7 ρ) le)
                                  (Mist.Rule.bridge_nn ρ q2 true q29 q68) :); (Tropic.Step.prod_nz Mist.kit r q4 q7 (@Eq.refl ℝ q7) q37 q41 (Tropic.Step.sign_zero _ _ q48 q69) :) :);
                                  (Tropic.Lin.finish Mist.kit q12 true q10 true (Tropic.Pack.spot (Nat.pow 25 9)) (@Tropic.spot_intro _ _ 9 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                     (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot
                                     (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))
                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))))
                                     (Tropic.Lin.plus _ _ _ _ _ q56 _ q67) 0 (@Tropic.checked _ q12 _ 25 rfl rfl) (Mist.Rule.bridge_s r q2 false q34 q71) :)
                                exact Classical.byContradiction q73)
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := World.sup w z
   let q3 := x + AV.Params.disc p w z
   let q4 := centered X w c x q3
   let q6 := Tropic.Op.mul Mist.kit q2 r
   let q7 := Tropic.Op.sub Mist.kit q6 q4
   let q9 := Tropic.Op.mul Mist.kit q4 r
   let q10 := Tropic.Op.sub Mist.kit q9 q2
   let q11 := Real.log q4
   let q12 := Tropic.Op.add Mist.kit q11 (Real.log r)
   let q13 := Real.log q9
   let q14 := Tropic.Op.sub Mist.kit q12 q13
   let q15 := Real.log q2
   let q16 := Tropic.Op.sub Mist.kit q13 q15
   let q17 := (AV.slack X).toFun w
   let q18 := Real.log q17
   let q19 := Tropic.Op.mul Mist.kit r q17
   let q20 := Real.log q19
   let q21 := Tropic.Op.inv Mist.kit ρ
   let q22 := Tropic.Op.div Mist.kit q2 ρ
   let q23 := Real.log q22
   let q24 := PV.chord X.toPV w q3 x
   let q25 := Real.log q24
   let q26 := Tropic.Op.mul Mist.kit q17 q24
   let q27 := Real.log q26
   let q28 := Real.log q6
   let q29 := Tropic.Op.sub Mist.kit q28 q11
   let q30 := Tropic.Op.div Mist.kit q24 ρ
   let q31 := Real.log q30
   let q32 := Tropic.Op.mul Mist.kit q17 q4
   let q33 := Real.log q32
   let q34 : (Tropic.Basis Mist.kit) := { base := 49, env := Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q11) fun h => Real.log r) (Tropic.fork Mist.kit 2
                                            (fun h => q12) fun h => q14)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q13) fun h => q16) (Tropic.fork Mist.kit 6 (fun h => q15) (Tropic.fork Mist.kit 7 (fun h => q18) fun h =>
                                            Tropic.Op.add Mist.kit (Real.log r) q18)))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                            (Real.log r) q18) q20) fun h => q20) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit q20 (Real.log ρ)) fun h => Real.log ρ)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h =>
                                            Real.log q21) fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit q15 (Real.log q21)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
                                            (Tropic.Op.add Mist.kit q15 (Real.log q21)) q23) fun h => q23))))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h =>
     Tropic.Op.sub Mist.kit q25 q23) fun h => q25) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit q18 q25) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q18 q25) q27)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22
     (fun h => q27) fun h => Tropic.Op.sub Mist.kit q11 q27) (Tropic.fork Mist.kit 24 (fun h => Tropic.Op.add Mist.kit q15 (Real.log r)) (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q15
     (Real.log r)) q28) fun h => q28)))) (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 27 (fun h => q29) fun h => Tropic.Op.add Mist.kit q25 (Real.log q21)) (Tropic.fork Mist.kit 29 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit q25 (Real.log q21)) q31) fun h => q31)) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.sub Mist.kit q15 q31) fun h => Tropic.Op.add Mist.kit q18 q11) (Tropic.fork Mist.kit 33 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q18 q11) q33) (Tropic.fork Mist.kit 34 (fun h => q33) fun h => Tropic.Op.sub Mist.kit q25 q33))))) }
   have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 3 q14 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 4 q13 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 2 q12 49 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q13)
   have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 5 q16 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 6 q15 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 4 q13 49 rfl rfl) (Tropic.Op.subRow Mist.kit q13 q15)
   have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q35) _ (Tropic.Lin.rzNeg _ _ _ q36)
   have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 49 rfl rfl) rfl) _ q37
   have q39 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 1 _ 49 rfl rfl) q18 _ (@Tropic.spot_intro _ q34 7 q18 49 rfl rfl) _ _ (@Tropic.spot_intro _ q34 8 _ 49 rfl rfl) rfl)
   have q40 := Tropic.spot_intro Mist.kit q34 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log r) q18) q20) 49 rfl rfl
   have q41 := Tropic.spot_intro Mist.kit q34 8 (Tropic.Op.add Mist.kit (Real.log r) q18) 49 rfl rfl
   have q42 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log r) q18) q20
   have q43 := Tropic.Lin.radd _ _ _ _ q40 _ _ (Tropic.spot_intro Mist.kit q34 10 q20 49 rfl rfl) _ _ q41 q42
   have q44 := Tropic.spot_intro Mist.kit q34 12 (Real.log ρ) 49 rfl rfl
   have q45 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q34 11 _ 49 rfl rfl) _ _ q44 _ _ (Tropic.spot_intro Mist.kit q34 10 q20 49 rfl rfl) (Tropic.Op.subRow Mist.kit q20 (Real.log ρ))
   have q46 := Tropic.Lin.rzPlus _ _ _ q39 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q45)
   have q47 := Tropic.spot_intro Mist.kit q34 13 (Real.log q21) 49 rfl rfl
   have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 6 q15 49 rfl rfl) _ _ q47 _ _ (@Tropic.spot_intro _ q34 15 _ 49 rfl rfl) rfl
   have q49 := Tropic.spot_intro Mist.kit q34 16 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q15 (Real.log q21)) q23) 49 rfl rfl
   have q50 := Tropic.spot_intro Mist.kit q34 15 (Tropic.Op.add Mist.kit q15 (Real.log q21)) 49 rfl rfl
   have q51 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q15 (Real.log q21)) q23
   have q52 := Tropic.Lin.radd _ _ _ _ q49 _ _ (Tropic.spot_intro Mist.kit q34 17 q23 49 rfl rfl) _ _ q50 q51
   have q53 := Tropic.Lin.rzPlus _ _ _ q48 _ (Tropic.Lin.rzNeg _ _ _ q52)
   have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.radd _ q34 _ _ (@Tropic.spot_intro _ q34 13 _ 49 rfl rfl) _ _ q44 _ _ (@Tropic.spot_intro _ q34 14 _ 49 rfl rfl) (@Mist.Rule.log_inv ρ))) _ q53
   have q55 := Tropic.spot_intro Mist.kit q34 21 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q18 q25) q27) 49 rfl rfl
   have q56 := Tropic.spot_intro Mist.kit q34 20 (Tropic.Op.add Mist.kit q18 q25) 49 rfl rfl
   have q57 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q18 q25) q27
   have q58 := Tropic.Lin.radd _ _ _ _ q55 _ _ (Tropic.spot_intro Mist.kit q34 22 q27 49 rfl rfl) _ _ q56 q57
   have q59 := Tropic.spot_intro Mist.kit q34 23 (Tropic.Op.sub Mist.kit q11 q27) 49 rfl rfl
   have q60 := Tropic.Lin.radd _ _ _ _ q59 _ _ (Tropic.spot_intro Mist.kit q34 22 q27 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 0 q11 49 rfl rfl) (Tropic.Op.subRow Mist.kit q11 q27)
   have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q58) _ q60
   have q62 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q34 18 _ 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 17 q23 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 19 q25 49 rfl rfl) (Tropic.Op.subRow Mist.kit q25 q23)
   have q63 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 7 q18 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 19 q25 49 rfl rfl) _ _ q56 rfl
   have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q62 _ q63) _ q61
   have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q38 _ q46) _ (Tropic.Lin.rzPlus _ _ _ q54 _ q64)
   have q66 := Tropic.spot_intro Mist.kit q34 14 (Tropic.Step.zero Mist.kit) 49 rfl rfl
   have q67 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q68 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q65) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q66 q67)
   have q70 := @Finite.of_fintype (Fin (AV.g X)) (Fin.fintype (AV.g X))
   have q72 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q17
   have q73 := @Iff.mp (1 ≤ q17) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q17)) q72 (Slack.one_le (AV.slack X) w)
   have q75 := fun (q71 : ¬Tropic.Good Mist.kit true false q17) => have q74 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q17 true q73 (Tropic.Step.sign_cover _ _ q71) :); (Tropic.Step.pos_one _ q74 :)
   have q83 := fun (q81 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q2)) => have q82 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q2)) (Tropic.Op.leSub Mist.kit r q2) q81 :);
     (Iff.mp (Tropic.Op.ltNot Mist.kit q2 r) hz q82 :)
   have q85 := fun (q80 : ¬Tropic.Good Mist.kit true false r) => Mist.Rule.bridge_pn r q2 false q83 (@World.sup_nonneg w _ q70 z) (Tropic.Step.sign_cover _ _ q80)
   have q91 := fun (q89 : Tropic.Good Mist.kit false false r) => Mist.Rule.bridge_pn r q2 false q83 (@World.sup_nonneg w _ q70 z) (Tropic.Step.of_zero Mist.kit r true q89)
   have q96 := fun (q94 : Tropic.Good Mist.kit false false q17) => have q95 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q17 true q73 (Tropic.Step.of_zero Mist.kit q17 true q94) :); (Tropic.Step.pos_one _ q95 :)
   have q97 := Tropic.Step.prod_nz Mist.kit r q17 q19 rfl q91 q96
   have q98 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log r) q18) q20) true (Mist.Rule.log_mul _ _ _ rfl q97)
   have q101 := Tropic.Step.prod_sign _ _ _ q19 rfl _ _ (Classical.byContradiction q85) (Classical.byContradiction q75)
   have q103 := fun (q100 : Tropic.Good Mist.kit true true q19) => Tropic.Step.prod_nz Mist.kit r q17 q19 (@Eq.refl ℝ q19) q91 q96 (Tropic.Step.sign_zero _ _ q101 q100)
   have q104 := Mist.Rule.bridge_lr q19 ρ false (@Iff.mp _ _ (@Tropic.Op.leSub _ q19 ρ) le) q103
   have q105 := Tropic.Lin.ofGood _ _ true q16 true _ _ (@Tropic.spot_intro _ q34 11 _ 49 rfl rfl) q104
   have q107 := Tropic.Step.inv_good Mist.kit ρ q21 rfl true false
   have q110 := fun (q108 : ¬Tropic.Good Mist.kit true false ρ) => Mist.Rule.bridge_np q19 ρ true (@Iff.mp _ _ (@Tropic.Op.leSub _ q19 ρ) le) q108 q101
   have q119 := Tropic.Step.inv_good Mist.kit ρ q21 rfl true true
   have q122 := fun (q118 : Tropic.Good Mist.kit false false q21) => have q120 := (Mist.Rule.bridge_nn q19 ρ true (@Iff.mp _ _ (@Tropic.Op.leSub _ q19 ρ) le) (Iff.mp q119 (Tropic.Step.of_zero _ _ true q118)) :);
     (Tropic.Step.prod_nz Mist.kit r q17 q19 (@Eq.refl ℝ q19) q91 q96 (Tropic.Step.sign_zero _ _ q101 q120) :)
   have q164 := fun (q8 : ¬Tropic.Good Mist.kit true true q10) => have q88 := (fun (q69 : Tropic.Good Mist.kit false false q4) => have q76 := (Tropic.Step.prod_right Mist.kit q17 q4 q32 rfl q69 :);
     have q77 := (Mist.Rule.bridge_nn q24 q32 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q24 q32) (@And.right _ _ (@compare X w qi1 qi2 qi3 c x q3))) (Tropic.Step.of_zero _ _ true q76) :); have q78 := (Tropic.Step.prod_sign Mist.kit q17 q24 q26
     (@Eq.refl ℝ q26) false true (Classical.byContradiction q75) q77 :); have q79 := (Mist.Rule.bridge_nn q4 q26 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q4 q26) (@And.left _ _ (@compare X w qi1 qi2 qi3 c x q3))) q78 :);
     have q86 := (Tropic.Step.prod_sign Mist.kit q4 r q9 (@Eq.refl ℝ q9) true false q79 (Classical.byContradiction q85) :); (Mist.Rule.bridge_pn q9 q2 false q8 (@World.sup_nonneg w _ q70 z) q86 :) :);
     have q92 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit q4 r q9 rfl q88 q91) :); have q93 := (Tropic.Lin.ofGood _ _ _ q16 _ _ _ (Tropic.spot_intro Mist.kit q34 3 q14 49 rfl rfl)
     (Tropic.Step.of_zero Mist.kit q14 false q92) :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 3)) q93 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9))) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q40 q98) :);
     have q117 := (fun (q106 : Tropic.Good Mist.kit false false q2) => have q111 := (Tropic.Step.prod_sign _ _ _ q22 (Tropic.Op.divRow Mist.kit q2 ρ) _ _ (Tropic.Step.of_zero Mist.kit q2 true q106) (Iff.mpr q107
     (Classical.byContradiction q110)) :); have q112 := (Mist.Rule.bridge_nn q24 q22 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q24 q22) (@AV.Params.Disc.add_lip_zero X p w z ρ hd qi1 qi2 x hz')) q111 :);
     have q113 := (Tropic.Step.prod_sign Mist.kit q17 q24 q26 (@Eq.refl ℝ q26) false true (Classical.byContradiction q75) q112 :); have q114 := (Mist.Rule.bridge_nn q4 q26 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q4 q26) (@And.left _ _
     (@compare X w qi1 qi2 qi3 c x q3))) q113 :); have q115 := (Tropic.Step.prod_sign Mist.kit q4 r q9 (@Eq.refl ℝ q9) true false q114 (Classical.byContradiction q85) :); (Mist.Rule.bridge_pn q9 q2 false q8
     (@World.sup_nonneg w _ q70 z) q115 :) :); have q123 := (Tropic.Step.prod_nz Mist.kit q2 q21 q22 (Tropic.Op.divRow Mist.kit q2 ρ) q117 q122 :); have q124 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q2 ρ) q123 :);
     have q125 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q15 (Real.log q21)) q23) false q124 :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 11))) q105
     (Tropic.Pack.spot (Nat.pow 49 16)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q49 q125) :); have q132 := (fun (q127 : Tropic.Good Mist.kit true true q24) => have q128 := (Tropic.Step.prod_sign _ _ _ q26 rfl _ _
     (Classical.byContradiction q75) q127 :); have q129 := (Mist.Rule.bridge_nn q4 q26 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q4 q26) (@And.left _ _ (@compare X w qi1 qi2 qi3 c x q3))) q128 :);
     have q130 := (Tropic.Step.prod_sign Mist.kit q4 r q9 (@Eq.refl ℝ q9) true false q129 (Classical.byContradiction q85) :); (Mist.Rule.bridge_pn q9 q2 false q8 (@World.sup_nonneg w _ q70 z) q130 :) :);
     have q133 := (Mist.Rule.bridge_lr q24 q22 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q24 q22) (@AV.Params.Disc.add_lip_zero X p w z ρ hd qi1 qi2 x hz')) q132 :); have q134 := (Tropic.Lin.ofGood _ _ true q16 true _ _
     (@Tropic.spot_intro _ q34 18 _ 49 rfl rfl) q133 :); have q144 := (fun (q135 : Tropic.Good Mist.kit false false q24) => have q136 := (Tropic.Step.prod_left Mist.kit q24 q21 q30 (Tropic.Op.divRow Mist.kit q24 ρ) q135 :);
     have q137 := (Mist.Rule.bridge_nn q2 q30 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q30) (@AV.Params.Disc.add_antilip_zero X p w z ρ hd qi1 qi2 x hz')) (Tropic.Step.of_zero _ _ true q136) :);
     have q138 := (Tropic.Step.prod_sign Mist.kit q2 q21 q22 (Tropic.Op.divRow Mist.kit q2 ρ) true false q137 (Iff.mpr q107 (Classical.byContradiction q110)) :); have q139 := (Mist.Rule.bridge_nn q24 q22 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q24 q22) (@AV.Params.Disc.add_lip_zero X p w z ρ hd qi1 qi2 x hz')) q138 :); have q140 := (Tropic.Step.prod_sign Mist.kit q17 q24 q26 (@Eq.refl ℝ q26) false true (Classical.byContradiction q75) q139 :);
     have q141 := (Mist.Rule.bridge_nn q4 q26 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q4 q26) (@And.left _ _ (@compare X w qi1 qi2 qi3 c x q3))) q140 :); have q142 := (Tropic.Step.prod_sign Mist.kit q4 r q9 (@Eq.refl ℝ q9) true false q141
     (Classical.byContradiction q85) :); (Mist.Rule.bridge_pn q9 q2 false q8 (@World.sup_nonneg w _ q70 z) q142 :) :); have q145 := (Tropic.Step.prod_nz Mist.kit q17 q24 q26 rfl q96 q144 :); have q146 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q18 q25) q27) false (Mist.Rule.log_mul _ _ _ rfl q145) :); have q150 := (fun (q147 : Tropic.Good Mist.kit true true q4) => have q148 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ q147
     (Classical.byContradiction q85) :); (Mist.Rule.bridge_pn q9 q2 false q8 (@World.sup_nonneg w _ q70 z) q148 :) :); have q151 := (Mist.Rule.bridge_lr q4 q26 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q4 q26) (@And.left _ _
     (@compare X w qi1 qi2 qi3 c x q3))) q150 :); have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 21)) (Tropic.Lin.ofGood _ _ _ q16 _ _ _ q55 q146) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 23)))
     (Tropic.Lin.ofGood _ _ true q16 true _ _ q59 q151) :); have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18))) q134 _ q152 :); have q154 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q68 _ q99) _ (Tropic.Lin.plus _ _ _ _ _ q126 _ q153) :); have q162 := (fun (q155 : Tropic.Good Mist.kit true true q2) => have q156 := (Tropic.Step.prod_sign _ _ _ q22 (Tropic.Op.divRow Mist.kit q2 ρ) _ _ q155
     (Iff.mpr q107 (Classical.byContradiction q110)) :); have q157 := (Mist.Rule.bridge_nn q24 q22 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q24 q22) (@AV.Params.Disc.add_lip_zero X p w z ρ hd qi1 qi2 x hz')) q156 :);
     have q158 := (Tropic.Step.prod_sign Mist.kit q17 q24 q26 (@Eq.refl ℝ q26) false true (Classical.byContradiction q75) q157 :); have q159 := (Mist.Rule.bridge_nn q4 q26 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q4 q26) (@And.left _ _
     (@compare X w qi1 qi2 qi3 c x q3))) q158 :); have q160 := (Tropic.Step.prod_sign Mist.kit q4 r q9 (@Eq.refl ℝ q9) true false q159 (Classical.byContradiction q85) :); (Mist.Rule.bridge_pn q9 q2 false q8
     (@World.sup_nonneg w _ q70 z) q160 :) :); (Tropic.Lin.finish Mist.kit q34 true q16 true (Tropic.Pack.spot (Nat.pow 49 5)) (@Tropic.spot_intro _ _ 5 _ 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 49 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.Pack.spot (Nat.pow 49 4))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 49 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.Pack.spot (Nat.pow 49 6))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 49 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 1)) (Tropic.Pack.spot (Nat.pow 49 7)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 9)) (Tropic.Pack.spot (Nat.pow 49 10)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 49 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot
                                                  (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot
                                                  (Nat.pow 49 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 16)) (Tropic.Pack.spot
                                                  (Nat.pow 49 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 18))
                                                  (Tropic.Pack.spot (Nat.pow 49 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Pack.spot
                                                  (Nat.pow 49 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 21))
                                                  (Tropic.Pack.spot (Nat.pow 49 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 23)) (Tropic.Pack.spot
                                                  (Nat.pow 49 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 3))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.spot (Nat.pow 49 16)))
                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 23))))))) q154 0
                                                  (@Tropic.checked _ q34 _ 49 rfl rfl) (Mist.Rule.bridge_s q9 q2 false q8 q162) :)
   have q165 := @Iff.mpr _ (Tropic.Good Mist.kit true true q10) (Tropic.Op.leSub Mist.kit q9 q2) (Classical.byContradiction q164)
   have q171 := fun (q169 : ¬Tropic.Good Mist.kit true false q32) => Mist.Rule.bridge_np q24 q32 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q24 q32) (@And.right _ _ (@compare X w qi1 qi2 qi3 c x q3))) q169 (PV.chord_nonneg X.toPV w q3 x)
   have q177 := Tropic.spot_intro Mist.kit q34 1 (Real.log r) 49 rfl rfl
   have q178 := Tropic.spot_intro Mist.kit q34 24 (Tropic.Op.add Mist.kit q15 (Real.log r)) 49 rfl rfl
   have q179 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 6 q15 49 rfl rfl) _ _ q177 _ _ q178 rfl
   have q180 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q15 (Real.log r)) q28
   have q181 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q34 25 _ 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 26 q28 49 rfl rfl) _ _ q178 q180
   have q182 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 27 q29 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 0 q11 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 26 q28 49 rfl rfl) (Tropic.Op.subRow Mist.kit q28 q11)
   have q183 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q181) _ (Tropic.Lin.rzNeg _ _ _ q182)
   have q184 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q179 _ q183) _ q46
   have q185 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 19 q25 49 rfl rfl) _ _ q47 _ _ (@Tropic.spot_intro _ q34 28 _ 49 rfl rfl) rfl
   have q186 := Tropic.spot_intro Mist.kit q34 29 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q25 (Real.log q21)) q31) 49 rfl rfl
   have q187 := Tropic.spot_intro Mist.kit q34 28 (Tropic.Op.add Mist.kit q25 (Real.log q21)) 49 rfl rfl
   have q188 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q25 (Real.log q21)) q31
   have q189 := Tropic.Lin.radd _ _ _ _ q186 _ _ (Tropic.spot_intro Mist.kit q34 30 q31 49 rfl rfl) _ _ q187 q188
   have q190 := Tropic.Lin.rzPlus _ _ _ q185 _ (Tropic.Lin.rzNeg _ _ _ q189)
   have q191 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q34 _ (@Tropic.Lin.radd _ q34 _ _ q47 _ _ q44 _ _ q66 (@Mist.Rule.log_inv ρ))) _ q190
   have q192 := Tropic.spot_intro Mist.kit q34 33 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q18 q11) q33) 49 rfl rfl
   have q193 := Tropic.spot_intro Mist.kit q34 32 (Tropic.Op.add Mist.kit q18 q11) 49 rfl rfl
   have q194 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q18 q11) q33
   have q195 := Tropic.Lin.radd _ _ _ _ q192 _ _ (Tropic.spot_intro Mist.kit q34 34 q33 49 rfl rfl) _ _ q193 q194
   have q196 := Tropic.spot_intro Mist.kit q34 35 (Tropic.Op.sub Mist.kit q25 q33) 49 rfl rfl
   have q197 := Tropic.Lin.radd _ _ _ _ q196 _ _ (Tropic.spot_intro Mist.kit q34 34 q33 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 19 q25 49 rfl rfl) (Tropic.Op.subRow Mist.kit q25 q33)
   have q198 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q195) _ q197
   have q199 := Tropic.spot_intro Mist.kit q34 31 (Tropic.Op.sub Mist.kit q15 q31) 49 rfl rfl
   have q200 := Tropic.Lin.radd _ _ _ _ q199 _ _ (Tropic.spot_intro Mist.kit q34 30 q31 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 6 q15 49 rfl rfl) (Tropic.Op.subRow Mist.kit q15 q31)
   have q201 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 7 q18 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 0 q11 49 rfl rfl) _ _ q193 rfl
   have q202 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q200 _ q201) _ q198
   have q203 := Tropic.Lin.rzPlus _ _ _ q184 _ (Tropic.Lin.rzPlus _ _ _ q191 _ q202)
   have q204 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q29 _ q203) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q66 q67)
   have q226 := Tropic.Lin.ofGood _ _ true q29 true _ _ (@Tropic.spot_intro _ q34 11 _ 49 rfl rfl) q104
   have q263 := fun (q1 : ¬(q2 * r ≤ q4 ∧ q4 * r ≤ q2)) => have q167 := (fun (q5 : Tropic.Good Mist.kit true true q7) => have q166 := (And.intro (@Iff.mpr _ _ (@Tropic.Op.leSub _ q6 q4) q5) q165 :); (q1 q166 :) :); have q175 := (fun
     (q173 : ¬Tropic.Good Mist.kit true false q7) => q1 (@And.intro _ _ (@Iff.mpr _ _ (@Tropic.Op.leSub _ q6 q4) (@Tropic.Step.sign_cover _ q7 q173)) q165) :); have q254 := (fun (q176 : ¬Tropic.Good Mist.kit true true q2) =>
     have q210 := (fun (q205 : Tropic.Good Mist.kit false false q2) => have q206 := (Tropic.Step.prod_left Mist.kit q2 q21 q22 (Tropic.Op.divRow Mist.kit q2 ρ) q205 :); have q207 := (Mist.Rule.bridge_nn q24 q22 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q24 q22) (@AV.Params.Disc.add_lip_zero X p w z ρ hd qi1 qi2 x hz')) (Tropic.Step.of_zero _ _ true q206) :); have q208 := (Tropic.Step.prod_sign Mist.kit q24 q21 q30 (Tropic.Op.divRow Mist.kit q24 ρ) true false q207
     (Iff.mpr q107 (Classical.byContradiction q110)) :); have q209 := (Mist.Rule.bridge_nn q2 q30 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q30) (@AV.Params.Disc.add_antilip_zero X p w z ρ hd qi1 qi2 x hz')) q208 :); (q176 q209 :) :);
     have q211 := (Tropic.Step.prod_nz Mist.kit q2 r q6 rfl q210 q91 :); have q212 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q15 (Real.log r)) q28) false (Mist.Rule.log_mul _ _ _ rfl q211) :);
     have q213 := (Tropic.Lin.ofGood _ _ _ q29 _ _ _ (@Tropic.spot_intro _ q34 25 _ 49 rfl rfl) q212 :); have q214 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 25)) q213 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9)))
     (@Tropic.Lin.ofGood _ q34 _ q29 _ _ _ q40 q98) :); have q222 := (fun (q215 : Tropic.Good Mist.kit false false q24) => have q216 := (Tropic.Step.prod_right Mist.kit q17 q24 q26 rfl q215 :); have q217 := (Mist.Rule.bridge_nn q4 q26 true
     (@Iff.mp _ _ (@Tropic.Op.leSub _ q4 q26) (@And.left _ _ (@compare X w qi1 qi2 qi3 c x q3))) (Tropic.Step.of_zero _ _ true q216) :); have q218 := (Tropic.Step.prod_sign Mist.kit q17 q4 q32 (@Eq.refl ℝ q32) false true
     (Classical.byContradiction q75) q217 :); have q219 := (Mist.Rule.bridge_nn q24 q32 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q24 q32) (@And.right _ _ (@compare X w qi1 qi2 qi3 c x q3))) q218 :);
     have q220 := (Tropic.Step.prod_sign Mist.kit q24 q21 q30 (Tropic.Op.divRow Mist.kit q24 ρ) true false q219 (Iff.mpr q107 (Classical.byContradiction q110)) :); have q221 := (Mist.Rule.bridge_nn q2 q30 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q2 q30) (@AV.Params.Disc.add_antilip_zero X p w z ρ hd qi1 qi2 x hz')) q220 :); (q176 q221 :) :); have q223 := (Tropic.Step.prod_nz Mist.kit q24 q21 q30 (Tropic.Op.divRow Mist.kit q24 ρ) q222 q122 :);
     have q224 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q24 ρ) q223 :); have q225 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q25 (Real.log q21)) q31) false q224 :);
     have q227 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 11))) q226 (Tropic.Pack.spot (Nat.pow 49 29)) (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q186 q225) :); have q228 := (Mist.Rule.bridge_lr q2 q30 false
     (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q30) (@AV.Params.Disc.add_antilip_zero X p w z ρ hd qi1 qi2 x hz')) q176 :); have q229 := (Tropic.Lin.ofGood _ _ true q29 true _ _ q199 q228 :); have q235 := (fun
     (q230 : Tropic.Good Mist.kit false false q4) => have q231 := (Tropic.Step.prod_sign _ _ _ q32 rfl _ _ (Classical.byContradiction q75) (Tropic.Step.of_zero Mist.kit q4 true q230) :); have q232 := (Mist.Rule.bridge_nn q24 q32 true
     (@Iff.mp _ _ (@Tropic.Op.leSub _ q24 q32) (@And.right _ _ (@compare X w qi1 qi2 qi3 c x q3))) q231 :); have q233 := (Tropic.Step.prod_sign Mist.kit q24 q21 q30 (Tropic.Op.divRow Mist.kit q24 ρ) true false q232 (Iff.mpr q107
     (Classical.byContradiction q110)) :); have q234 := (Mist.Rule.bridge_nn q2 q30 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q30) (@AV.Params.Disc.add_antilip_zero X p w z ρ hd qi1 qi2 x hz')) q233 :); (q176 q234 :) :);
     have q236 := (Tropic.Step.prod_nz Mist.kit q17 q4 q32 rfl q96 q235 :); have q237 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q18 q11) q33) false (Mist.Rule.log_mul _ _ _ rfl q236) :);
     have q241 := (fun (q238 : Tropic.Good Mist.kit true true q24) => have q239 := (Tropic.Step.prod_sign _ _ _ q30 (Tropic.Op.divRow Mist.kit q24 ρ) _ _ q238 (Iff.mpr q107 (Classical.byContradiction q110)) :);
     have q240 := (Mist.Rule.bridge_nn q2 q30 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q30) (@AV.Params.Disc.add_antilip_zero X p w z ρ hd qi1 qi2 x hz')) q239 :); (q176 q240 :) :); have q242 := (Mist.Rule.bridge_lr q24 q32 false
     (@Iff.mp _ _ (@Tropic.Op.leSub _ q24 q32) (@And.right _ _ (@compare X w qi1 qi2 qi3 c x q3))) q241 :); have q243 := (Tropic.Lin.ofGood _ _ true q29 true _ _ q196 q242 :); have q244 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 49 33)) (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q192 q237) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 35))) q243 :); have q245 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 31))) q229 _ q244 :);
     have q246 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q204 _ q214) _ (Tropic.Lin.plus _ _ _ _ _ q227 _ q245) :); have q252 := (fun (q247 : Tropic.Good Mist.kit true true q4) =>
     have q248 := (Tropic.Step.prod_sign _ _ _ q32 rfl _ _ (Classical.byContradiction q75) q247 :); have q249 := (Mist.Rule.bridge_nn q24 q32 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q24 q32) (@And.right _ _
     (@compare X w qi1 qi2 qi3 c x q3))) q248 :); have q250 := (Tropic.Step.prod_sign Mist.kit q24 q21 q30 (Tropic.Op.divRow Mist.kit q24 ρ) true false q249 (Iff.mpr q107 (Classical.byContradiction q110)) :);
     have q251 := (Mist.Rule.bridge_nn q2 q30 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q30) (@AV.Params.Disc.add_antilip_zero X p w z ρ hd qi1 qi2 x hz')) q250 :); (q176 q251 :) :); (Tropic.Lin.finish Mist.kit q34 true q29 true
     (Tropic.Pack.spot (Nat.pow 49 27)) (Tropic.spot_intro Mist.kit q34 27 q29 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 24)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 25))
     (Tropic.Pack.spot (Nat.pow 49 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 24))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 27)) (Tropic.Pack.spot (Nat.pow 49 0))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49 26))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 1)) (Tropic.Pack.spot (Nat.pow 49 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 9)) (Tropic.Pack.spot (Nat.pow 49 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 49 11)) (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13))
     (Tropic.Pack.spot (Nat.pow 49 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 19)) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49 28)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 29)) (Tropic.Pack.spot (Nat.pow 49 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 28)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 31)) (Tropic.Pack.spot (Nat.pow 49 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Pack.spot (Nat.pow 49 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 32))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 33))
     (Tropic.Pack.spot (Nat.pow 49 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 35)) (Tropic.Pack.spot (Nat.pow 49 34))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 49 19)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 25)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.spot (Nat.pow 49 29))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 31))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 33)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 49 35))))))) q246 0 (@Tropic.checked _ q34 _ 49 rfl rfl) (Mist.Rule.bridge_s q6 q4 false q167 q252) :) :); have q255 := (Tropic.Step.prod_sign _ _ _ q6 rfl _ _ (Classical.byContradiction q254)
     (Classical.byContradiction q85) :); have q257 := (fun (q172 : ¬Tropic.Good Mist.kit true true q4) => Mist.Rule.bridge_np q6 q4 false (Classical.byContradiction q175) q172 q255 :); have q258 := (Tropic.Step.prod_sign _ _ _ q32 rfl _ _
     (Classical.byContradiction q75) (Classical.byContradiction q257) :); have q259 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q171) q258 :); have q261 := (fun (q168 : ¬Tropic.Good Mist.kit false false q4) =>
     Tropic.Step.prod_nz Mist.kit q17 q4 q32 (@Eq.refl ℝ q32) q96 q168 q259 :); have q262 := (Tropic.Step.of_zero Mist.kit q4 false (Classical.byContradiction q261) :); (Mist.Rule.bridge_pn q6 q4 false q167 q262 q255 :)
   exact Classical.byContradiction q263)

private lemma cover {c x y : X} (hy : centered X w c x y < r^2) :
    ∃ z, w.sup z < r ∧ x + p.disc w z = y := by
  obtain ⟨ρ, hd, le⟩ := h.larger
  have d := compare (w := w) c x y
  obtain ⟨z, hz, rfl⟩ := hd.add_surj (x := x) (y := y) (by (set_option backward.isDefEq.respectTransparency false in
                                                            let q2 := PV.chord X.toPV w y x
                                                            let q3 : ℝ := Tropic.Op.pow Mist.kit ρ 2
                                                            let q4 := Real.log q2
                                                            let q5 : ℝ := Tropic.Op.pow Mist.kit r 2
                                                            let q6 := centered X w c x y
                                                            let q7 := Real.log q6
                                                            let q8 : ℝ := Tropic.Op.sub Mist.kit (Real.log q5) q7
                                                            let q9 := (AV.slack X).toFun w
                                                            let q10 := Real.log q9
                                                            let q11 : ℝ := Tropic.Op.mul Mist.kit r q9
                                                            let q12 := Real.log q11
                                                            let q13 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log r) q10) q12
                                                            let q14 : ℝ := Tropic.Op.mul Mist.kit q9 q2
                                                            let q15 := Real.log q14
                                                            let q16 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q10 q4) q15
                                                            let q17 : ℝ := Tropic.Op.add Mist.kit q10 q7
                                                            let q18 : ℝ := Tropic.Op.mul Mist.kit q9 q6
                                                            let q19 := Real.log q18
                                                            let q20 : ℝ := Tropic.Op.sub Mist.kit q17 q19
                                                            let q21 : (Tropic.Basis Mist.kit) := { base := 117, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q3)
                                                                                                     fun h => Real.log ρ) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) q4) (Tropic.fork Mist.kit 3 (fun h => q4)
                                                                                                     fun h => Real.log q5))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log r) fun h => q8) (Tropic.fork Mist.kit 7
                                                                                                     (fun h => q7) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Tropic.Op.add Mist.kit (Real.log r) q10)))) (Tropic.fork Mist.kit 14
                                                              (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q13) fun h => q12) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit q12 (Real.log ρ))
                                                              (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.add Mist.kit q10 q4) fun h => q16))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h => q15) (Tropic.fork Mist.kit 16
                                                              (fun h => Tropic.Op.sub Mist.kit q7 q15) fun h => q17)) (Tropic.fork Mist.kit 18 (fun h => q20) (Tropic.fork Mist.kit 19 (fun h => q19) fun h =>
                                                              Tropic.Op.sub Mist.kit q4 q19)))) }
                                                            have q22 := Tropic.spot_intro Mist.kit q21 4 (Real.log q5) 117 rfl rfl
                                                            have q23 := Tropic.spot_intro Mist.kit q21 5 (Real.log r) 117 rfl rfl
                                                            have q24 := Tropic.Lin.rscale _ _ _ _ q22 _ _ q23 _ _ (Mist.Rule.log_pow r 2)
                                                            have q25 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) 2
                                                            have q26 := Tropic.spot_intro Mist.kit q21 0 (Real.log q3) 117 rfl rfl
                                                            have q27 := Tropic.spot_intro Mist.kit q21 2 (Tropic.Op.sub Mist.kit (Real.log q3) q4) 117 rfl rfl
                                                            have q28 := Tropic.Lin.radd _ _ _ _ q27 _ _ (Tropic.spot_intro Mist.kit q21 3 q4 117 rfl rfl) _ _ q26 (Tropic.Op.subRow Mist.kit (Real.log q3) q4)
                                                            have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q28 2) _ q25
                                                            have q30 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 117 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 117 rfl rfl) 1 2
                                                              (@Mist.Rule.log_pow ρ 2)) 2) _ q29
                                                            have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q21 6 q8 117 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q21 7 q7 117 rfl rfl) _ _ q22 (Tropic.Op.subRow Mist.kit
                                                              (Real.log q5) q7)
                                                            have q32 := Tropic.Lin.rzNeg Mist.kit q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 117 6)) (Tropic.Pack.spot (Nat.pow 117 7))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 117 4)))) q31
                                                            have q33 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q21 _ (@Tropic.Lin.radd _ q21 _ _ q23 q10 _ (@Tropic.spot_intro _ q21 8 q10 117 rfl rfl) _ _
                                                              (@Tropic.spot_intro _ q21 9 _ 117 rfl rfl) rfl)) 4
                                                            have q34 := Tropic.spot_intro Mist.kit q21 10 q13 117 rfl rfl
                                                            have q35 := Tropic.spot_intro Mist.kit q21 11 q12 117 rfl rfl
                                                            have q36 := Tropic.spot_intro Mist.kit q21 9 (Tropic.Op.add Mist.kit (Real.log r) q10) 117 rfl rfl
                                                            have q37 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log r) q10) q12
                                                            have q38 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.radd _ _ _ _ q34 _ _ q35 _ _ q36 q37) 4
                                                            have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q32 2) _ (Tropic.Lin.rzPlus _ _ _ q33 _ q38)
                                                            have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q21 8 q10 117 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q21 3 q4 117 rfl rfl) _ _
                                                              (@Tropic.spot_intro _ q21 13 _ 117 rfl rfl) rfl
                                                            have q41 := Tropic.spot_intro Mist.kit q21 14 q16 117 rfl rfl
                                                            have q42 := Tropic.spot_intro Mist.kit q21 15 q15 117 rfl rfl
                                                            have q43 := Tropic.spot_intro Mist.kit q21 13 (Tropic.Op.add Mist.kit q10 q4) 117 rfl rfl
                                                            have q44 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q10 q4) q15
                                                            have q45 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q41 _ _ q42 _ _ q43 q44)
                                                            have q46 := Tropic.spot_intro Mist.kit q21 1 (Real.log ρ) 117 rfl rfl
                                                            have q47 := Tropic.spot_intro Mist.kit q21 12 (Tropic.Op.sub Mist.kit q12 (Real.log ρ)) 117 rfl rfl
                                                            have q48 := Tropic.Lin.radd _ _ _ _ q47 _ _ q46 _ _ q35 (Tropic.Op.subRow Mist.kit q12 (Real.log ρ))
                                                            have q49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q48 4) _ (Tropic.Lin.rzPlus _ _ _ q40 _ q45)
                                                            have q50 := Tropic.spot_intro Mist.kit q21 16 (Tropic.Op.sub Mist.kit q7 q15) 117 rfl rfl
                                                            have q51 := Tropic.Lin.radd _ _ _ _ q50 _ _ q42 _ _ (Tropic.spot_intro Mist.kit q21 7 q7 117 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q15)
                                                            have q52 := Tropic.spot_intro Mist.kit q21 17 q17 117 rfl rfl
                                                            have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q21 8 q10 117 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q21 7 q7 117 rfl rfl) _ _ q52 rfl
                                                            have q54 := Tropic.Lin.rzPlus _ _ _ q51 _ (Tropic.Lin.rzTimes _ _ _ q53 3)
                                                            have q55 := Tropic.spot_intro Mist.kit q21 18 q20 117 rfl rfl
                                                            have q56 := Tropic.spot_intro Mist.kit q21 19 q19 117 rfl rfl
                                                            have q57 := Tropic.Lin.radd Mist.kit q21 q20 (Tropic.Pack.spot (Nat.pow 117 18)) q55 q19 (Tropic.Pack.spot (Nat.pow 117 19)) q56 q17 (Tropic.Pack.spot (Nat.pow 117 17)) q52
                                                              (Tropic.Op.subRow Mist.kit q17 q19)
                                                            have q58 := Tropic.Lin.rzNeg Mist.kit q21 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 117 18)) (Tropic.Pack.spot (Nat.pow 117 19))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 117 17)))) q57
                                                            have q59 := Tropic.spot_intro Mist.kit q21 20 (Tropic.Op.sub Mist.kit q4 q19) 117 rfl rfl
                                                            have q60 := Tropic.Lin.radd _ _ _ _ q59 _ _ q56 _ _ (Tropic.spot_intro Mist.kit q21 3 q4 117 rfl rfl) (Tropic.Op.subRow Mist.kit q4 q19)
                                                            have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q58 3) _ (Tropic.Lin.rzTimes _ _ _ q60 3)
                                                            have q62 := Tropic.Lin.rzPlus _ _ _ q49 _ (Tropic.Lin.rzPlus _ _ _ q54 _ q61)
                                                            have q63 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q39) _ q62
                                                            have q70 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
                                                            have q72 := fun (q69 : Tropic.Good Mist.kit false false r) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q70 (pos h) (Tropic.Step.of_zero Mist.kit r true q69)
                                                            have q74 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q9
                                                            have q75 := @Iff.mp (1 ≤ q9) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q9)) q74 (Slack.one_le (AV.slack X) w)
                                                            have q77 := fun (q73 : Tropic.Good Mist.kit false false q9) => have q76 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q9 true q75
                                                              (Tropic.Step.of_zero Mist.kit q9 true q73) :); (Tropic.Step.pos_one _ q76 :)
                                                            have q80 := fun (q78 : ¬Tropic.Good Mist.kit true false r) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q70 (pos h) (Tropic.Step.sign_cover _ _ q78)
                                                            have q83 := fun (q81 : ¬Tropic.Good Mist.kit true false q9) => have q82 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q9 true q75 (Tropic.Step.sign_cover _ _ q81) :);
                                                              (Tropic.Step.pos_one _ q82 :)
                                                            have q84 := Tropic.Step.prod_sign _ _ _ q11 rfl _ _ (Classical.byContradiction q80) (Classical.byContradiction q83)
                                                            have q87 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 ρ)) (Tropic.Op.leSub Mist.kit q11 ρ) le
                                                            have q90 := fun (q68 : Tropic.Good Mist.kit true true q3) => have q85 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit ρ q3 1 rfl) q68 :); have q86 := (@Iff.mp
                                                              (Tropic.Good Mist.kit false false q3) (Tropic.Good Mist.kit false false ρ) (Tropic.Step.pow_zero_link Mist.kit ρ q3 1 rfl) q85 :); have q88 := (Mist.Rule.bridge_nn q11 ρ true q87
                                                              (Tropic.Step.of_zero Mist.kit ρ true q86) :); (Tropic.Step.prod_nz Mist.kit r q9 q11 rfl q72 q77 (Tropic.Step.sign_zero _ _ q84 q88) :)
                                                            have q94 := Tropic.Step.prod_nz Mist.kit r q9 q11 rfl q72 q77
                                                            have q95 := Tropic.Step.of_zero Mist.kit q13 true (Mist.Rule.log_mul _ _ _ rfl q94)
                                                            have q96 := Tropic.Lin.ofGood Mist.kit q21 true q8 true q13 (Tropic.Pack.spot (Nat.pow 117 10)) q34 q95
                                                            have q97 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 117 10))) q96 4
                                                            have q100 := fun (q98 : Tropic.Good Mist.kit true true q11) => Tropic.Step.prod_nz Mist.kit r q9 q11 rfl q72 q77 (Tropic.Step.sign_zero _ _ q84 q98)
                                                            have q101 := Tropic.Lin.ofGood _ _ true q8 true _ _ q47 (Mist.Rule.bridge_lr q11 ρ false q87 q100)
                                                            have q102 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 117 12))) q101 4
                                                            have q105 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q14)) (Tropic.Op.leSub Mist.kit q6 q14) (@And.left _ _ d)
                                                            have q108 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q18)) (Tropic.Op.leSub Mist.kit q2 q18) (@And.right _ _ d)
                                                            let q148 : ℝ := Tropic.Op.sub Mist.kit q5 q6
                                                            have q150 := fun (q147 : Tropic.Good Mist.kit true true q148) => have q149 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q148) (Tropic.Op.leSub Mist.kit q5 q6) q147 :);
                                                              (Iff.mp (Tropic.Op.ltNot Mist.kit q6 q5) hy q149 :)
                                                            have q152 := fun (q1 : (¬q2 < ρ ^ 2 :)) => have q66 := (fun (q64 : ¬Tropic.Op.le Mist.kit q3 q2) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q2 q3) q64) :); have q67 := (@Iff.mp _
                                                              (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q2)) (Tropic.Op.leSub Mist.kit q3 q2) (Classical.byContradiction q66) :);
                                                              have q91 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q27 (Mist.Rule.bridge_lr q3 q2 false q67 q90) :); have q92 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 117 2))) q91 2 :); have q93 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q63) _ q92 :); have q103 := (Tropic.Lin.plus _ _ _ _ _ q93 _
                                                              (Tropic.Lin.plus _ _ _ _ _ q97 _ q102) :); have q114 := (fun (q104 : Tropic.Good Mist.kit false false q14) => have q106 := (Mist.Rule.bridge_nn q6 q14 true q105
                                                              (Tropic.Step.of_zero Mist.kit q14 true q104) :); have q107 := (Tropic.Step.prod_sign Mist.kit q9 q6 q18 (@Eq.refl ℝ q18) false true (Classical.byContradiction q83) q106 :);
                                                              have q109 := (Mist.Rule.bridge_nn q3 q2 true q67 (Mist.Rule.bridge_nn q2 q18 true q108 q107) :); have q110 := (Tropic.Step.sign_zero _ _
                                                              (Tropic.Step.pow_even Mist.kit ρ q3 1 rfl) q109 :); have q111 := (@Iff.mp (Tropic.Good Mist.kit false false q3) (Tropic.Good Mist.kit false false ρ)
                                                              (Tropic.Step.pow_zero_link Mist.kit ρ q3 1 rfl) q110 :); have q112 := (Mist.Rule.bridge_nn q11 ρ true q87 (Tropic.Step.of_zero Mist.kit ρ true q111) :);
                                                              (Tropic.Step.prod_nz Mist.kit r q9 q11 rfl q72 q77 (Tropic.Step.sign_zero _ _ q84 q112) :) :); have q115 := (Tropic.Step.of_zero Mist.kit q16 false
                                                              (Mist.Rule.log_mul _ _ _ rfl q114) :); have q116 := (Tropic.Lin.ofGood Mist.kit q21 true q8 false q16 (Tropic.Pack.spot (Nat.pow 117 14)) q41 q115 :); have q124 := (fun
                                                              (q117 : Tropic.Good Mist.kit true true q6) => have q118 := (Tropic.Step.prod_sign _ _ _ q18 rfl _ _ (Classical.byContradiction q83) q117 :);
                                                              have q119 := (Mist.Rule.bridge_nn q3 q2 true q67 (Mist.Rule.bridge_nn q2 q18 true q108 q118) :); have q120 := (Tropic.Step.sign_zero _ _
                                                              (Tropic.Step.pow_even Mist.kit ρ q3 1 rfl) q119 :); have q121 := (@Iff.mp (Tropic.Good Mist.kit false false q3) (Tropic.Good Mist.kit false false ρ)
                                                              (Tropic.Step.pow_zero_link Mist.kit ρ q3 1 rfl) q120 :); have q122 := (Mist.Rule.bridge_nn q11 ρ true q87 (Tropic.Step.of_zero Mist.kit ρ true q121) :);
                                                              (Tropic.Step.prod_nz Mist.kit r q9 q11 rfl q72 q77 (Tropic.Step.sign_zero _ _ q84 q122) :) :); have q125 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q50
                                                              (Mist.Rule.bridge_lr q6 q14 false q105 q124) :); have q126 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 117 14)) q116 (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 117 16))) q125 :); have q134 := (fun (q127 : Tropic.Good Mist.kit false false q6) => have q128 := (Tropic.Step.prod_sign _ _ _ q18 rfl _ _
                                                              (Classical.byContradiction q83) (Tropic.Step.of_zero Mist.kit q6 true q127) :); have q129 := (Mist.Rule.bridge_nn q3 q2 true q67 (Mist.Rule.bridge_nn q2 q18 true q108 q128) :);
                                                              have q130 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit ρ q3 1 rfl) q129 :); have q131 := (@Iff.mp (Tropic.Good Mist.kit false false q3)
                                                              (Tropic.Good Mist.kit false false ρ) (Tropic.Step.pow_zero_link Mist.kit ρ q3 1 rfl) q130 :); have q132 := (Mist.Rule.bridge_nn q11 ρ true q87
                                                              (Tropic.Step.of_zero Mist.kit ρ true q131) :); (Tropic.Step.prod_nz Mist.kit r q9 q11 rfl q72 q77 (Tropic.Step.sign_zero _ _ q84 q132) :) :);
                                                              have q135 := (Tropic.Step.prod_nz Mist.kit q9 q6 q18 rfl q77 q134 :); have q136 := (Tropic.Step.of_zero Mist.kit q20 false (Mist.Rule.log_mul _ _ _ rfl q135) :);
                                                              have q137 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 117 18)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q55 q136) 3 :); have q143 := (fun
                                                              (q138 : Tropic.Good Mist.kit true true q2) => have q139 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit ρ q3 1 rfl) (Mist.Rule.bridge_nn q3 q2 true q67 q138) :);
                                                              have q140 := (@Iff.mp (Tropic.Good Mist.kit false false q3) (Tropic.Good Mist.kit false false ρ) (Tropic.Step.pow_zero_link Mist.kit ρ q3 1 rfl) q139 :);
                                                              have q141 := (Mist.Rule.bridge_nn q11 ρ true q87 (Tropic.Step.of_zero Mist.kit ρ true q140) :); (Tropic.Step.prod_nz Mist.kit r q9 q11 rfl q72 q77
                                                              (Tropic.Step.sign_zero _ _ q84 q141) :) :); have q144 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q59 (Mist.Rule.bridge_lr q2 q18 false q108 q143) :);
                                                              have q145 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 117 20))) q144 3 :); have q146 := (Tropic.Lin.plus _ _ _ _ _ q126 _
                                                              (Tropic.Lin.plus _ _ _ _ _ q137 _ q145) :); (Tropic.Lin.finish Mist.kit q21 true q8 true (Tropic.Pack.spot (Nat.pow 117 6)) (@Tropic.spot_intro _ _ 6 _ 117 rfl rfl)
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 117 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                             (Nat.pow 117 1)) 2))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                             (Nat.pow 117 2)) (Tropic.Pack.spot (Nat.pow 117 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 117 0)))) 2) (Tropic.Pack.times
                                                                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 117 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                             (Tropic.Pack.spot (Nat.pow 117 5)) 2)))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 117 6)) (Tropic.Pack.spot (Nat.pow 117 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 117 4))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                             (Nat.pow 117 5)) (Tropic.Pack.spot (Nat.pow 117 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 117 9))))) 4) (Tropic.Pack.times
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 117 10)) (Tropic.Pack.spot (Nat.pow 117 11))) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 117 9)))) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 117 12)) (Tropic.Pack.spot (Nat.pow 117 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 117 11)))) 4) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 117 8)) (Tropic.Pack.spot
                                                                                                             (Nat.pow 117 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 117 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.spot (Nat.pow 117 14)) (Tropic.Pack.spot (Nat.pow 117 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 117 13)))))))
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 117 16)) (Tropic.Pack.spot
                                                                                                             (Nat.pow 117 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 117 7)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.spot (Nat.pow 117 8)) (Tropic.Pack.spot (Nat.pow 117 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 117 17)))) 3))
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 117 18))
                                                                                                             (Tropic.Pack.spot (Nat.pow 117 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 117 17))))) 3) (Tropic.Pack.times
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 117 20)) (Tropic.Pack.spot (Nat.pow 117 19))) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 117 3)))) 3))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 117 2))) 2))
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 117 10))) 4) (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 117 12))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 117 14)) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 117 16)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 117 18)) 3)
                                                                                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 117 20))) 3)))) (Tropic.Lin.plus _ _ _ _ _ q103 _ q146) 1
                                                                                                             (@Tropic.checked _ q21 _ 117 rfl rfl) (Mist.Rule.bridge_s q5 q6 false q150 q124) :)
                                                            exact Classical.byContradiction q152))
  exact ⟨z, by (set_option backward.isDefEq.respectTransparency false in
                rename_i qi1 qi2 _
                let q2 := World.sup w z
                let q3 := Real.log q2
                let q4 := Tropic.Op.pow Mist.kit r 2
                let q5 := x + AV.Params.disc p w z
                let q6 := centered X w c x q5
                let q7 := Real.log q6
                let q8 := Tropic.Op.sub Mist.kit (Real.log q4) q7
                let q9 := (AV.slack X).toFun w
                let q10 := Tropic.Op.add Mist.kit (Real.log r) (Real.log q9)
                let q11 := Tropic.Op.mul Mist.kit r q9
                let q12 := Real.log q11
                let q13 := Tropic.Op.sub Mist.kit q10 q12
                let q14 := Tropic.Op.add Mist.kit (Real.log q9) q7
                let q15 := Tropic.Op.mul Mist.kit q9 q6
                let q16 := Real.log q15
                let q17 := Tropic.Op.sub Mist.kit q14 q16
                let q18 := PV.chord X.toPV w q5 x
                let q19 := Real.log q18
                let q20 := Tropic.Op.inv Mist.kit ρ
                let q21 := Tropic.Op.add Mist.kit q19 (Real.log q20)
                let q22 := Tropic.Op.div Mist.kit q18 ρ
                let q23 := Real.log q22
                let q24 := Tropic.Op.sub Mist.kit q21 q23
                let q25 : (Tropic.Basis Mist.kit) := { base := 49, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log r) q3) fun h => q3)
                                                         (Tropic.fork Mist.kit 2 (fun h => Real.log r) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) fun h => q8))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => q7)
                                                         (Tropic.fork Mist.kit 6 (fun h => Real.log q9) fun h => q10)) (Tropic.fork Mist.kit 8 (fun h => q13) (Tropic.fork Mist.kit 9 (fun h => q12) fun h => Tropic.Op.sub Mist.kit q12
                                                         (Real.log ρ))))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 11 (fun h => Real.log ρ) (Tropic.fork Mist.kit 12 (fun h => q14) fun h => q17))
                  (Tropic.fork Mist.kit 14 (fun h => q16) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit q19 q16) fun h => q19))) (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (fun h => Real.log q20) (Tropic.fork Mist.kit 18
                  (fun h => Tropic.Step.zero Mist.kit) fun h => q21)) (Tropic.fork Mist.kit 20 (fun h => q24) (Tropic.fork Mist.kit 21 (fun h => q23) fun h => Tropic.Op.sub Mist.kit q3 q23)))) }
                have q26 := Tropic.spot_intro Mist.kit q25 3 (Real.log q4) 49 rfl rfl
                have q27 := Tropic.spot_intro Mist.kit q25 2 (Real.log r) 49 rfl rfl
                have q28 := Tropic.Lin.rscale _ _ _ _ q26 _ _ q27 _ _ (Mist.Rule.log_pow r 2)
                have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 4 q8 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 5 q7 49 rfl rfl) _ _ q26 (Tropic.Op.subRow Mist.kit (Real.log q4) q7)
                have q30 := Tropic.Lin.rzNeg Mist.kit q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 4)) (Tropic.Pack.spot (Nat.pow 49 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 3)))) q29
                have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ q30
                have q32 := Tropic.spot_intro Mist.kit q25 0 (Tropic.Op.sub Mist.kit (Real.log r) q3) 49 rfl rfl
                have q33 := Tropic.Lin.radd _ _ _ _ q32 _ _ (Tropic.spot_intro Mist.kit q25 1 q3 49 rfl rfl) _ _ q27 (Tropic.Op.subRow Mist.kit (Real.log r) q3)
                have q34 := Tropic.spot_intro Mist.kit q25 6 (Real.log q9) 49 rfl rfl
                have q35 := Tropic.Lin.radd _ _ _ _ q27 _ _ q34 _ _ (Tropic.spot_intro Mist.kit q25 7 q10 49 rfl rfl) rfl
                have q36 := Tropic.Lin.radd Mist.kit q25 q13 (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.spot_intro Mist.kit q25 8 q13 49 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 49 9)) (Tropic.spot_intro Mist.kit q25 9 q12 49 rfl rfl) q10
                  (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.spot_intro Mist.kit q25 7 q10 49 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q12)
                have q37 := Tropic.spot_intro Mist.kit q25 11 (Real.log ρ) 49 rfl rfl
                have q38 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q25 10 _ 49 rfl rfl) _ _ q37 _ _ (Tropic.spot_intro Mist.kit q25 9 q12 49 rfl rfl) (Tropic.Op.subRow Mist.kit q12 (Real.log ρ))
                have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q35) _ (Tropic.Lin.rzPlus _ _ _ q36 _ q38)
                have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q33 _ q31) _ q39
                have q41 := Tropic.Lin.radd _ _ _ _ q34 _ _ (Tropic.spot_intro Mist.kit q25 5 q7 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 12 q14 49 rfl rfl) rfl
                have q42 := Tropic.Lin.radd Mist.kit q25 q17 (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.spot_intro Mist.kit q25 13 q17 49 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 49 14)) (Tropic.spot_intro Mist.kit q25 14 q16 49 rfl rfl) q14
                  (Tropic.Pack.spot (Nat.pow 49 12)) (Tropic.spot_intro Mist.kit q25 12 q14 49 rfl rfl) (Tropic.Op.subRow Mist.kit q14 q16)
                have q43 := Tropic.Lin.rzNeg Mist.kit q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12)))) q42
                have q44 := Tropic.spot_intro Mist.kit q25 15 (Tropic.Op.sub Mist.kit q19 q16) 49 rfl rfl
                have q45 := Tropic.Lin.radd _ _ _ _ q44 _ _ (Tropic.spot_intro Mist.kit q25 14 q16 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 16 q19 49 rfl rfl) (Tropic.Op.subRow Mist.kit q19 q16)
                have q46 := Tropic.Lin.rzPlus Mist.kit q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12)))) q41 (Tropic.Pack.plus
                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12))))) (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16))))) (Tropic.Lin.rzPlus _ _ _ q43 _ q45)
                have q47 := Tropic.spot_intro Mist.kit q25 17 (Real.log q20) 49 rfl rfl
                have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 16 q19 49 rfl rfl) _ _ q47 _ _ (Tropic.spot_intro Mist.kit q25 19 q21 49 rfl rfl) rfl
                have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 17 _ 49 rfl rfl) _ _ q37 _ _ (@Tropic.spot_intro _ q25 18 _ 49 rfl rfl) (@Mist.Rule.log_inv ρ))) _ q48
                have q50 := Tropic.Lin.radd Mist.kit q25 q24 (Tropic.Pack.spot (Nat.pow 49 20)) (Tropic.spot_intro Mist.kit q25 20 q24 49 rfl rfl) q23 (Tropic.Pack.spot (Nat.pow 49 21)) (Tropic.spot_intro Mist.kit q25 21 q23 49 rfl rfl) q21
                  (Tropic.Pack.spot (Nat.pow 49 19)) (Tropic.spot_intro Mist.kit q25 19 q21 49 rfl rfl) (Tropic.Op.subRow Mist.kit q21 q23)
                have q51 := Tropic.Lin.rzNeg Mist.kit q25 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20)) (Tropic.Pack.spot (Nat.pow 49 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19)))) q50
                have q52 := Tropic.spot_intro Mist.kit q25 22 (Tropic.Op.sub Mist.kit q3 q23) 49 rfl rfl
                have q53 := Tropic.Lin.radd _ _ _ _ q52 _ _ (Tropic.spot_intro Mist.kit q25 21 q23 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q25 1 q3 49 rfl rfl) (Tropic.Op.subRow Mist.kit q3 q23)
                have q54 := Tropic.Lin.rzPlus _ _ _ q49 _ (Tropic.Lin.rzPlus _ _ _ q51 _ q53)
                have q55 := Tropic.Lin.rzPlus _ _ _ q40 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q54)
                have q56 := Tropic.spot_intro Mist.kit q25 18 (Tropic.Step.zero Mist.kit) 49 rfl rfl
                have q57 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                have q58 := Tropic.Lin.ofGood Mist.kit q25 true q8 true (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 49 18)) q56 q57
                have q59 := Tropic.Lin.plus Mist.kit q25 true q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.spot (Nat.pow 49 1)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                  (Nat.pow 49 2)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 4)) (Tropic.Pack.spot (Nat.pow 49 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 3))))))) (Tropic.Pack.plus
                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.spot (Nat.pow 49 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot (Nat.pow 49 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 10))
                  (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot
                  (Nat.pow 49 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 14)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16))))))
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18)))))
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 16)) (Tropic.Pack.spot (Nat.pow 49 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20)) (Tropic.Pack.spot (Nat.pow 49 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 22))
                  (Tropic.Pack.spot (Nat.pow 49 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 1)))))))) (Tropic.Lin.ofZero _ _ true q8 _ q55) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18))) q58
                have q63 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
                have q64 := @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q63 (pos h)
                have q68 := fun (q66 : Tropic.Good Mist.kit false false r) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q63 (pos h) (Tropic.Step.of_zero Mist.kit r true q66)
                have q72 := Tropic.Step.inv_good Mist.kit ρ q20 rfl true false
                have q74 := Tropic.Step.inv_good Mist.kit ρ q20 rfl true true
                have q90 := fun (q88 : ¬Tropic.Good Mist.kit true false r) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q63 (pos h) (Tropic.Step.sign_cover _ _ q88)
                have q92 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q9
                have q93 := @Iff.mp (1 ≤ q9) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q9)) q92 (Slack.one_le (AV.slack X) w)
                have q95 := fun (q91 : ¬Tropic.Good Mist.kit true false q9) => have q94 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q9 true q93 (Tropic.Step.sign_cover _ _ q91) :); (Tropic.Step.pos_one _ q94 :)
                have q96 := Tropic.Step.prod_sign _ _ _ q11 rfl _ _ (Classical.byContradiction q90) (Classical.byContradiction q95)
                have q100 := Tropic.spot_intro Mist.kit q25 10 (Tropic.Op.sub Mist.kit q12 (Real.log ρ)) 49 rfl rfl
                have q122 := Tropic.Step.inv_good Mist.kit ρ q20 rfl false false
                let q139 := Tropic.Op.sub Mist.kit q4 q6
                have q141 := fun (q138 : Tropic.Good Mist.kit true true q139) => have q140 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q139) (Tropic.Op.leSub Mist.kit q4 q6) q138 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q6 q4) hy q140 :)
                have q150 := fun (q1 : ¬q2 < r) => have q61 := (fun (q60 : ¬Tropic.Op.le Mist.kit r q2) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q2 r) q60) :); have q62 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                  (Tropic.Op.sub Mist.kit r q2)) (Tropic.Op.leSub Mist.kit r q2) (Classical.byContradiction q61) :); have q65 := (Tropic.Lin.ofGood Mist.kit q25 true q8 true (Tropic.Op.sub Mist.kit (Real.log r) q3) (Tropic.Pack.spot
                  (Nat.pow 49 0)) q32 (Mist.Rule.bridge_lr r q2 false q62 q64) :); have q78 := (fun (q73 : ¬Tropic.Good Mist.kit true false ρ) => have q75 := (Tropic.Step.prod_sign Mist.kit q18 q20 q22
                  (Tropic.Op.divRow Mist.kit q18 ρ) false true (PV.chord_nonneg X.toPV w q5 x) (Iff.mpr q74 (Tropic.Step.sign_cover _ _ q73)) :); have q76 := (Mist.Rule.bridge_nn q2 q22 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q22)
                  (@AV.Params.Disc.add_antilip_zero X p w z ρ hd qi1 qi2 x hz)) q75 :); (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q63 (pos h) (Mist.Rule.bridge_nn r q2 true q62 q76) :) :); have q82 := (fun
                  (q69 : Tropic.Good Mist.kit false false q9) => have q70 := (Tropic.Step.of_zero _ _ true (Tropic.Step.prod_left Mist.kit q9 q6 q15 rfl q69) :); have q71 := (Mist.Rule.bridge_nn q18 q15 true (@Iff.mp _ _
                  (@Tropic.Op.leSub _ q18 q15) (@And.right _ _ d)) q70 :); have q79 := (Tropic.Step.prod_sign Mist.kit q18 q20 q22 (Tropic.Op.divRow Mist.kit q18 ρ) true false q71 (Iff.mpr q72 (Classical.byContradiction q78)) :);
                  have q80 := (Mist.Rule.bridge_nn q2 q22 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q22) (@AV.Params.Disc.add_antilip_zero X p w z ρ hd qi1 qi2 x hz)) q79 :); (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q63 (pos h)
                  (Mist.Rule.bridge_nn r q2 true q62 q80) :) :); have q83 := (Tropic.Step.prod_nz Mist.kit r q9 q11 rfl q68 q82 :); have q84 := (Tropic.Step.of_zero Mist.kit q13 true (Mist.Rule.log_mul _ _ _ rfl q83) :);
                  have q85 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro Mist.kit q25 8 q13 49 rfl rfl) q84 :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))) q65 (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 49 8))) q85 :); have q98 := (fun (q87 : Tropic.Good Mist.kit true true q11) => Tropic.Step.prod_nz Mist.kit r q9 q11 (@Eq.refl ℝ q11) q68 q82 (Tropic.Step.sign_zero _ _ q96 q87) :);
                  have q99 := (Mist.Rule.bridge_lr q11 ρ false (@Iff.mp _ _ (@Tropic.Op.leSub _ q11 ρ) le) q98 :); have q106 := (fun (q101 : Tropic.Good Mist.kit false false q15) => have q102 := (Mist.Rule.bridge_nn q18 q15 true
                  (@Iff.mp _ _ (@Tropic.Op.leSub _ q18 q15) (@And.right _ _ d)) (Tropic.Step.of_zero _ _ true q101) :); have q103 := (Tropic.Step.prod_sign Mist.kit q18 q20 q22 (Tropic.Op.divRow Mist.kit q18 ρ) true false q102 (Iff.mpr q72
                  (Classical.byContradiction q78)) :); have q104 := (Mist.Rule.bridge_nn q2 q22 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q22) (@AV.Params.Disc.add_antilip_zero X p w z ρ hd qi1 qi2 x hz)) q103 :); (@Iff.mp (0 < r)
                  (¬Tropic.Good Mist.kit true true r) q63 (pos h) (Mist.Rule.bridge_nn r q2 true q62 q104) :) :); have q107 := (Tropic.Step.of_zero Mist.kit q17 false (Mist.Rule.log_mul _ _ _ rfl q106) :);
                  have q108 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro Mist.kit q25 13 q17 49 rfl rfl) q107 :); have q109 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10)))
                  (Tropic.Lin.ofGood _ _ true q8 true _ _ q100 q99) (Tropic.Pack.spot (Nat.pow 49 13)) q108 :); have q114 := (fun (q110 : Tropic.Good Mist.kit true true q18) => have q111 := (Tropic.Step.prod_sign _ _ _ q22
                  (Tropic.Op.divRow Mist.kit q18 ρ) _ _ q110 (Iff.mpr q72 (Classical.byContradiction q78)) :); have q112 := (Mist.Rule.bridge_nn q2 q22 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q22)
                  (@AV.Params.Disc.add_antilip_zero X p w z ρ hd qi1 qi2 x hz)) q111 :); (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q63 (pos h) (Mist.Rule.bridge_nn r q2 true q62 q112) :) :);
                  have q115 := (Mist.Rule.bridge_lr q18 q15 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q18 q15) (@And.right _ _ d)) q114 :); have q120 := (fun (q116 : Tropic.Good Mist.kit false false q18) =>
                  have q117 := (Tropic.Step.prod_sign _ _ _ q22 (Tropic.Op.divRow Mist.kit q18 ρ) _ _ (Tropic.Step.of_zero Mist.kit q18 true q116) (Iff.mpr q72 (Classical.byContradiction q78)) :);
                  have q118 := (Mist.Rule.bridge_nn q2 q22 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q22) (@AV.Params.Disc.add_antilip_zero X p w z ρ hd qi1 qi2 x hz)) q117 :); (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q63 (pos h)
                  (Mist.Rule.bridge_nn r q2 true q62 q118) :) :); have q127 := (fun (q121 : Tropic.Good Mist.kit false false q20) => have q123 := (Tropic.Step.of_zero Mist.kit ρ true (Iff.mp q122 q121) :);
                  have q124 := (Tropic.Step.prod_sign Mist.kit q18 q20 q22 (Tropic.Op.divRow Mist.kit q18 ρ) false true (PV.chord_nonneg X.toPV w q5 x) (Iff.mpr q74 q123) :); have q125 := (Mist.Rule.bridge_nn q2 q22 true (@Iff.mp _ _
                  (@Tropic.Op.leSub _ q2 q22) (@AV.Params.Disc.add_antilip_zero X p w z ρ hd qi1 qi2 x hz)) q124 :); (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q63 (pos h) (Mist.Rule.bridge_nn r q2 true q62 q125) :) :);
                  have q128 := (Tropic.Step.prod_nz Mist.kit q18 q20 q22 (Tropic.Op.divRow Mist.kit q18 ρ) q120 q127 :); have q129 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q18 ρ) q128 :);
                  have q130 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro Mist.kit q25 20 q24 49 rfl rfl) (Tropic.Step.of_zero Mist.kit q24 false q129) :); have q133 := (fun (q131 : Tropic.Good Mist.kit true true q2) => @Iff.mp
                  (0 < r) (¬Tropic.Good Mist.kit true true r) q63 (pos h) (Mist.Rule.bridge_nn r q2 true q62 q131) :); have q134 := (Mist.Rule.bridge_lr q2 q22 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q22)
                  (@AV.Params.Disc.add_antilip_zero X p w z ρ hd qi1 qi2 x hz)) q133 :); have q135 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 49 20)) q130 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 22)))
                  (Tropic.Lin.ofGood _ _ true q8 true _ _ q52 q134) :); have q136 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15))) (Tropic.Lin.ofGood _ _ true q8 true _ _ q44 q115) _ q135 :);
                  have q137 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q59 _ q86) _ (Tropic.Lin.plus _ _ _ _ _ q109 _ q136) :); have q148 := (fun (q142 : Tropic.Good Mist.kit true true q6) =>
                  have q143 := (Tropic.Step.prod_sign _ _ _ q15 rfl _ _ (Classical.byContradiction q95) q142 :); have q144 := (Mist.Rule.bridge_nn q18 q15 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q18 q15) (@And.right _ _ d)) q143 :);
                  have q145 := (Tropic.Step.prod_sign Mist.kit q18 q20 q22 (Tropic.Op.divRow Mist.kit q18 ρ) true false q144 (Iff.mpr q72 (Classical.byContradiction q78)) :); have q146 := (Mist.Rule.bridge_nn q2 q22 true (@Iff.mp _ _
                  (@Tropic.Op.leSub _ q2 q22) (@AV.Params.Disc.add_antilip_zero X p w z ρ hd qi1 qi2 x hz)) q145 :); (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q63 (pos h) (Mist.Rule.bridge_nn r q2 true q62 q146) :) :);
                  (Tropic.Lin.finish Mist.kit q25 true q8 true (Tropic.Pack.spot (Nat.pow 49 4)) (@Tropic.spot_intro _ _ 4 _ 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 2)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 49 4)) (Tropic.Pack.spot (Nat.pow 49 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 3))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                     (Nat.pow 49 2)) (Tropic.Pack.spot (Nat.pow 49 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.spot
                     (Nat.pow 49 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 10)) (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 49 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 6)) (Tropic.Pack.spot (Nat.pow 49 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12))))
                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 13)) (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 12))))) (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 15)) (Tropic.Pack.spot (Nat.pow 49 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 17)) (Tropic.Pack.spot (Nat.pow 49 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 16))
                     (Tropic.Pack.spot (Nat.pow 49 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 20)) (Tropic.Pack.spot
                     (Nat.pow 49 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 22)) (Tropic.Pack.spot (Nat.pow 49 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                     (Nat.pow 49 1)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 18)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8)))))
                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10))) (Tropic.Pack.spot (Nat.pow 49 13))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 15))) (Tropic.Pack.plus
                     (Tropic.Pack.spot (Nat.pow 49 20)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 22))))))) q137 0 (@Tropic.checked _ q25 _ 49 rfl rfl) (Mist.Rule.bridge_s q4 q6 false q141 q148) :)
                exact Classical.byContradiction q150), rfl⟩

end Chart

section
variable {x : X} {i : X.ι} (n : ℕ)

/-- Conversion to an affine frame. -/
private def aff (X : AV) (n : ℕ) (i : X.ι) (y : X) :=
  X.normer n y ^ 1 / X.coord y i ^ (n^2 * 1)

variable [MetricKit] [X.Standard] [X.Algebraic]

private lemma aff_norm (hi : X.Peak w x i) :
    w.v (aff X n i x) * (X.weight w x * X.size w x)^(n^2) = X.meter n 1 w x := by
  rw [aff, pow_one, mul_one, AV.meter, pow_one, map_div₀, map_pow, hi.eq, mul_pow]
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := DFunLike.coe (World.v w) (AV.normer X (Nat.cast n) x)
   let q3 := PV.size X.toPV w x
   let q4 := n ^ 2
   let q5 := q3 ^ q4
   let q6 := AV.weight X w x
   let q7 := q6 ^ q4
   let q8 := AV.weight X w (n • x)
   let q9 : ℝ := Tropic.Op.inv Mist.kit q5
   let q10 := Real.log q9
   let q11 := Real.log q5
   let q12 : ℝ := Tropic.Op.div Mist.kit q2 q5
   let q13 := Real.log q12
   let q14 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q10) q13
   let q15 := Real.log q7
   let q16 : ℝ := Tropic.Op.mul Mist.kit q7 q5
   let q17 := Real.log q16
   let q18 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q15 q11) q17
   let q19 : ℝ := Tropic.Op.mul Mist.kit q12 q16
   let q20 := Real.log q19
   let q21 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q13 q17) q20
   let q22 := Real.log q8
   let q23 : ℝ := Tropic.Op.sub Mist.kit q20 q22
   let q24 : ℝ := Tropic.Op.mul Mist.kit q2 q7
   let q25 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q15) (Real.log q24)
   let q26 : (Tropic.Basis Mist.kit) := { base := 39, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q10) fun h => q11) (Tropic.fork Mist.kit 2 (fun h =>
                                            Tropic.Step.zero Mist.kit) fun h => Real.log q2)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q2) q10) fun h => q14) (Tropic.fork Mist.kit 6
                                            (fun h => q13) (Tropic.fork Mist.kit 7 (fun h => q15) fun h => Tropic.Op.add Mist.kit q15 q11)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q18) fun h =>
     q17) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.add Mist.kit q13 q17) (Tropic.fork Mist.kit 12 (fun h => q21) fun h => q20))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => q23) fun h => q22) (Tropic.fork Mist.kit 16
     (fun h => Tropic.Op.add Mist.kit (Real.log q2) q15) (Tropic.fork Mist.kit 17 (fun h => q25) fun h => Real.log q24)))) }
   have q27 := Tropic.spot_intro Mist.kit q26 2 (Tropic.Step.zero Mist.kit) 39 rfl rfl
   have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q26 0 q10 39 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q26 1 q11 39 rfl rfl) _ _ q27 (Mist.Rule.log_inv q5)
   have q29 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 3 _ 39 rfl rfl) q10 _ (Tropic.spot_intro Mist.kit q26 0 q10 39 rfl rfl) _ _ (@Tropic.spot_intro _ q26 4 _ 39 rfl rfl) rfl)
   have q30 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q26 q15 _ (@Tropic.spot_intro _ q26 7 q15 39 rfl rfl) q11 _ (Tropic.spot_intro Mist.kit q26 1 q11 39 rfl rfl) _ _ (@Tropic.spot_intro _ q26 8 _ 39 rfl rfl) rfl)
   have q31 := Tropic.spot_intro Mist.kit q26 8 (Tropic.Op.add Mist.kit q15 q11) 39 rfl rfl
   have q32 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q15 q11) q17
   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q26 9 q18 39 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q26 10 q17 39 rfl rfl) _ _ q31 q32
   have q34 := Tropic.spot_intro Mist.kit q26 4 (Tropic.Op.add Mist.kit (Real.log q2) q10) 39 rfl rfl
   have q35 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q10) q13
   have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q26 5 q14 39 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q26 6 q13 39 rfl rfl) _ _ q34 q35
   have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q33)
   have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q28 _ q29) _ q37
   have q39 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q26 q13 _ (Tropic.spot_intro Mist.kit q26 6 q13 39 rfl rfl) q17 _ (Tropic.spot_intro Mist.kit q26 10 q17 39 rfl rfl) _ _ (@Tropic.spot_intro _ q26 11 _ 39 rfl rfl) rfl)
   have q40 := Tropic.Lin.radd Mist.kit q26 q23 (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.spot_intro Mist.kit q26 14 q23 39 rfl rfl) q22 (Tropic.Pack.spot (Nat.pow 39 15)) (Tropic.spot_intro Mist.kit q26 15 q22 39 rfl rfl) q20
     (Tropic.Pack.spot (Nat.pow 39 13)) (Tropic.spot_intro Mist.kit q26 13 q20 39 rfl rfl) (Tropic.Op.subRow Mist.kit q20 q22)
   have q41 := Tropic.spot_intro Mist.kit q26 11 (Tropic.Op.add Mist.kit q13 q17) 39 rfl rfl
   have q42 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q13 q17) q20
   have q43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q26 12 q21 39 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q26 13 q20 39 rfl rfl) _ _ q41 q42
   have q44 := Tropic.Lin.rzPlus _ _ _ q39 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q40)
   have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 q25 _ (@Tropic.spot_intro _ q26 17 q25 39 rfl rfl) _ _ (@Tropic.spot_intro _ q26 18 _ 39 rfl rfl) _ _ (@Tropic.spot_intro _ q26 16 _ 39 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.req _ q26 _ _ (@Tropic.spot_intro _ q26 18 _ 39 rfl rfl) q22 _ (Tropic.spot_intro Mist.kit q26 15 q22 39 rfl rfl) (@Mist.Rule.eq_log q24 q8 (@AV.weight_normer_nat qi1 X qi2 qi3 w n x)))
   have q46 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 3 _ 39 rfl rfl) q15 _ (@Tropic.spot_intro _ q26 7 q15 39 rfl rfl) _ _ (@Tropic.spot_intro _ q26 16 _ 39 rfl rfl) rfl) _ q45
   have q47 := Tropic.Lin.rzPlus _ _ _ q38 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q46)
   have q48 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q50 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q8
   have q51 := Mist.Rule.eq_sign _ _ true (@AV.weight_normer_nat qi1 _ qi2 qi3 w n x)
   have q55 := fun (q49 : Tropic.Good Mist.kit false false q2) => have q52 := (Tropic.Step.of_zero Mist.kit q24 true (Tropic.Step.prod_left Mist.kit q2 q7 q24 rfl q49) :); have q53 := (@Iff.mp (Tropic.Good Mist.kit true true q24)
     (Tropic.Good Mist.kit true true q8) q51 q52 :); (@Iff.mp (0 < q8) (¬Tropic.Good Mist.kit true true q8) q50 (@AV.weight_pos qi1 _ qi2 qi3 w (n • x)) q53 :)
   have q57 := Tropic.Step.inv_good Mist.kit q5 q9 rfl false false
   have q60 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q3
   have q61 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q3)) q60 (PV.one_le_size X.toPV w x)
   have q63 := fun (q56 : Tropic.Good Mist.kit false false q9) => have q58 := (Iff.mp (And.left (Mist.powFacts q3 q4)) (Iff.mp q57 q56) :); have q59 := (Tropic.Step.of_zero Mist.kit q3 true (And.left q58) :);
     have q62 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q3 true q61 q59 :); (Tropic.Step.pos_one _ q62 :)
   have q64 := Tropic.Step.prod_nz Mist.kit q2 q9 q12 (Tropic.Op.divRow Mist.kit q2 q5) q55 q63
   have q65 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q2 q5) q64
   have q66 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro Mist.kit q26 5 q14 39 rfl rfl) (Tropic.Step.of_zero Mist.kit q14 true q65)
   have q67 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q27 q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5))) q66
   have q68 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q23 _ q47) _ q67
   have q73 := fun (q69 : Tropic.Good Mist.kit false false q7) => have q70 := (Tropic.Step.prod_right Mist.kit q2 q7 q24 rfl q69 :); have q71 := (@Iff.mp (Tropic.Good Mist.kit true true q24) (Tropic.Good Mist.kit true true q8) q51
     (Tropic.Step.of_zero Mist.kit q24 true q70) :); (@Iff.mp (0 < q8) (¬Tropic.Good Mist.kit true true q8) q50 (@AV.weight_pos qi1 _ qi2 qi3 w (n • x)) q71 :)
   have q77 := fun (q74 : Tropic.Good Mist.kit false false q5) => have q75 := (And.left (@Iff.mp _ _ (And.left (Mist.powFacts q3 q4)) q74) :); have q76 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q3 true q61
     (Tropic.Step.of_zero Mist.kit q3 true q75) :); (Tropic.Step.pos_one _ q76 :)
   have q78 := Tropic.Step.prod_nz Mist.kit q7 q5 q16 rfl q73 q77
   have q79 := Tropic.Step.of_zero Mist.kit q18 true (Mist.Rule.log_mul _ _ _ rfl q78)
   have q80 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro Mist.kit q26 9 q18 39 rfl rfl) q79
   have q81 := Tropic.Step.prod_nz Mist.kit q12 q16 q19 (@Eq.refl ℝ q19) q64 q78
   have q82 := Tropic.Step.of_zero Mist.kit q21 true (Mist.Rule.log_mul _ _ _ rfl q81)
   have q83 := Tropic.Lin.ofGood Mist.kit q26 true q23 true q21 (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.spot_intro Mist.kit q26 12 q21 39 rfl rfl) q82
   have q87 := fun (q84 : Tropic.Good Mist.kit false false q24) => have q85 := (@Iff.mp (Tropic.Good Mist.kit true true q24) (Tropic.Good Mist.kit true true q8) q51 (Tropic.Step.of_zero Mist.kit q24 true q84) :);
     (@Iff.mp (0 < q8) (¬Tropic.Good Mist.kit true true q8) q50 (@AV.weight_pos qi1 _ qi2 qi3 w (n • x)) q85 :)
   have q88 := Tropic.Step.of_zero Mist.kit q25 false (Mist.Rule.log_mul _ _ _ rfl q87)
   have q89 := Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro Mist.kit q26 17 q25 39 rfl rfl) q88
   have q90 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))) q83 (Tropic.Pack.spot (Nat.pow 39 17)) q89
   have q91 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) q80 _ q90
   let q93 : ℝ := Tropic.Op.sub Mist.kit q19 q8
   have q96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q26 _ q36) _ (@Tropic.Lin.rzPlus _ q26 _ (@Tropic.Lin.radd _ q26 q15 _ (@Tropic.spot_intro _ q26 7 q15 39 rfl rfl) q11 _
     (Tropic.spot_intro Mist.kit q26 1 q11 39 rfl rfl) _ _ q31 rfl) _ (@Tropic.Lin.rzNeg _ q26 _ q33))
   have q97 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q26 _ (@Tropic.Lin.rzNeg _ q26 _ q28) _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 3 _ 39 rfl rfl) q10 _
     (Tropic.spot_intro Mist.kit q26 0 q10 39 rfl rfl) _ _ q34 rfl)) _ q96
   have q98 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q26 q25 _ (Tropic.spot_intro Mist.kit q26 17 q25 39 rfl rfl) _ _ (@Tropic.spot_intro _ q26 18 _ 39 rfl rfl) _ _ (@Tropic.spot_intro _ q26 16 _ 39 rfl rfl)
     (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.req _ q26 _ _ (@Tropic.spot_intro _ q26 18 _ 39 rfl rfl) q22 _ (Tropic.spot_intro Mist.kit q26 15 q22 39 rfl rfl) (@Mist.Rule.eq_log q24 q8
     (@AV.weight_normer_nat qi1 _ qi2 qi3 w n x))))
   have q99 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 3 _ 39 rfl rfl) q15 _ (@Tropic.spot_intro _ q26 7 q15 39 rfl rfl) _ _
     (@Tropic.spot_intro _ q26 16 _ 39 rfl rfl) rfl)) _ q98
   have q100 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q26 _ (@Tropic.Lin.radd _ q26 q13 _ (Tropic.spot_intro Mist.kit q26 6 q13 39 rfl rfl) q17 _ (Tropic.spot_intro Mist.kit q26 10 q17 39 rfl rfl) _ _ q41 rfl) _
     (@Tropic.Lin.rzPlus _ q26 _ (@Tropic.Lin.rzNeg _ q26 _ q43) _ (@Tropic.Lin.rzNeg _ q26 _ q40))) _ q99
   have q101 := Tropic.Lin.ofZero _ _ true q23 _ (Tropic.Lin.rzPlus _ _ _ q97 _ q100)
   have q102 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q103 := Tropic.Lin.ofGood Mist.kit q26 true q23 false q14 (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.spot_intro Mist.kit q26 5 q14 39 rfl rfl) (Tropic.Step.of_zero Mist.kit q14 false q65)
   have q104 := Tropic.Lin.plus Mist.kit q26 true q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q27 q102) (Tropic.Pack.spot (Nat.pow 39 5)) q103
   have q105 := Tropic.Step.of_zero Mist.kit q18 false (Mist.Rule.log_mul _ _ _ rfl q78)
   have q106 := Tropic.Lin.ofGood Mist.kit q26 true q23 false q18 (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.spot_intro Mist.kit q26 9 q18 39 rfl rfl) q105
   have q107 := Tropic.Step.of_zero Mist.kit q21 false (Mist.Rule.log_mul _ _ _ rfl q81)
   have q108 := Tropic.Lin.ofGood Mist.kit q26 true q23 false q21 (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.spot_intro Mist.kit q26 12 q21 39 rfl rfl) q107
   have q109 := Tropic.Step.of_zero Mist.kit q25 true (Mist.Rule.log_mul _ _ _ rfl q87)
   have q110 := Tropic.Lin.ofGood Mist.kit q26 true q23 true q25 (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.spot_intro Mist.kit q26 17 q25 39 rfl rfl) q109
   have q111 := Tropic.Lin.plus Mist.kit q26 true q23 (Tropic.Pack.spot (Nat.pow 39 12)) q108 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17))) q110
   have q112 := Tropic.Lin.plus Mist.kit q26 true q23 (Tropic.Pack.spot (Nat.pow 39 9)) q106 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 17)))) q111
   have q113 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q101 _ q104) _ q112
   have q115 := fun (q95 : ¬Tropic.Good Mist.kit true true q23) => Tropic.Lin.finish Mist.kit q26 true q23 true (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.spot_intro Mist.kit q26 14 q23 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot
     (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 8)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot
     (Nat.pow 39 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15))))))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2))) (Tropic.Pack.spot (Nat.pow 39 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 39 17)))))) q113 0 (@Tropic.checked _ q26 _ 39 rfl rfl) q95
   have q117 := fun (q94 : ¬Tropic.Good Mist.kit true true q93) => Mist.Rule.bridge_s _ _ false q94 (@Iff.mp _ _ q50 (@AV.weight_pos qi1 _ qi2 qi3 w (n • x))) (Classical.byContradiction q115)
   have q124 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q6
   have q126 := fun (q123 : ¬Tropic.Good Mist.kit true false q6) => @Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q124 (@AV.weight_pos qi1 _ qi2 qi3 w x) (Tropic.Step.sign_cover _ _ q123)
   have q127 := Tropic.Op.impApp _ _ (And.left (And.right (Mist.powFacts q6 q4))) (Classical.byContradiction q126)
   have q131 := fun (q122 : ¬Tropic.Good Mist.kit true false q2) => have q128 := (Tropic.Step.prod_sign Mist.kit q2 q7 q24 rfl true false (Tropic.Step.sign_cover _ _ q122) q127 :); have q129 := (@Iff.mp (Tropic.Good Mist.kit true true q24)
     (Tropic.Good Mist.kit true true q8) q51 q128 :); (@Iff.mp (0 < q8) (¬Tropic.Good Mist.kit true true q8) q50 (@AV.weight_pos qi1 _ qi2 qi3 w (n • x)) q129 :)
   have q132 := Tropic.Step.inv_good Mist.kit q5 q9 rfl true false
   have q135 := fun (q133 : ¬Tropic.Good Mist.kit true false q3) => have q134 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q3 true q61 (Tropic.Step.sign_cover _ _ q133) :); (Tropic.Step.pos_one _ q134 :)
   have q136 := Tropic.Op.impApp _ _ (@And.left _ _ (@And.right _ _ (Mist.powFacts q3 q4))) (Classical.byContradiction q135)
   have q137 := Tropic.Step.prod_sign _ _ _ q12 (Tropic.Op.divRow Mist.kit q2 q5) _ _ (Classical.byContradiction q131) (Iff.mpr q132 q136)
   have q138 := Tropic.Step.prod_sign Mist.kit q7 q5 q16 rfl false false q127 q136
   have q139 := Tropic.Step.prod_sign _ _ _ _ rfl false false q137 q138
   have q141 := fun (q121 : Tropic.Good Mist.kit true true q19) => Tropic.Step.prod_nz _ _ _ _ rfl q64 q78 (Tropic.Step.sign_zero _ _ q139 q121)
   have q143 := fun (q1 : (¬q2 / q5 * (q7 * q3 ^ q4) = q8 :)) => have q120 := (fun (q92 : Tropic.Good Mist.kit true false q93) => have q118 := (Tropic.Step.sign_zero _ _ q92 (Classical.byContradiction q117) :); have q119 := (@Iff.mpr _
     (Tropic.Good Mist.kit false false q93) (Tropic.Op.eqSub Mist.kit q19 q8) q118 :); (q1 q119 :) :);
     (Tropic.Lin.finish Mist.kit q26 true q23 false (Tropic.Pack.spot (Nat.pow 39 14)) (@Tropic.spot_intro _ _ 14 _ 39 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 0)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3))
        (Tropic.Pack.spot (Nat.pow 39 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 5)) (Tropic.Pack.spot (Nat.pow 39 6))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 39 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 7)) (Tropic.Pack.spot (Nat.pow 39 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 9)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 6)) (Tropic.Pack.spot (Nat.pow 39 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 39 12)) (Tropic.Pack.spot (Nat.pow 39 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 11)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 14)) (Tropic.Pack.spot (Nat.pow 39 15)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 3)) (Tropic.Pack.spot (Nat.pow 39 7))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 39 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 17)) (Tropic.Pack.spot (Nat.pow 39 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 16)))))
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 15)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 39 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 5)))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 39 12))) (Tropic.Pack.spot (Nat.pow 39 17))))) (Tropic.Lin.plus _ _ _ _ _ q68 _ q91) 0
        (@Tropic.checked _ q26 _ 39 rfl rfl) (Mist.Rule.bridge_sr q19 q8 false q120 q141) :)
   exact Classical.byContradiction q143)

private lemma aff_ne (hi : X.Peak w x i) : aff X n i x ≠ 0 := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := aff X n i x
   let q4 := AV.meter X n 1 w x
   have q5 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q4
   let q8 := (AV.weight X w x * PV.size X.toPV w x) ^ n ^ 2
   let q9 : ℝ := Tropic.Op.mul Mist.kit (DFunLike.coe (World.v w) q2) q8
   have q10 := Mist.Rule.eq_sign _ _ true (@aff_norm _ _ _ _ n qi1 qi2 qi3 hi)
   have q14 := fun (q7 : ¬Tropic.Good Mist.kit true false q8) => have q11 := (Tropic.Step.prod_sign Mist.kit (DFunLike.coe (World.v w) q2) q8 q9 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) (Tropic.Step.sign_cover _ _ q7) :);
     have q12 := (@Iff.mp (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q4) q10 q11 :); (@Iff.mp (0 < q4) (¬Tropic.Good Mist.kit true true q4) q5 (@AV.meter_pos _ qi2 qi1 qi3 n 1 w x) q12 :)
   have q18 := fun (q3 : q2 = 0) => have q6 := (Tropic.Step.of_zero Mist.kit (DFunLike.coe (World.v w) q2) true (@Iff.mpr _ _ (@And.right _ _ (@Mist.Abs.basic _ _ _ q2)) q3) :); have q15 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ q6
     (Classical.byContradiction q14) :); have q16 := (@Iff.mp (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q4) q10 q15 :);
     (@Iff.mp (0 < q4) (¬Tropic.Good Mist.kit true true q4) q5 (@AV.meter_pos _ qi2 qi1 qi3 n 1 w x) q16 :)
   have q19 := fun (q1 : ¬q2 ≠ 0) => q1 (Iff.mpr (Iff.refl (¬q2 = 0)) q18)
   exact Classical.byContradiction q19)

variable [Mist.Ultra w.v]

private lemma Chart.ratio (h : Chart p w r) (hi : X.Peak w x i)
    {z} (hz : w.sup z < r) :
    w.v (aff X n i (x + p.disc w z) / aff X n i x) * X.meter n 1 w x =
      X.meter n 1 w (x + p.disc w z) := by
  rw [← aff_norm n hi, ← aff_norm n (h.disc.add_peak hi hz),
    X.weight_const w (h.near x hz), map_div₀, ← mul_assoc, div_mul_cancel₀]
  exact (w.v.pos (aff_ne n hi)).ne'

end

private lemma direction (w : World) {ι : Type} [Finite ι] {z : ι → ℂ} (hz : z ≠ 0) :
    ∃ v t, w.sup v = 1 ∧ t ≠ (0 : ℂ) ∧ z = t • v := by
  obtain ⟨i, _⟩ := Function.ne_iff.mp hz
  have : Nonempty ι := ⟨i⟩
  obtain ⟨j, hj⟩ := w.exists_eq_sup z
  have h := w.sup_pos.mpr hz
  have ne := w.v.pos_iff.mp (hj.symm ▸ h)
  exact ⟨(z j)⁻¹ • z, z j, by (set_option backward.isDefEq.respectTransparency false in
                               rename_i qi1 _
                               let q2 := World.sup w ((z j)⁻¹ • z)
                               let q3 := Real.log q2
                               let q4 := Tropic.Step.one Mist.kit
                               let q5 := Tropic.Op.sub Mist.kit q3 (Real.log q4)
                               let q6 := DFunLike.coe (World.v w) (z j)
                               let q7 := World.sup w z
                               let q8 := DFunLike.coe (World.v w) (z j)⁻¹
                               let q9 := Tropic.Op.mul Mist.kit q8 q7
                               let q10 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q7)) (Real.log q9)
                               let q11 := Tropic.Op.inv Mist.kit q6
                               let q12 : (Tropic.Basis Mist.kit) := { base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => q3)
                                                                        (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Real.log q7))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log q8) (Tropic.fork Mist.kit 6
                                 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q7)) fun h => q10)) (Tropic.fork Mist.kit 8 (fun h => Real.log q9) (Tropic.fork Mist.kit 9 (fun h => Real.log q11) fun h =>
                                 Tropic.Step.zero Mist.kit))) }
                               have q13 := Tropic.spot_intro Mist.kit q12 3 (Real.log q6) 23 rfl rfl
                               have q14 := Tropic.spot_intro Mist.kit q12 4 (Real.log q7) 23 rfl rfl
                               have q15 := Tropic.Lin.req _ _ _ _ q13 _ _ q14 (Mist.Rule.eq_log _ _ hj)
                               have q16 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q12 _ _ (@Tropic.spot_intro _ q12 5 _ 23 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro _ q12 6 _ 23 rfl rfl) rfl)
                               have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                               have q18 := Tropic.spot_intro Mist.kit q12 1 (Real.log q4) 23 rfl rfl
                               have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 0 q5 23 rfl rfl) _ _ q18 _ _ (Tropic.spot_intro Mist.kit q12 2 q3 23 rfl rfl) (Tropic.Op.subRow Mist.kit q3 (Real.log q4))
                               have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q12 q10 _ (@Tropic.spot_intro _ q12 7 q10 23 rfl rfl) _ _ (@Tropic.spot_intro _ q12 8 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ q12 6 _ 23 rfl rfl)
                                 (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.req _ q12 q3 _ (Tropic.spot_intro Mist.kit q12 2 q3 23 rfl rfl) _ _ (@Tropic.spot_intro _ q12 8 _ 23 rfl rfl) (@Mist.Rule.eq_log q2 q9
                                 (@World.sup_smul w ι qi1 _ z)))
                               have q21 := Tropic.spot_intro Mist.kit q12 9 (Real.log q11) 23 rfl rfl
                               have q22 := Tropic.spot_intro Mist.kit q12 10 (Tropic.Step.zero Mist.kit) 23 rfl rfl
                               have q23 := Tropic.Lin.radd _ _ _ _ q21 _ _ q13 _ _ q22 (Mist.Rule.log_inv q6)
                               have q24 := Tropic.spot_intro Mist.kit q12 5 (Real.log q8) 23 rfl rfl
                               have q25 := @Mist.Abs.inv ℂ Complex.instField (World.v w) (z j)
                               have q26 := Tropic.Lin.req _ _ _ _ q24 _ _ q21 (Mist.Rule.eq_log _ _ q25)
                               have q27 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q26)
                               have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q17) _ q27
                               have q29 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                               have q30 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q28) (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q22 q29)
                               have q31 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
                               have q33 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q7
                               have q34 := Tropic.Step.inv_good Mist.kit q6 q11 rfl true true
                               have q38 := fun (q32 : Tropic.Good Mist.kit false false q8) => have q35 := (@Iff.mp (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q11) (Mist.Rule.eq_sign _ _ true q25)
                                 (Tropic.Step.of_zero Mist.kit q8 true q32) :); have q36 := (@Iff.mp (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q7) (Mist.Rule.eq_sign _ _ true hj) (Iff.mp q34 q35) :);
                                 (@Iff.mp (0 < q7) (¬Tropic.Good Mist.kit true true q7) q33 h q36 :)
                               have q41 := fun (q39 : Tropic.Good Mist.kit false false q7) => @Iff.mp (0 < q7) (¬Tropic.Good Mist.kit true true q7) q33 h (Tropic.Step.of_zero Mist.kit q7 true q39)
                               have q42 := Tropic.Step.prod_nz Mist.kit q8 q7 q9 rfl q38 q41
                               have q43 := Tropic.Step.of_zero Mist.kit q10 true (Mist.Rule.log_mul _ _ _ rfl q42)
                               have q44 := Tropic.Lin.ofGood _ _ _ q5 _ _ _ (Tropic.spot_intro Mist.kit q12 7 q10 23 rfl rfl) q43
                               have q45 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q18 q31) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) q44
                               let q47 := Tropic.Op.sub Mist.kit q2 q4
                               have q50 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q12 _ q19) _ (@Tropic.Lin.rzPlus _ q12 _ q15 _ (@Tropic.Lin.radd _ q12 _ _ q24 _ _ q14 _ _ (@Tropic.spot_intro _ q12 6 _ 23 rfl rfl) rfl))
                               have q51 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q12 q3 _ (Tropic.spot_intro Mist.kit q12 2 q3 23 rfl rfl) _ _ (@Tropic.spot_intro _ q12 8 _ 23 rfl rfl) (@Mist.Rule.eq_log q2 q9
                                 (@World.sup_smul w ι qi1 _ z)))
                               have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.radd _ q12 q10 _ (Tropic.spot_intro Mist.kit q12 7 q10 23 rfl rfl) _ _ (@Tropic.spot_intro _ q12 8 _ 23 rfl rfl) _ _
                                 (@Tropic.spot_intro _ q12 6 _ 23 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q51
                               have q53 := Tropic.Lin.rzPlus _ _ _ q52 _ (@Tropic.Lin.rzPlus _ q12 _ (@Tropic.Lin.rzNeg _ q12 _ q23) _ (@Tropic.Lin.rzNeg _ q12 _ q26))
                               have q54 := Tropic.Lin.ofZero _ _ true q5 _ (Tropic.Lin.rzPlus _ _ _ q50 _ q53)
                               have q55 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                               have q56 := Tropic.Lin.plus _ _ _ _ _ q54 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q22 q55)
                               have q57 := Tropic.Step.of_zero Mist.kit (Real.log q4) false Real.log_one
                               have q58 := Tropic.Step.of_zero Mist.kit q10 false (Mist.Rule.log_mul _ _ _ rfl q42)
                               have q59 := Tropic.Lin.ofGood Mist.kit q12 true q5 false q10 (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.spot_intro Mist.kit q12 7 q10 23 rfl rfl) q58
                               have q60 := Tropic.Lin.plus Mist.kit q12 true q5 (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q18 q57) (Tropic.Pack.spot (Nat.pow 23 7)) q59
                               have q62 := fun (q49 : ¬Tropic.Good Mist.kit true true q5) => Tropic.Lin.finish Mist.kit q12 true q5 true (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.spot_intro Mist.kit q12 0 q5 23 rfl rfl) (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap
                                 (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                 (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                 (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot
                                 (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))))
                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q60) 0
                                 (@Tropic.checked _ q12 _ 23 rfl rfl) q49
                               have q64 := fun (q48 : ¬Tropic.Good Mist.kit true true q47) => Mist.Rule.bridge_s _ _ false q48 (Tropic.Step.pos_one Mist.kit) (Classical.byContradiction q62)
                               have q69 := Tropic.Step.inv_good Mist.kit q6 q11 rfl true false
                               have q70 := @Iff.mp (Tropic.Good Mist.kit true false q8) (Tropic.Good Mist.kit true false q11) (Mist.Rule.eq_sign _ _ false q25) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                               have q71 := @Iff.mp (Tropic.Good Mist.kit true false q6) (Tropic.Good Mist.kit true false q7) (Mist.Rule.eq_sign _ _ false hj) (Iff.mp q69 q70)
                               have q72 := Tropic.Step.prod_sign _ q8 _ q9 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q71
                               have q73 := Mist.Rule.eq_sign _ _ true (@World.sup_smul w _ qi1 ((z j)⁻¹) z)
                               have q76 := fun (q68 : Tropic.Good Mist.kit true true q2) => have q74 := (@Iff.mp (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q9) q73 q68 :);
                                 (Tropic.Step.prod_nz Mist.kit q8 q7 q9 (@Eq.refl ℝ q9) q38 q41 (Tropic.Step.sign_zero _ _ q72 q74) :)
                               have q78 := fun (q1 : ¬q2 = 1) => have q67 := (fun (q46 : Tropic.Good Mist.kit true false q47) => have q65 := (Tropic.Step.sign_zero _ _ q46 (Classical.byContradiction q64) :); have q66 := (@Iff.mpr (q2 = 1)
                                 (Tropic.Good Mist.kit false false q47) (Tropic.Op.eqSub Mist.kit q2 q4) q65 :); (q1 q66 :) :);
                                 (Tropic.Lin.finish Mist.kit q12 true q5 false (Tropic.Pack.spot (Nat.pow 23 0)) (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5))
                                    (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7))
                                    (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))
                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))) (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 1)))
                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q45) 0 (@Tropic.checked _ q12 _ 23 rfl rfl) (Mist.Rule.bridge_sr q2 q4 false q67 q76) :)
                               exact Classical.byContradiction q78), ne, (smul_inv_smul₀ ne _).symm⟩

open Mark

variable [NNData] {x : X} {i : X.ι} {n : ℕ}

/-- Jet in affine frame normalized at x. -/
private def series (X : AV) (n : ℕ) (x : X) (i : X.ι) (f : X → ℂ) :=
  (aff X n i x)⁻¹ • jet X x i (n^2 * 1) (X.geo n 1 f)

private def TestsSlope (X : AV) (n : ℕ) (x : X) (i : X.ι) (v : Fin X.g → ℂ)
    (L : (X → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ f ∈ X.sec n 1, L f = slope v (series X n x i f)

/-- Directional derivative, extended linearly from sections. -/
private def test (X : AV) (n : ℕ) (w : World) (x : X) : Set ((X → ℂ) →ₗ[ℂ] ℂ) :=
  {L | ∃ i v, X.Peak w x i ∧ w.sup v = 1 ∧ TestsSlope X n x i v L}

private lemma testsSlope (n : ℕ) (hi : X.Peak w x i) (v : Fin X.g → ℂ) :
    ∃ L, TestsSlope X n x i v L := by
  let geo : X.sec n 1 →ₗ[ℂ] X.forms (n^2 * 1) := (X.geoLM n 1).restrict fun _ => id
  let op := (slope v).comp ((aff X n i x)⁻¹ • ((jetLM hi.ne _).comp geo))
  obtain ⟨L, h⟩ := op.exists_extend
  exact ⟨L, fun f hf => LinearMap.congr_fun h ⟨f,hf⟩⟩

namespace Chart

variable [X.Standard] [X.Algebraic]

variable (h : Chart X.param w r)
include h

variable {f : X → ℂ}

private lemma hasSeries (hi : X.Peak w x i) (hf : f ∈ X.sec n 1) :
    w.HasSeries (fun _ => r)
      (fun z => let y := x + X.param.disc w z; (aff X n i y / aff X n i x) * f y)
      (series X n x i f) := by
  rw [series, ← jet_smul hi.ne _ (X.mem_sec.mp hf)]
  refine (jet_hasSeries_disc h.disc hi (Submodule.smul_mem _ _ (X.mem_sec.mp hf))).congr ?_
  intro z _
  simp only [localFn, Pi.smul_apply, smul_eq_mul, aff, AV.geo]
  ring

variable [MetricKit] [Mist.Ultra w.v] {B : ℝ}

private lemma gauss (hi : X.Peak w x i) (hf : f ∈ X.sec n 1)
    (hb : ∀ x, X.fee n 1 w f x ≤ B) :
    w.Gauss (fun _ => r) (series X n x i f) (B / X.meter n 1 w x) := by
  refine (h.hasSeries hi hf).gauss fun z hz => ?_
  rw [le_div_iff₀ (X.meter_pos ..), map_mul, mul_right_comm,
    h.ratio n hi (w.sup_lt h.pos hz), mul_comm]
  exact hb _

private lemma slope_bound (hi : X.Peak w x i) (hf : f ∈ X.sec n 1)
    (hB : 0 < B) (hb : ∀ x, X.fee n 1 w f x ≤ B) {v : Fin X.g → ℂ} (hv : w.sup v = 1) :
    w.v (slope v (series X n x i f)) * X.meter n 1 w x ≤ B / r := by
  have pos := X.meter_pos n 1 w x
  rw [slope_apply, ← le_div_iff₀ pos]
  have bound := div_nonneg (div_pos hB h.pos).le pos.le
  refine (w.v_sum _ _ bound (fun j _ => ?_)).trans (by (set_option backward.isDefEq.respectTransparency false in
                                                        rename_i qi1
                                                        let q2 := World.loss w (Nat.cast (Finset.card (α := Fin (AV.g X)) Finset.univ))
                                                        let q3 := AV.meter X n 1 w x
                                                        let q4 := Tropic.Op.div Mist.kit (Tropic.Op.div Mist.kit B r) q3
                                                        let q5 := Real.log q4
                                                        let q6 := Tropic.Op.add Mist.kit (Real.log q2) q5
                                                        let q7 := Tropic.Op.mul Mist.kit q2 q4
                                                        let q8 := Real.log q7
                                                        let q9 := Tropic.Op.sub Mist.kit q6 q8
                                                        let q10 := Tropic.Op.sub Mist.kit q8 q5
                                                        let q11 := Tropic.Step.one Mist.kit
                                                        let q12 : (Tropic.Basis Mist.kit) := { base := 15, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => q5) fun h => q6))
                                                                                                 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q9) fun h => q8) (Tropic.fork Mist.kit 5 (fun h => q10) fun h => Real.log q11)) }
                                                        have q13 := Tropic.spot_intro Mist.kit q12 0 (Real.log q2) 15 rfl rfl
                                                        have q14 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro Mist.kit q12 1 q5 15 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 2 q6 15 rfl rfl) (@Eq.refl ℝ q6)
                                                        have q15 := Tropic.Lin.radd Mist.kit q12 q9 (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.spot_intro Mist.kit q12 3 q9 15 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 15 4))
                                                          (Tropic.spot_intro Mist.kit q12 4 q8 15 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 15 2)) (Tropic.spot_intro Mist.kit q12 2 q6 15 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
                                                        have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q15
                                                        have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 5 q10 15 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 1 q5 15 rfl rfl) _ _
                                                          (Tropic.spot_intro Mist.kit q12 4 q8 15 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q5)
                                                        have q18 := Tropic.spot_intro Mist.kit q12 6 (Real.log q11) 15 rfl rfl
                                                        have q19 := @World.loss_ultra _ qi1 (Nat.cast (Finset.card (α := Fin (AV.g X)) Finset.univ))
                                                        have q20 := Tropic.Lin.req _ _ _ _ q13 _ _ q18 (Mist.Rule.eq_log _ q11 q19)
                                                        have q21 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q20)
                                                        have q24 := fun (q22 : Tropic.Good Mist.kit false false q2) => have q23 := (@Iff.mp (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q11)
                                                          (Mist.Rule.eq_sign _ q11 true q19) (Tropic.Step.of_zero Mist.kit q2 true q22) :); (Tropic.Step.pos_one _ q23 :)
                                                        have q30 := fun (q28 : ¬Tropic.Good Mist.kit true false q2) => have q29 := (@Iff.mp (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q11)
                                                          (Mist.Rule.eq_sign _ q11 true q19) (Tropic.Step.sign_cover _ _ q28) :); (Tropic.Step.pos_one _ q29 :)
                                                        have q32 := Tropic.Lin.ofZero _ _ true q10 _ (@Tropic.Lin.rzPlus _ q12 _ (@Tropic.Lin.rzPlus _ q12 _ q14 _ (@Tropic.Lin.rzNeg _ q12 _ q15)) _ (@Tropic.Lin.rzPlus _ q12 _
                                                          (@Tropic.Lin.rzNeg _ q12 _ q17) _ (@Tropic.Lin.rzNeg _ q12 _ q20)))
                                                        have q38 := Tropic.Step.of_zero Mist.kit (Real.log q11) true Real.log_one
                                                        have q48 := Tropic.Step.of_zero Mist.kit (Real.log q11) false Real.log_one
                                                        have q55 := fun (q1 : ¬q2 * (B / r / q3) ≤ B / r / q3) => have q27 := (fun (q26 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q4)) => q1 (@Iff.mpr _ _
                                                          (@Tropic.Op.leSub _ q7 q4) q26) :); have q41 := (fun (q31 : ¬Tropic.Good Mist.kit true true q4) => have q34 := (fun (q33 : Tropic.Good Mist.kit false false q4) => q31
                                                          (Tropic.Step.of_zero _ _ true q33) :); have q35 := (Tropic.Step.prod_nz Mist.kit q2 q4 q7 (@Eq.refl ℝ q7) q24 q34 :); have q36 := (Tropic.Step.of_zero Mist.kit q9 false
                                                          (Mist.Rule.log_mul _ _ _ rfl q35) :); have q37 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro Mist.kit q12 3 q9 15 rfl rfl) q36 :); have q39 := (Tropic.Lin.plus _ _ _ _
                                                          (Tropic.Pack.spot (Nat.pow 15 3)) q37 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q18 q38) :);
                                                          (Tropic.Lin.finish Mist.kit q12 true q10 true (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.spot_intro Mist.kit q12 5 q10 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))
                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))))
                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 15 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                          (Nat.pow 15 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q39) 0 (@Tropic.checked _ q12 _ 15 rfl rfl)
                                                          (Mist.Rule.bridge_s q7 q4 false q27 q31) :) :); have q42 := (Tropic.Step.prod_sign _ _ _ q7 rfl _ _ (Classical.byContradiction q30) (Classical.byContradiction q41) :);
                                                          have q44 := (fun (q25 : Tropic.Good Mist.kit false false q4) => Mist.Rule.bridge_pn q7 q4 false q27 (Tropic.Step.of_zero _ _ false q25) q42 :);
                                                          have q45 := (Tropic.Step.prod_nz Mist.kit q2 q4 q7 (@Eq.refl ℝ q7) q24 q44 :); have q46 := (Tropic.Step.of_zero Mist.kit q9 true (Mist.Rule.log_mul _ _ _ rfl q45) :);
                                                          have q47 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro Mist.kit q12 3 q9 15 rfl rfl) q46 :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 15 3))) q47 (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q18 q48) :); have q50 := (Tropic.Lin.plus _ _ _ _ _
                                                          (Tropic.Lin.ofZero _ _ true q10 _ q21) _ q49 :); have q53 := (fun (q51 : Tropic.Good Mist.kit true false q7) => Tropic.Step.prod_nz Mist.kit q2 q4 q7 (@Eq.refl ℝ q7) q24 q44
                                                          (Tropic.Step.sign_zero _ _ q51 q42) :); (Tropic.Lin.finish Mist.kit q12 true q10 false (Tropic.Pack.spot (Nat.pow 15 5)) (@Tropic.spot_intro _ _ 5 _ 15 rfl rfl) (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0))
                                                                                                     (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                     (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))))
                                                                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1)))
                                                                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.swap
                                                                                                     (Tropic.Pack.spot (Nat.pow 15 6)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Pack.spot
                                                                                                     (Nat.pow 15 6)))) q50 0 (@Tropic.checked _ q12 _ 15 rfl rfl) (Mist.Rule.bridge_sr q7 q4 true q27 q53) :)
                                                        exact Classical.byContradiction q55))
  have coeff := (h.gauss hi hf hb).coeff_uniform h.pos (Finsupp.single j 1)
  rw [Finsupp.degree_single, pow_one] at coeff
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ _ _ _ _
   let q2 := DFunLike.coe (MvPowerSeries.coeff (Finsupp.single j 1)) (series X n x i f)
   let q3 := DFunLike.coe (World.v w) (v j * q2)
   let q4 := AV.meter X n 1 w x
   let q6 := Tropic.Op.div Mist.kit B r
   let q7 := Tropic.Op.div Mist.kit q6 q4
   let q11 := Tropic.Op.inv Mist.kit q4
   have q12 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q4
   have q13 := Tropic.Step.inv_good Mist.kit q4 q11 rfl true true
   have q15 := fun (q10 : Tropic.Good Mist.kit false false q11) => @Iff.mp (0 < q4) (¬Tropic.Good Mist.kit true true q4) q12 pos (Iff.mp q13 (Tropic.Step.of_zero _ _ true q10))
   let q17 := Tropic.Op.div Mist.kit B q4
   let q18 := Tropic.Op.inv Mist.kit r
   have q19 := Tropic.Step.inv_good Mist.kit r q18 rfl true false
   have q21 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
   have q22 := Tropic.Step.inv_good Mist.kit r q18 rfl true true
   have q24 := fun (q20 : ¬Tropic.Good Mist.kit true false q18) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q21 (_root_.SAV.Trap.Chart.pos h) (Iff.mp q22 (Tropic.Step.sign_cover _ _ q20))
   let q25 := DFunLike.coe (World.v w) q2
   let q26 := Tropic.Op.mul Mist.kit q25 r
   have q27 := Tropic.Step.prod_sign _ q25 _ q26 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) (Iff.mp q19 (Classical.byContradiction q24))
   have q29 := fun (q16 : ¬Tropic.Good Mist.kit true false q17) => Mist.Rule.bridge_np q26 q17 true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ q17) coeff) q16 q27
   have q34 := fun (q32 : ¬Tropic.Good Mist.kit true false q11) => @Iff.mp (0 < q4) (¬Tropic.Good Mist.kit true true q4) q12 pos (@Iff.mp _ _ q13 (@Tropic.Step.sign_cover _ q11 q32))
   let q37 := DFunLike.coe (World.v w) (v j)
   let q38 := Tropic.Op.mul Mist.kit q37 q25
   let q39 := Tropic.Op.add Mist.kit (Real.log B) (Real.log q18)
   let q40 := Real.log q6
   let q41 := Tropic.Op.sub Mist.kit q39 q40
   let q42 := Real.log q11
   let q43 := Tropic.Op.add Mist.kit q40 q42
   let q44 := Real.log q7
   let q45 := Tropic.Op.sub Mist.kit q43 q44
   let q46 := Real.log q3
   let q47 := Tropic.Op.sub Mist.kit q46 q44
   let q48 := Real.log q25
   let q49 := Real.log q26
   let q50 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q48 (Real.log r)) q49
   let q51 := Tropic.Op.add Mist.kit (Real.log B) q42
   let q52 := Real.log q17
   let q53 := Tropic.Op.sub Mist.kit q51 q52
   let q54 := Real.log q37
   let q55 := World.sup w v
   let q56 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q54 q48) (Real.log q38)
   let q57 : (Tropic.Basis Mist.kit) := { base := 57, env := Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q18) (Tropic.fork Mist.kit 1 (fun h => Real.log r) fun h =>
                                            Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log B) fun h => q39) (Tropic.fork Mist.kit 5 (fun h => q41) fun h => q40))) (Tropic.fork Mist.kit 9
                                            (Tropic.fork Mist.kit 7 (fun h => q42) (Tropic.fork Mist.kit 8 (fun h => q43) fun h => q45)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q44) fun h => q47) (Tropic.fork Mist.kit 12
                                            (fun h => q46) fun h => q48)))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.add Mist.kit q48 (Real.log r)) (Tropic.fork Mist.kit 15 (fun h =>
     q50) fun h => q49)) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => q51) fun h => q53) (Tropic.fork Mist.kit 19 (fun h => q52) fun h => Tropic.Op.sub Mist.kit q49 q52))) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 21
     (fun h => Tropic.Op.sub Mist.kit q54 (Real.log q55)) (Tropic.fork Mist.kit 22 (fun h => Real.log q55) fun h => q54)) (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
     Tropic.Op.add Mist.kit q54 q48) (Tropic.fork Mist.kit 26 (fun h => q56) fun h => Real.log q38)))) }
   have q58 := Tropic.spot_intro Mist.kit q57 0 (Real.log q18) 57 rfl rfl
   have q59 := Tropic.spot_intro Mist.kit q57 1 (Real.log r) 57 rfl rfl
   have q60 := Tropic.spot_intro Mist.kit q57 2 (Tropic.Step.zero Mist.kit) 57 rfl rfl
   have q61 := Tropic.Lin.radd _ _ _ _ q58 _ _ q59 _ _ q60 (Mist.Rule.log_inv r)
   have q62 := Tropic.spot_intro Mist.kit q57 3 (Real.log B) 57 rfl rfl
   have q63 := Tropic.Lin.radd _ _ _ _ q62 _ _ q58 _ _ (Tropic.spot_intro Mist.kit q57 4 q39 57 rfl rfl) rfl
   have q64 := Tropic.Lin.rzPlus _ _ _ q61 _ (Tropic.Lin.rzNeg _ _ _ q63)
   have q65 := Tropic.Lin.radd Mist.kit q57 q41 (Tropic.Pack.spot (Nat.pow 57 5)) (Tropic.spot_intro Mist.kit q57 5 q41 57 rfl rfl) q40 (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.spot_intro Mist.kit q57 6 q40 57 rfl rfl) q39
     (Tropic.Pack.spot (Nat.pow 57 4)) (Tropic.spot_intro Mist.kit q57 4 q39 57 rfl rfl) (Tropic.Op.subRow Mist.kit q39 q40)
   have q66 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q57 6 q40 57 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q57 7 q42 57 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q57 8 q43 57 rfl rfl) rfl
   have q67 := Tropic.Lin.rzPlus _ _ _ q65 _ (Tropic.Lin.rzNeg _ _ _ q66)
   have q68 := Tropic.Lin.radd Mist.kit q57 q45 (Tropic.Pack.spot (Nat.pow 57 9)) (Tropic.spot_intro Mist.kit q57 9 q45 57 rfl rfl) q44 (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.spot_intro Mist.kit q57 10 q44 57 rfl rfl) q43
     (Tropic.Pack.spot (Nat.pow 57 8)) (Tropic.spot_intro Mist.kit q57 8 q43 57 rfl rfl) (Tropic.Op.subRow Mist.kit q43 q44)
   have q69 := Tropic.Lin.radd Mist.kit q57 q47 (Tropic.Pack.spot (Nat.pow 57 11)) (Tropic.spot_intro Mist.kit q57 11 q47 57 rfl rfl) q44 (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.spot_intro Mist.kit q57 10 q44 57 rfl rfl) q46
     (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.spot_intro Mist.kit q57 12 q46 57 rfl rfl) (Tropic.Op.subRow Mist.kit q46 q44)
   have q70 := Tropic.Lin.rzNeg Mist.kit q57 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 11)) (Tropic.Pack.spot (Nat.pow 57 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 12)))) q69
   have q71 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q57 q48 _ (@Tropic.spot_intro _ q57 13 q48 57 rfl rfl) _ _ q59 _ _ (@Tropic.spot_intro _ q57 14 _ 57 rfl rfl) rfl)
   have q72 := Tropic.spot_intro Mist.kit q57 14 (Tropic.Op.add Mist.kit q48 (Real.log r)) 57 rfl rfl
   have q73 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q48 (Real.log r)) q49
   have q74 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q57 15 q50 57 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q57 16 q49 57 rfl rfl) _ _ q72 q73
   have q75 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q68 _ q70) _ (Tropic.Lin.rzPlus _ _ _ q71 _ q74)
   have q76 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q64 _ q67) _ q75
   have q77 := Tropic.Lin.radd _ _ _ _ q62 _ _ (Tropic.spot_intro Mist.kit q57 7 q42 57 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q57 17 q51 57 rfl rfl) (@Eq.refl ℝ q51)
   have q78 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q57 18 q53 57 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q57 19 q52 57 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q57 17 q51 57 rfl rfl) (Tropic.Op.subRow Mist.kit q51 q52)
   have q79 := Tropic.Lin.rzPlus _ _ _ q77 _ (Tropic.Lin.rzNeg _ _ _ q78)
   have q80 := Tropic.spot_intro Mist.kit q57 20 (Tropic.Op.sub Mist.kit q49 q52) 57 rfl rfl
   have q81 := Tropic.Lin.radd _ _ _ _ q80 _ _ (Tropic.spot_intro Mist.kit q57 19 q52 57 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q57 16 q49 57 rfl rfl) (Tropic.Op.subRow Mist.kit q49 q52)
   have q82 := Tropic.spot_intro Mist.kit q57 22 (Real.log q55) 57 rfl rfl
   have q83 := Tropic.spot_intro Mist.kit q57 21 (Tropic.Op.sub Mist.kit q54 (Real.log q55)) 57 rfl rfl
   have q84 := Tropic.Lin.radd _ _ _ _ q83 _ _ q82 _ _ (Tropic.spot_intro Mist.kit q57 23 q54 57 rfl rfl) (Tropic.Op.subRow Mist.kit q54 (Real.log q55))
   have q85 := Tropic.Lin.rzPlus _ _ _ q79 _ (Tropic.Lin.rzPlus _ _ _ q81 _ q84)
   have q86 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q57 _ (@Tropic.Lin.req _ q57 _ _ q82 _ _ (@Tropic.spot_intro _ q57 24 _ 57 rfl rfl) (@Mist.Rule.eq_log q55 _ hv))) _ (@Tropic.Lin.radd _ q57 q54 _
     (Tropic.spot_intro Mist.kit q57 23 q54 57 rfl rfl) q48 _ (@Tropic.spot_intro _ q57 13 q48 57 rfl rfl) _ _ (@Tropic.spot_intro _ q57 25 _ 57 rfl rfl) rfl)
   have q87 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q57 q46 _ (Tropic.spot_intro Mist.kit q57 12 q46 57 rfl rfl) _ _ (@Tropic.spot_intro _ q57 27 _ 57 rfl rfl) (@Mist.Rule.eq_log q3 q38 (@Mist.Abs.mul _ _ _ _ q2)))
   have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q57 _ (@Tropic.Lin.radd _ q57 q56 _ (@Tropic.spot_intro _ q57 26 q56 57 rfl rfl) _ _ (@Tropic.spot_intro _ q57 27 _ 57 rfl rfl) _ _ (@Tropic.spot_intro _ q57 25 _ 57 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q87
   have q89 := Tropic.Lin.rzPlus _ _ _ q85 _ (Tropic.Lin.rzPlus _ _ _ q86 _ q88)
   have q90 := Tropic.Lin.ofZero _ _ true q47 _ (Tropic.Lin.rzPlus _ _ _ q76 _ q89)
   have q91 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q92 := Tropic.Lin.plus Mist.kit q57 true q47 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 0)) (Tropic.Pack.spot (Nat.pow 57 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 3)) (Tropic.Pack.spot (Nat.pow 57 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 4))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 5)) (Tropic.Pack.spot (Nat.pow 57 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.Pack.spot (Nat.pow 57 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 9))
     (Tropic.Pack.spot (Nat.pow 57 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 11)) (Tropic.Pack.spot (Nat.pow 57 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 57 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 13)) (Tropic.Pack.spot (Nat.pow 57 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 57 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 15)) (Tropic.Pack.spot (Nat.pow 57 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 3)) (Tropic.Pack.spot (Nat.pow 57 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 57 18)) (Tropic.Pack.spot (Nat.pow 57 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 20)) (Tropic.Pack.spot
     (Nat.pow 57 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 21)) (Tropic.Pack.spot (Nat.pow 57 22))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 57 23)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 24))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 57 23)) (Tropic.Pack.spot (Nat.pow 57 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 26))
     (Tropic.Pack.spot (Nat.pow 57 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 25))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 27))))))))) q90
     (Tropic.Pack.spot (Nat.pow 57 2)) (Tropic.Lin.ofGood _ _ _ q47 _ _ _ q60 q91)
   have q98 := Tropic.Step.inv_good Mist.kit r q18 rfl false false
   have q101 := fun (q97 : Tropic.Good Mist.kit false false r) => have q99 := (Iff.mp q22 (Tropic.Step.of_zero _ _ true (Iff.mpr q98 q97)) :); (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q21 (_root_.SAV.Trap.Chart.pos h) q99 :)
   have q108 := fun (q106 : Tropic.Good Mist.kit false false q18) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q21 (_root_.SAV.Trap.Chart.pos h) (Iff.mp q22 (Tropic.Step.of_zero _ _ true q106))
   have q131 := @Finite.of_fintype (Fin (AV.g X)) (Fin.fintype (AV.g X))
   have q132 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q37 q55)) (Tropic.Op.leSub Mist.kit q37 q55) (@World.le_sup w _ q131 v j)
   have q134 := Tropic.spot_intro Mist.kit q57 24 (Real.log (Tropic.Step.one Mist.kit)) 57 rfl rfl
   have q135 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
   have q136 := Tropic.Lin.ofGood Mist.kit q57 true q47 true (Real.log (Tropic.Step.one Mist.kit)) (Tropic.Pack.spot (Nat.pow 57 24)) q134 q135
   have q158 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (v j) q2
   have q168 := fun (q1 : ¬q3 ≤ B / r / q4) => have q8 := (fun (q5 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q7)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q3 q7) q5) :); have q157 := (fun
     (q36 : ¬Tropic.Good Mist.kit true true q38) => have q96 := (fun (q94 : Tropic.Good Mist.kit false false q25) => have q95 := (Tropic.Step.prod_sign _ q37 _ q38 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     (Tropic.Step.of_zero Mist.kit q25 true q94) :); (q36 q95 :) :); have q105 := (fun (q93 : Tropic.Good Mist.kit false false B) => have q102 := (Tropic.Step.prod_sign _ _ _ q17 (Tropic.Op.divRow Mist.kit B q4) _ _
     (Tropic.Step.of_zero Mist.kit B true q93) (Classical.byContradiction q34) :); have q103 := (Mist.Rule.bridge_nn q26 q17 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q26 q17) coeff) q102 :); (Tropic.Step.prod_nz Mist.kit q25 r q26
     (@Eq.refl ℝ q26) q96 q101 (Tropic.Step.sign_zero _ _ q27 q103) :) :); have q109 := (Tropic.Step.prod_nz Mist.kit B q18 q6 (Tropic.Op.divRow Mist.kit B r) q105 q108 :); have q110 := (Mist.Rule.log_mul _ _ _
     (Tropic.Op.divRow Mist.kit B r) q109 :); have q111 := (Tropic.Lin.ofGood _ _ _ q47 _ _ _ (Tropic.spot_intro Mist.kit q57 5 q41 57 rfl rfl) (Tropic.Step.of_zero Mist.kit q41 true q110) :); have q112 := (Tropic.Step.prod_nz _ _ _ _
     (Tropic.Op.divRow Mist.kit q6 q4) q109 q15 :); have q113 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q6 q4) q112 :); have q114 := (Tropic.Lin.ofGood Mist.kit q57 true q47 true q45 (Tropic.Pack.spot (Nat.pow 57 9))
     (Tropic.spot_intro Mist.kit q57 9 q45 57 rfl rfl) (Tropic.Step.of_zero Mist.kit q45 true q113) :); have q115 := (Tropic.Step.prod_nz Mist.kit q25 r q26 rfl q96 q101 :); have q116 := (Tropic.Step.of_zero Mist.kit q50 true
     (Mist.Rule.log_mul _ _ _ rfl q115) :); have q117 := (Tropic.Lin.ofGood Mist.kit q57 true q47 true q50 (Tropic.Pack.spot (Nat.pow 57 15)) (Tropic.spot_intro Mist.kit q57 15 q50 57 rfl rfl) q116 :); have q118 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 9))) q114 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 15))) q117 :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 5))) q111 _ q118 :);
     have q120 := (Tropic.Step.prod_nz Mist.kit B q11 q17 (Tropic.Op.divRow Mist.kit B q4) q105 q15 :); have q121 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit B q4) q120 :);
     have q122 := (Tropic.Lin.ofGood Mist.kit q57 true q47 false q53 (Tropic.Pack.spot (Nat.pow 57 18)) (Tropic.spot_intro Mist.kit q57 18 q53 57 rfl rfl) (Tropic.Step.of_zero Mist.kit q53 false q121) :); have q125 := (fun
     (q123 : Tropic.Good Mist.kit true true q26) => Tropic.Step.prod_nz Mist.kit q25 r q26 (@Eq.refl ℝ q26) q96 q101 (Tropic.Step.sign_zero _ _ q27 q123) :); have q126 := (Mist.Rule.bridge_lr q26 q17 false (@Iff.mp _ _
     (@Tropic.Op.leSub _ q26 q17) coeff) q125 :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 18)) q122 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 20))) (Tropic.Lin.ofGood _ _ true q47 true _ _ q80 q126) :);
     have q130 := (fun (q128 : Tropic.Good Mist.kit true true q37) => have q129 := (Tropic.Step.prod_sign _ _ q25 q38 rfl _ false q128 (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) :); (q36 q129 :) :);
     have q133 := (Tropic.Lin.ofGood _ _ true q47 true _ _ q83 (Mist.Rule.bridge_lr q37 q55 false q132 q130) :); have q139 := (fun (q137 : Tropic.Good Mist.kit false false q37) => have q138 := (Tropic.Step.prod_sign _ _ q25 q38 rfl _ false
     (Tropic.Step.of_zero Mist.kit q37 true q137) (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) :); (q36 q138 :) :); have q140 := (Tropic.Step.prod_nz Mist.kit q37 q25 q38 rfl q139 q96 :); have q141 := (Tropic.Step.of_zero Mist.kit q56 false
     (Mist.Rule.log_mul _ _ _ rfl q140) :); have q142 := (Tropic.Lin.ofGood Mist.kit q57 true q47 false q56 (Tropic.Pack.spot (Nat.pow 57 26)) (Tropic.spot_intro Mist.kit q57 26 q56 57 rfl rfl) q141 :);
     have q143 := (Tropic.Lin.plus Mist.kit q57 true q47 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 24))) q136 (Tropic.Pack.spot (Nat.pow 57 26)) q142 :); have q144 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 57 21))) q133 _ q143 :); have q145 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q92 _ q119) _ (Tropic.Lin.plus _ _ _ _ _ q127 _ q144) :); have q151 := (fun (q147 : ¬Tropic.Good Mist.kit true false B) =>
     have q148 := (Tropic.Step.prod_sign _ B _ q17 (Tropic.Op.divRow Mist.kit B q4) true _ (Tropic.Step.sign_cover _ _ q147) (Classical.byContradiction q34) :); have q149 := (Mist.Rule.bridge_nn q26 q17 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q26 q17) coeff) q148 :); (Tropic.Step.prod_nz Mist.kit q25 r q26 (@Eq.refl ℝ q26) q96 q101 (Tropic.Step.sign_zero _ _ q27 q149) :) :); have q152 := (Tropic.Step.prod_sign _ _ _ q6 (Tropic.Op.divRow Mist.kit B r) _ _
     (Classical.byContradiction q151) (Classical.byContradiction q24) :); have q153 := (Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.divRow Mist.kit q6 q4) false _ q152 (Classical.byContradiction q34) :); have q155 := (fun
     (q146 : Tropic.Good Mist.kit true true q7) => Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.divRow Mist.kit q6 q4) q109 q15 (Tropic.Step.sign_zero _ _ q153 q146) :); (Tropic.Lin.finish Mist.kit q57 true q47 true (Tropic.Pack.spot
     (Nat.pow 57 11)) (@Tropic.spot_intro _ _ 11 _ 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 57 0)) (Tropic.Pack.spot (Nat.pow 57 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 3)) (Tropic.Pack.spot
     (Nat.pow 57 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 5)) (Tropic.Pack.spot (Nat.pow 57 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 57 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 6)) (Tropic.Pack.spot (Nat.pow 57 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 9)) (Tropic.Pack.spot (Nat.pow 57 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 57 11)) (Tropic.Pack.spot (Nat.pow 57 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 12)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 13)) (Tropic.Pack.spot
     (Nat.pow 57 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 15)) (Tropic.Pack.spot (Nat.pow 57 16))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 57 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 3)) (Tropic.Pack.spot (Nat.pow 57 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 17))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 18)) (Tropic.Pack.spot (Nat.pow 57 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 57 20)) (Tropic.Pack.spot (Nat.pow 57 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 16)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 21)) (Tropic.Pack.spot (Nat.pow 57 22)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 23)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 24)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 23)) (Tropic.Pack.spot (Nat.pow 57 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 25))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 57 26)) (Tropic.Pack.spot (Nat.pow 57 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 25))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 57 27))))))))) (Tropic.Pack.spot (Nat.pow 57 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 57 15)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 57 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 24))) (Tropic.Pack.spot (Nat.pow 57 26)))))) q145 0 (@Tropic.checked _ q57 _ 57 rfl rfl) (Mist.Rule.bridge_s q3 q7 false q8 q155) :) :);
     have q159 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q38) (Mist.Rule.eq_sign _ _ true q158) (Classical.byContradiction q157) :); have q160 := (fun (q30 : Tropic.Good Mist.kit true false B) =>
     have q31 := (Tropic.Step.prod_sign _ _ _ q6 (Tropic.Op.divRow Mist.kit B r) _ _ q30 (Classical.byContradiction q24) :); have q35 := (Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.divRow Mist.kit q6 q4) false _ q31
     (Classical.byContradiction q34) :); (Mist.Rule.bridge_pn q3 q7 false q8 q35 q159 :) :); have q161 := (Tropic.Step.prod_sign _ B _ q17 (Tropic.Op.divRow Mist.kit B q4) true _ (Tropic.Step.sign_cover _ _ q160)
     (Classical.byContradiction q34) :); have q162 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q29) q161 :); have q164 := (fun (q9 : ¬Tropic.Good Mist.kit false false B) => Tropic.Step.prod_nz Mist.kit B q11 q17
     (Tropic.Op.divRow Mist.kit B q4) q9 q15 q162 :); have q165 := (Tropic.Step.prod_left Mist.kit B q18 q6 (Tropic.Op.divRow Mist.kit B r) (Classical.byContradiction q164) :); have q166 := (Tropic.Step.prod_left _ _ _ _
     (Tropic.Op.divRow Mist.kit q6 q4) q165 :); (Mist.Rule.bridge_pn q3 q7 false q8 (Tropic.Step.of_zero _ _ false q166) q159 :)
   exact Classical.byContradiction q168)

private lemma error (hi : X.Peak w x i) (hf : f ∈ X.sec n 1)
    (hb : ∀ x, X.fee n 1 w f x ≤ 1) {z} (hz : w.sup z < r) :
    let y := x + X.param.disc w z
    w.v (aff X n i y / aff X n i x * f y - f x - slope z (series X n x i f)) *
      X.meter n 1 w x ≤ (w.sup z / r)^2 := by
  have hs := h.hasSeries hi hf
  have const := hs.constantCoeff (fun _ => h.pos)
  simp only [h.disc.zero, add_zero, div_self (aff_ne n hi), one_mul] at const
  have coeff := (h.gauss hi hf hb).coeffBound (fun _ => h.pos)
  have err := (hs z (fun j => (w.le_sup z j).trans_lt hz)).ultra_linear_aux coeff
    (div_nonneg (w.sup_nonneg z) h.pos.le) (by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := World.sup w z
                                                let q3 := Tropic.Op.inv Mist.kit r
                                                let q4 := Tropic.Op.div Mist.kit q2 r
                                                let q5 := Real.log q4
                                                let q6 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5
                                                let q7 := Tropic.Step.one Mist.kit
                                                let q8 := Tropic.Op.sub Mist.kit q5 (Real.log q7)
                                                let q9 : (Tropic.Basis Mist.kit) := { base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) fun h => Real.log r)
                                                                                        (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit
                                                                                        (Real.log q2) (Real.log q3)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q6) fun h => q5) (Tropic.fork Mist.kit 7 (fun h => q8)
                                                  (Tropic.fork Mist.kit 8 (fun h => Real.log q7) fun h => Tropic.Op.sub Mist.kit (Real.log r) (Real.log q2)))) }
                                                have q10 := Tropic.spot_intro Mist.kit q9 0 (Real.log q3) 21 rfl rfl
                                                have q11 := Tropic.spot_intro Mist.kit q9 1 (Real.log r) 21 rfl rfl
                                                have q12 := Tropic.spot_intro Mist.kit q9 2 (Tropic.Step.zero Mist.kit) 21 rfl rfl
                                                have q13 := Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 (Mist.Rule.log_inv r)
                                                have q14 := Tropic.spot_intro Mist.kit q9 3 (Real.log q2) 21 rfl rfl
                                                have q15 := Tropic.Lin.radd _ _ _ _ q14 _ _ q10 _ _ (@Tropic.spot_intro _ q9 4 _ 21 rfl rfl) rfl
                                                have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q15
                                                have q17 := Tropic.spot_intro Mist.kit q9 8 (Real.log q7) 21 rfl rfl
                                                have q18 := Tropic.Lin.radd Mist.kit q9 q8 (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.spot_intro Mist.kit q9 7 q8 21 rfl rfl) (Real.log q7) (Tropic.Pack.spot (Nat.pow 21 8)) q17 q5
                                                  (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.spot_intro Mist.kit q9 6 q5 21 rfl rfl) (Tropic.Op.subRow Mist.kit q5 (Real.log q7))
                                                have q19 := Tropic.Lin.rzNeg Mist.kit q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 21 6)))) q18
                                                have q20 := Tropic.spot_intro Mist.kit q9 9 (Tropic.Op.sub Mist.kit (Real.log r) (Real.log q2)) 21 rfl rfl
                                                have q21 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log q2)
                                                have q22 := Tropic.Lin.rzNeg Mist.kit q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 21 1)))) (Tropic.Lin.radd _ _ _ _ q20 _ _ q14 _ _ q11 q21)
                                                have q23 := Tropic.spot_intro Mist.kit q9 4 (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) 21 rfl rfl
                                                have q24 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q3)) q5
                                                have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q9 5 q6 21 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q9 6 q5 21 rfl rfl) _ _ q23 q24
                                                have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ (Tropic.Lin.rzPlus _ _ _ q19 _ q22)
                                                have q27 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q26)
                                                have q28 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                                have q29 := Tropic.Lin.plus Mist.kit q9 true q8 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot
                                                  (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 0)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot
                                                  (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7))
                                                  (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9))
                                                  (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))))) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))
                                                  (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q12 q28)
                                                let q32 := Tropic.Op.sub Mist.kit q4 q7
                                                let q37 := Tropic.Op.sub Mist.kit r q2
                                                have q39 := fun (q36 : Tropic.Good Mist.kit true true q37) => have q38 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q37) (Tropic.Op.leSub Mist.kit r q2) q36 :);
                                                  (Iff.mp (Tropic.Op.ltNot Mist.kit q2 r) hz q38 :)
                                                have q40 := @Finite.of_fintype (Fin (AV.g X)) (Fin.fintype (AV.g X))
                                                have q43 := fun (q35 : ¬Tropic.Good Mist.kit true false q3) => have q41 := (Iff.mp (Tropic.Step.inv_good Mist.kit r q3 rfl true true) (Tropic.Step.sign_cover _ _ q35) :);
                                                  (Mist.Rule.bridge_pn r q2 false q39 (@World.sup_nonneg w _ q40 z) q41 :)
                                                have q50 := fun (q47 : Tropic.Good Mist.kit false false q3) => have q48 := (Iff.mp (Tropic.Step.inv_good Mist.kit r q3 rfl true true) (Tropic.Step.of_zero _ _ true q47) :);
                                                  (Mist.Rule.bridge_pn r q2 false q39 (@World.sup_nonneg w _ q40 z) q48 :)
                                                have q54 := Tropic.Step.of_zero Mist.kit (Real.log q7) false Real.log_one
                                                have q57 := fun (q55 : ¬Tropic.Good Mist.kit true false q37) => Iff.mp (Tropic.Op.ltNot Mist.kit q2 r) hz (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit r q2) (@Tropic.Step.sign_cover _ q37 q55))
                                                have q70 := fun (q1 : ¬q2 / r ≤ 1) => have q34 := (fun (q31 : ¬Tropic.Good Mist.kit true false q32) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q4 q7) (@Tropic.Step.sign_cover _ q32 q31)) :);
                                                  have q46 := (fun (q30 : Tropic.Good Mist.kit false false q2) => have q44 := (Tropic.Step.prod_sign _ _ _ q4 (Tropic.Op.divRow Mist.kit q2 r) _ _ (Tropic.Step.of_zero Mist.kit q2 true q30)
                                                  (Classical.byContradiction q43) :); (Mist.Rule.bridge_np q4 q7 false (Classical.byContradiction q34) (Tropic.Step.pos_one Mist.kit) q44 :) :);
                                                  have q51 := (Tropic.Step.prod_nz Mist.kit q2 q3 q4 (Tropic.Op.divRow Mist.kit q2 r) q46 q50 :); have q52 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q2 r) q51 :);
                                                  have q53 := (Tropic.Lin.ofGood Mist.kit q9 true q8 false q6 (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro Mist.kit q9 5 q6 21 rfl rfl) (Tropic.Step.of_zero Mist.kit q6 false q52) :);
                                                  have q61 := (fun (q58 : Tropic.Good Mist.kit true true q2) => have q59 := (Tropic.Step.prod_sign _ _ _ q4 (Tropic.Op.divRow Mist.kit q2 r) _ _ q58 (Classical.byContradiction q43) :);
                                                  (Mist.Rule.bridge_np q4 q7 false (Classical.byContradiction q34) (Tropic.Step.pos_one Mist.kit) q59 :) :); have q62 := (Mist.Rule.bridge_l r q2 false (Classical.byContradiction q57) q61 :);
                                                  have q63 := (Tropic.Lin.ofGood Mist.kit q9 true q8 false (Tropic.Op.sub Mist.kit (Real.log r) (Real.log q2)) (Tropic.Pack.spot (Nat.pow 21 9)) q20 q62 :);
                                                  have q64 := (Tropic.Lin.plus Mist.kit q9 true q8 (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q17 q54) (Tropic.Pack.spot (Nat.pow 21 9)) q63 :);
                                                  have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 5)) q53 _ q64 :); have q67 := (fun (q66 : Tropic.Good Mist.kit true true q32) => q1 (@Iff.mpr _ _
                                                  (@Tropic.Op.leSub _ q4 q7) q66) :); have q68 := (Mist.Rule.bridge_s q4 q7 false q67 (Tropic.Step.pos_one Mist.kit) :);
                                                  (Tropic.Lin.finish Mist.kit q9 true q8 true (Tropic.Pack.spot (Nat.pow 21 7)) (@Tropic.spot_intro _ _ 7 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))
                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 21 6))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 21 1)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8))
                                                     (Tropic.Pack.spot (Nat.pow 21 9))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q65) 0 (@Tropic.checked _ q9 _ 21 rfl rfl) q68 :)
                                                exact Classical.byContradiction q70))
    (fun j => by rw [div_mul_cancel₀ _ h.pos.ne']; exact w.le_sup z j)
  rw [const, ← sub_sub] at err
  intro y
  have pos := X.meter_pos n 1 w x
  rw [← le_div_iff₀ pos, slope_apply, div_eq_inv_mul _ (X.meter ..), ← one_div]
  simpa only [y, mul_comm] using err

private lemma step (c : X) (hi : X.Peak w x i)
    {v : Fin X.g → ℂ} (hv : w.sup v = 1) {L} (hL : TestsSlope X n x i v L)
    {t : ℂ} (ht : w.sup (t • v) < r) :
    ∃ a, Step w.v (X.meter n 1 w) (X.sec n 1) (centered X w c) r x L
      (x + X.param.disc w (t • v)) t a := by
  have size : w.sup (t • v) = w.v t := by (set_option backward.isDefEq.respectTransparency false in
                                           let q2 := World.sup w (t • v)
                                           let q3 := DFunLike.coe (World.v w) t
                                           let q4 := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
                                           let q5 := World.sup w v
                                           let q6 := Tropic.Op.mul Mist.kit q3 q5
                                           let q7 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) (Real.log q6)
                                           let q8 : (Tropic.Basis Mist.kit) := { base := 17, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                   Real.log q2) fun h => Real.log q5)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                             Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => Real.log q6)) }
                                           have q9 := Tropic.spot_intro Mist.kit q8 2 (Real.log q2) 17 rfl rfl
                                           have q10 := Tropic.spot_intro Mist.kit q8 7 (Real.log q6) 17 rfl rfl
                                           have q11 := @Finite.of_fintype (Fin (AV.g X)) (Fin.fintype (AV.g X))
                                           have q12 := Mist.Rule.eq_log _ _ (@World.sup_smul w _ q11 t v)
                                           have q13 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 7 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 17 rfl rfl)
                                             (@Tropic.Op.subRow _ _ _)) _ (Tropic.Lin.req _ _ _ _ q9 _ _ q10 q12)
                                           have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 1 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 17 rfl rfl) _ _
                                             (@Tropic.spot_intro _ _ 5 _ 17 rfl rfl) rfl)) _ q13
                                           have q15 := Tropic.spot_intro Mist.kit q8 1 (Real.log q3) 17 rfl rfl
                                           have q16 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
                                           have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q8 0 q4 17 rfl rfl) _ _ q15 _ _ q9 q16
                                           have q18 := Tropic.spot_intro Mist.kit q8 3 (Real.log q5) 17 rfl rfl
                                           have q19 := Tropic.spot_intro Mist.kit q8 4 (Real.log (Tropic.Step.one Mist.kit)) 17 rfl rfl
                                           have q20 := Tropic.Lin.req _ _ _ _ q18 _ _ q19 (Mist.Rule.eq_log _ (Tropic.Step.one Mist.kit) hv)
                                           have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q17 _ q20) _ q14
                                           have q22 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
                                           let q25 := Tropic.Op.sub Mist.kit q2 q3
                                           have q27 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q8 _ (@Tropic.Lin.radd _ q8 q7 _ (Tropic.spot_intro Mist.kit q8 6 q7 17 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro _ q8 5 _ 17 rfl rfl)
                                             (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.rzNeg _ q8 _ (Tropic.Lin.req _ _ _ _ q9 _ _ q10 q12))
                                           have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q8 _ _ q15 _ _ q18 _ _ (@Tropic.spot_intro _ q8 5 _ 17 rfl rfl) rfl) _ q27
                                           have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q8 _ (@Tropic.Lin.rzNeg _ q8 _ q17) _ (@Tropic.Lin.rzNeg _ q8 _ q20)) _ q28
                                           have q30 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
                                           have q32 := @Mist.Abs.basic ℂ Complex.instField (World.v w) t
                                           have q33 := Mist.Rule.eq_sign _ _ true (@World.sup_smul w _ q11 t v)
                                           have q39 := Mist.Rule.eq_sign _ (Tropic.Step.one Mist.kit) true hv
                                           have q41 := fun (q38 : Tropic.Good Mist.kit false false q5) => have q40 := (@Iff.mp (Tropic.Good Mist.kit true true q5) (Tropic.Good Mist.kit true true (Tropic.Step.one Mist.kit)) q39
                                             (Tropic.Step.of_zero Mist.kit q5 true q38) :); (Tropic.Step.pos_one _ q40 :)
                                           have q53 := fun (q26 : ¬Tropic.Good Mist.kit true true q25) => have q37 := (fun (q31 : Tropic.Good Mist.kit false false q3) => have q34 := (Tropic.Step.prod_sign Mist.kit q3 q5 q6
                                             (@Eq.refl ℝ q6) true false (Tropic.Step.of_zero Mist.kit q3 true q31) (@World.sup_nonneg w _ q11 v) :); have q35 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
                                             (Tropic.Good Mist.kit true true q6) q33 q34 :); (Mist.Rule.bridge_pn q2 q3 false q26 (And.left q32) q35 :) :); have q42 := (Tropic.Step.prod_nz Mist.kit q3 q5 q6 rfl q37 q41 :);
                                             have q43 := (Tropic.Step.of_zero Mist.kit q7 false (Mist.Rule.log_mul _ _ _ rfl q42) :); have q44 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro Mist.kit q8 6 q7 17 rfl rfl) q43 :);
                                             have q45 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q19 q30) (Tropic.Pack.spot (Nat.pow 17 6)) q44 :);
                                             have q46 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q29) _ q45 :); have q51 := (fun (q47 : Tropic.Good Mist.kit true true q3) =>
                                             have q48 := (Tropic.Step.prod_sign Mist.kit q3 q5 q6 (@Eq.refl ℝ q6) true false q47 (@World.sup_nonneg w _ q11 v) :); have q49 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
                                             (Tropic.Good Mist.kit true true q6) q33 q48 :); (Mist.Rule.bridge_pn q2 q3 false q26 (And.left q32) q49 :) :);
                                             (Tropic.Lin.finish Mist.kit q8 true q4 true (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.spot_intro Mist.kit q8 0 q4 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))
                                                (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.spot
                                                (Nat.pow 17 6)))) q46 0 (@Tropic.checked _ q8 _ 17 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q26 q51) :)
                                           have q57 := Mist.Rule.eq_sign _ _ false (@World.sup_smul w _ q11 t v)
                                           have q58 := Tropic.Step.prod_sign Mist.kit q3 q5 q6 rfl false false (And.left q32) (@World.sup_nonneg w _ q11 v)
                                           have q59 := @Iff.mpr (Tropic.Good Mist.kit true false q2) (Tropic.Good Mist.kit true false q6) q57 q58
                                           have q72 := fun (q1 : ¬q2 = q3) => have q56 := (fun (q24 : Tropic.Good Mist.kit true false q25) => have q54 := (Tropic.Step.sign_zero _ _ q24 (Classical.byContradiction q53) :);
                                             have q55 := (@Iff.mpr _ (Tropic.Good Mist.kit false false q25) (Tropic.Op.eqSub Mist.kit q2 q3) q54 :); (q1 q55 :) :); have q61 := (fun (q23 : Tropic.Good Mist.kit false false q3) =>
                                             Mist.Rule.bridge_pn q2 q3 true q56 (Tropic.Step.of_zero Mist.kit q3 true q23) q59 :); have q62 := (Tropic.Step.prod_nz Mist.kit q3 q5 q6 rfl q61 q41 :);
                                             have q63 := (Tropic.Step.of_zero Mist.kit q7 true (Mist.Rule.log_mul _ _ _ rfl q62) :); have q64 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (Tropic.spot_intro Mist.kit q8 6 q7 17 rfl rfl) q63 :);
                                             have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q19 q22) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))) q64 :);
                                             have q66 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q21) _ q65 :); have q70 := (fun (q67 : Tropic.Good Mist.kit true true q2) => have q68 := (Tropic.Step.sign_zero _ _ q58
                                             (@Iff.mp _ _ q33 q67) :); (Tropic.Step.prod_nz Mist.kit q3 q5 q6 (@Eq.refl ℝ q6) q61 q41 q68 :) :);
                                             (Tropic.Lin.finish Mist.kit q8 true q4 false (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3))
                                                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.spot
                                                (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot
                                                (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))))
                                                (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 6))))) q66 0 (@Tropic.checked _ q8 _ 17 rfl rfl)
                                                (Mist.Rule.bridge_sr q2 q3 false q56 q70) :)
                                           exact Classical.byContradiction q72)
  have dist := h.dist c x ht
  rw [size] at dist
  refine ⟨_, dist.1, dist.2, h.ratio n hi ht, fun f hf hb => ?_⟩
  rw [hL f hf, ← slope_smul, ← size]
  exact h.error hi hf hb ht

private lemma taylor (c : X) (n : ℕ) :
    TaylorCover w.v (X.meter n 1 w) (X.sec n 1) (centered X w c) (test X n w) r where
  pos := h.pos
  small := h.small
  weight_pos := X.meter_pos n 1 w
  first := by
    rintro x L ⟨i,v,hi,hv,hL⟩ f hf B hB hb
    rw [hL f hf]
    exact h.slope_bound hi hf hB hb hv
  trial := by
    rintro x L ⟨i,v,hi,hv,hL⟩
    obtain ⟨t, pos, small⟩ := w.dense_values le_rfl (pow_pos h.pos 4)
    have ht : w.sup (t • v) < r := by (set_option backward.isDefEq.respectTransparency false in
                                       rename_i qi1 _ _ _ _
                                       let q2 := World.sup w (t • v)
                                       let q3 := Real.log q2
                                       let q4 := Tropic.Op.pow Mist.kit r 4
                                       let q5 := DFunLike.coe (World.v w) t
                                       let q6 := Real.log q5
                                       let q7 := Tropic.Op.sub Mist.kit (Real.log q4) q6
                                       let q8 := World.sup w v
                                       let q9 := Tropic.Step.one Mist.kit
                                       let q10 := Tropic.Op.mul Mist.kit q5 q8
                                       let q11 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q6 (Real.log q8)) (Real.log q10)
                                       let q12 : (Tropic.Basis Mist.kit) := { base := 41, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log r) q3)
                                                                                (Tropic.fork Mist.kit 1 (fun h => q3) fun h => Real.log r)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => q7) fun h => q6)))
                                                                                (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q8) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit
                                         (Real.log q9) (Real.log r))) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit q6 (Real.log q8)) (Tropic.fork Mist.kit 10 (fun h => q11) fun h => Real.log q10))) }
                                       have q13 := Tropic.spot_intro Mist.kit q12 0 (Tropic.Op.sub Mist.kit (Real.log r) q3) 41 rfl rfl
                                       have q14 := Tropic.spot_intro Mist.kit q12 2 (Real.log r) 41 rfl rfl
                                       have q15 := Tropic.Lin.radd _ _ _ _ q13 _ _ (Tropic.spot_intro Mist.kit q12 1 q3 41 rfl rfl) _ _ q14 (Tropic.Op.subRow Mist.kit (Real.log r) q3)
                                       have q16 := Tropic.spot_intro Mist.kit q12 3 (Real.log q4) 41 rfl rfl
                                       have q17 := Tropic.Lin.rscale _ _ _ _ q16 _ _ q14 _ _ (Mist.Rule.log_pow r 4)
                                       have q18 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzNeg _ _ _ q17)
                                       have q19 := Tropic.Lin.radd Mist.kit q12 q7 (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.spot_intro Mist.kit q12 4 q7 41 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 41 5))
                                         (Tropic.spot_intro Mist.kit q12 5 q6 41 rfl rfl) (Real.log q4) (Tropic.Pack.spot (Nat.pow 41 3)) q16 (Tropic.Op.subRow Mist.kit (Real.log q4) q6)
                                       have q20 := Tropic.Lin.rzNeg Mist.kit q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 41 3)))) q19
                                       have q21 := Tropic.spot_intro Mist.kit q12 6 (Real.log q8) 41 rfl rfl
                                       have q22 := Tropic.spot_intro Mist.kit q12 7 (Real.log q9) 41 rfl rfl
                                       have q23 := Tropic.Lin.req Mist.kit q12 (Real.log q8) (Tropic.Pack.spot (Nat.pow 41 6)) q21 (Real.log q9) (Tropic.Pack.spot (Nat.pow 41 7)) q22 (Mist.Rule.eq_log _ q9 hv)
                                       have q24 := Tropic.Lin.rzNeg Mist.kit q12 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7)))) q23
                                       have q25 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q24)
                                       have q26 := Tropic.spot_intro Mist.kit q12 8 (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log r)) 41 rfl rfl
                                       have q27 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log r)
                                       have q28 := Tropic.Lin.rzNeg Mist.kit q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))))
                                         (Tropic.Lin.radd _ _ _ _ q26 _ _ q14 _ _ q22 q27)
                                       have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q28 3) _ (@Tropic.Lin.radd _ q12 q6 _ (Tropic.spot_intro Mist.kit q12 5 q6 41 rfl rfl) _ _ q21 _ _
                                         (@Tropic.spot_intro _ q12 9 _ 41 rfl rfl) rfl)
                                       have q30 := @Finite.of_fintype (Fin (AV.g X)) (Fin.fintype (AV.g X))
                                       have q31 := Mist.Rule.eq_log _ _ (@World.sup_smul w _ q30 t v)
                                       have q32 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q12 1 q3 41 rfl rfl) _ _ (@Tropic.spot_intro _ q12 11 _ 41 rfl rfl) q31
                                       have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.radd _ q12 q11 _ (@Tropic.spot_intro _ q12 10 q11 41 rfl rfl) _ _ (@Tropic.spot_intro _ q12 11 _ 41 rfl rfl) _ _
                                         (@Tropic.spot_intro _ q12 9 _ 41 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ (Tropic.Lin.rzNeg _ _ _ q32)
                                       have q34 := Tropic.Lin.rzPlus _ _ _ q25 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q33)
                                       have q38 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
                                       have q39 := @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q38 (_root_.SAV.Trap.Chart.pos h)
                                       have q42 := Tropic.Step.of_zero Mist.kit (Real.log q9) true Real.log_one
                                       have q43 := Tropic.Lin.times Mist.kit q12 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q22 q42) 4
                                       have q47 := fun (q44 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit q9 r)) => have q45 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 r))
                                         (Tropic.Op.leSub Mist.kit q9 r) (Tropic.Step.sign_cover _ _ q44) :); (@Iff.mp (r < 1) _ (Tropic.Op.ltNot Mist.kit r q9) (_root_.SAV.Trap.Chart.small h) q45 :)
                                       have q48 := Mist.Rule.bridge_l q9 r false (Classical.byContradiction q47) q39
                                       have q49 := Tropic.Lin.ofGood Mist.kit q12 true q7 false (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log r)) (Tropic.Pack.spot (Nat.pow 41 8)) q26 q48
                                       have q50 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 8)) q49 3
                                       have q52 := Mist.Rule.eq_sign _ _ true (@World.sup_smul w _ q30 t v)
                                       have q60 := fun (q57 : Tropic.Good Mist.kit false false q8) => have q58 := (@Iff.mp (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ q9 true hv)
                                         (Tropic.Step.of_zero Mist.kit q8 true q57) :); (Mist.Rule.bridge_np q9 r false (Classical.byContradiction q47) q39 q58 :)
                                       have q69 := fun (q66 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q5)) => have q67 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q5))
                                         (Tropic.Op.leSub Mist.kit q4 q5) q66 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q5 q4) small q67 :)
                                       have q76 := fun (q1 : ¬q2 < r) => have q36 := (fun (q35 : ¬Tropic.Op.le Mist.kit r q2) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q2 r) q35) :); have q37 := (@Iff.mp _ (Tropic.Good Mist.kit true true
                                         (Tropic.Op.sub Mist.kit r q2)) (Tropic.Op.leSub Mist.kit r q2) (Classical.byContradiction q36) :); have q40 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q13 (Mist.Rule.bridge_lr r q2 false q37 q39) :);
                                         have q41 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q34) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0))) q40 :); have q56 := (fun
                                         (q51 : Tropic.Good Mist.kit false false q5) => have q53 := (Tropic.Step.prod_sign Mist.kit q5 q8 q10 (@Eq.refl ℝ q10) true false (Tropic.Step.of_zero Mist.kit q5 true q51)
                                         (@World.sup_nonneg w _ q30 v) :); have q54 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) q52 q53 :); (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q38
                                         (_root_.SAV.Trap.Chart.pos h) (Mist.Rule.bridge_nn r q2 true q37 q54) :) :); have q61 := (Tropic.Step.prod_nz Mist.kit q5 q8 q10 rfl q56 q60 :); have q62 := (Tropic.Step.of_zero Mist.kit q11 false
                                         (Mist.Rule.log_mul _ _ _ rfl q61) :); have q63 := (Tropic.Lin.ofGood Mist.kit q12 true q7 false q11 (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.spot_intro Mist.kit q12 10 q11 41 rfl rfl) q62 :);
                                         have q64 := (Tropic.Lin.plus _ _ _ _ _ q50 (Tropic.Pack.spot (Nat.pow 41 10)) q63 :); have q65 := (Tropic.Lin.plus Mist.kit q12 true q7 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                         (Nat.pow 41 7))) 4) q43 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 8)) 3) (Tropic.Pack.spot (Nat.pow 41 10))) q64 :); have q74 := (fun
                                         (q70 : Tropic.Good Mist.kit true true q5) => have q71 := (Tropic.Step.prod_sign Mist.kit q5 q8 q10 (@Eq.refl ℝ q10) true false q70 (@World.sup_nonneg w _ q30 v) :); have q72 := (@Iff.mpr
                                         (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) q52 q71 :); (@Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q38 (_root_.SAV.Trap.Chart.pos h)
                                         (Mist.Rule.bridge_nn r q2 true q37 q72) :) :); (Tropic.Lin.finish Mist.kit q12 true q7 true (Tropic.Pack.spot (Nat.pow 41 4)) (@Tropic.spot_intro _ _ 4 _ 41 rfl rfl) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0))
                                                                                           (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
                                                                                           (Tropic.Pack.spot (Nat.pow 41 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 2)) 4))))) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 41 3))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 41 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                           (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))))) 3) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                           (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))) (Tropic.Pack.plus
                                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.spot (Nat.pow 41 11))) (Tropic.Pack.swap
                                                                                           (Tropic.Pack.spot (Nat.pow 41 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 1)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 41 11)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                           (Nat.pow 41 7))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 8)) 3) (Tropic.Pack.spot (Nat.pow 41 10)))))
                                                                                           (Tropic.Lin.plus _ _ _ _ _ q41 _ q65) 0 (@Tropic.checked _ q12 _ 41 rfl rfl) (Mist.Rule.bridge_s q4 q5 false q69 q74) :)
                                       exact Classical.byContradiction q76)
    obtain ⟨a, ha⟩ := h.step c hi hv hL ht
    exact ⟨_, t, a, pos, small, ha⟩
  cover := by
    intro x y pos near
    obtain ⟨z,hz,rfl⟩ := h.cover near
    obtain ⟨v,t,hv,-,rfl⟩ := direction w (show z ≠ 0 by
      rintro rfl
      rw [h.disc.zero, add_zero, centered, X.chord_self] at pos
      exact lt_irrefl _ pos)
    obtain ⟨i,hi⟩ := X.exists_peak w x
    obtain ⟨L,hL⟩ := testsSlope n hi v
    exact ⟨L, ⟨i,v,hi,hv,hL⟩, t, h.step c hi hv hL hz⟩

end Chart

variable [MetricKit]

private lemma clear_iff [X.Standard] [X.Algebraic] [SmoothKit] (w : World)
    (f : Fin X.g → X → ℂ) (hf : ∀ j, f j ∈ X.sec n 1) :
    Clear (test X n w) f ↔ X.Transverse (n^2 * 1) (fun j => X.geo n 1 (f j)) := by
  let F j := X.geo n 1 (f j)
  have form j : F j ∈ X.forms (n^2 * 1) := X.mem_sec.mp (hf j)
  have zero x : x ∈ zeros F ↔ ∀ j, f j x = 0 := by simp [zeros, F, AV.geo]
  have eq {x i v L} (hi : X.Peak w x i) (hL : TestsSlope X n x i v L) (j) :
      L (f j) = 0 ↔ slope v (jet X x i (n^2 * 1) (F j)) = 0 := by
    rw [hL _ (hf j), series, map_smul, smul_eq_zero_iff_right (inv_ne_zero (aff_ne n hi))]
  constructor
  · intro clear x hx
    obtain ⟨i,hi⟩ := X.exists_peak w x
    refine (jet_transverse_iff form hi.ne hx).mpr ?_
    intro h vanish
    by_contra ne
    obtain ⟨v,t,hv,ht,rfl⟩ := direction w ne
    obtain ⟨L,hL⟩ := testsSlope n hi v
    refine clear x L ⟨i,v,hi,hv,hL⟩ ((zero x).mp hx) (fun j => (eq hi hL j).mpr ?_)
    simpa [slope_smul, ht] using vanish j
  · rintro trans x L ⟨i,v,hi,hv,hL⟩ h0 vanish
    have hx := (zero x).mpr h0
    have bad := (jet_transverse_iff form hi.ne hx).mp (trans x hx) v
      (fun j => (eq hi hL j).mp (vanish j))
    simp [bad] at hv

public theorem tests [NNTheory] [SmoothKit] [DiscKit] : TestsExist := by
  intro X _ _ ε pos
  obtain ⟨F,_,d⟩ := AV.Algebraic.exists_defined (X := X)
  have hp := X.param_defined (d.mono (le_alg _))
  obtain ⟨r,hr,lt⟩ := exists_between (lt_min (lt_min pos one_pos)
    (div_pos (inv_pos.mpr X.param.discSlack.bound_pos) X.slack.bound_pos))
  obtain ⟨⟨hε,h1⟩,small⟩ := (by simpa only [lt_min_iff] using lt)
  refine ⟨r, hr, h1, hε.le, fun n w _ c => ?_⟩
  have chart : Chart X.param w r := ⟨hr, h1, _, DiscKit.global_disc hp w, by
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _ _ _ _ _ _ _ _
     let q2 := (AV.slack X).toFun w
     let q3 := AV.Params.discSlack (AV.param X)
     let q4 := q3.toFun w
     let q5 := Real.log q2
     let q6 := Tropic.Op.add Mist.kit (Real.log r) q5
     let q7 := Tropic.Op.mul Mist.kit r q2
     let q8 := Real.log q7
     let q9 := Tropic.Op.sub Mist.kit q6 q8
     let q10 := Tropic.Op.inv Mist.kit q4
     let q11 := Real.log q10
     let q12 := Tropic.Op.sub Mist.kit q8 q11
     let q13 := Slack.bound q3
     let q14 := Tropic.Op.inv Mist.kit q13
     let q15 := Real.log q13
     let q16 := Slack.bound (AV.slack X)
     let q17 := Tropic.Op.div Mist.kit q14 q16
     let q18 := Real.log q17
     let q19 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q14) (Real.log (Tropic.Op.inv Mist.kit q16))) q18
     let q20 : (Tropic.Basis Mist.kit) := { base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log r) fun h => q5) (Tropic.fork Mist.kit 2 (fun h => q6) fun h =>
                                              q9)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q8) fun h => q11) (Tropic.fork Mist.kit 6 (fun h => Real.log q4) (Tropic.fork Mist.kit 7 (fun h => Tropic.Step.zero Mist.kit)
                                              fun h => q12)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Real.log q14) fun h => q15) (Tropic.fork Mist.kit 11 (fun h => Real.log
       (Tropic.Op.inv Mist.kit q16)) (Tropic.fork Mist.kit 12 (fun h => Real.log q16) fun h => Tropic.Op.add Mist.kit (Real.log q14) (Real.log (Tropic.Op.inv Mist.kit q16))))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => q19)
       fun h => q18) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit q18 (Real.log r)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) q15) fun h => Tropic.Op.sub Mist.kit q5 (Real.log q16))))) }
     have q21 := Tropic.spot_intro Mist.kit q20 0 (Real.log r) 41 rfl rfl
     have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro Mist.kit q20 1 q5 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q20 2 q6 41 rfl rfl) (@Eq.refl ℝ q6)
     have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q20 3 q9 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q20 4 q8 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q20 2 q6 41 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
     have q24 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzNeg _ _ _ q23)
     have q25 := Tropic.spot_intro Mist.kit q20 6 (Real.log q4) 41 rfl rfl
     have q26 := Tropic.spot_intro Mist.kit q20 7 (Tropic.Step.zero Mist.kit) 41 rfl rfl
     have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q20 5 q11 41 rfl rfl) _ _ q25 _ _ q26 (Mist.Rule.log_inv q4)
     have q28 := Tropic.Lin.radd Mist.kit q20 q12 (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.spot_intro Mist.kit q20 8 q12 41 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.spot_intro Mist.kit q20 5 q11 41 rfl rfl) q8
       (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.spot_intro Mist.kit q20 4 q8 41 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q11)
     have q29 := Tropic.Lin.rzNeg Mist.kit q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))) q28
     have q30 := Tropic.spot_intro Mist.kit q20 9 (Real.log q14) 41 rfl rfl
     have q31 := Tropic.Lin.radd _ _ _ _ q30 _ _ (Tropic.spot_intro Mist.kit q20 10 q15 41 rfl rfl) _ _ q26 (Mist.Rule.log_inv q13)
     have q32 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzNeg _ _ _ q31)
     have q33 := Tropic.Lin.rzPlus _ _ _ q24 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q32)
     have q34 := Tropic.spot_intro Mist.kit q20 11 (Real.log (Tropic.Op.inv Mist.kit q16)) 41 rfl rfl
     have q35 := Tropic.Lin.radd _ _ _ _ q30 _ _ q34 _ _ (@Tropic.spot_intro _ q20 13 _ 41 rfl rfl) rfl
     have q36 := Tropic.spot_intro Mist.kit q20 13 (Tropic.Op.add Mist.kit (Real.log q14) (Real.log (Tropic.Op.inv Mist.kit q16))) 41 rfl rfl
     have q37 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q14) (Real.log (Tropic.Op.inv Mist.kit q16))) q18
     have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q20 14 q19 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q20 15 q18 41 rfl rfl) _ _ q36 q37
     have q39 := Tropic.Lin.rzPlus _ _ _ q35 _ (Tropic.Lin.rzNeg _ _ _ q38)
     have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q20 _ (@Tropic.Lin.radd _ q20 _ _ (@Tropic.spot_intro _ q20 11 _ 41 rfl rfl) _ _ (@Tropic.spot_intro _ q20 12 _ 41 rfl rfl) _ _ q26 (@Mist.Rule.log_inv q16))) _ q39
     have q41 := Tropic.spot_intro Mist.kit q20 16 (Tropic.Op.sub Mist.kit q18 (Real.log r)) 41 rfl rfl
     have q42 := Tropic.Lin.radd _ _ _ _ q41 _ _ q21 _ _ (Tropic.spot_intro Mist.kit q20 15 q18 41 rfl rfl) (Tropic.Op.subRow Mist.kit q18 (Real.log r))
     have q43 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q20 17 _ 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q20 10 q15 41 rfl rfl) _ _ q25 (Tropic.Op.subRow Mist.kit (Real.log q4) q15)
     have q44 := Tropic.spot_intro Mist.kit q20 12 (Real.log q16) 41 rfl rfl
     have q45 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q20 18 _ 41 rfl rfl) _ _ q44 _ _ (Tropic.spot_intro Mist.kit q20 1 q5 41 rfl rfl) (Tropic.Op.subRow Mist.kit q5 (Real.log q16))
     have q46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q42) _ (Tropic.Lin.rzPlus _ _ _ q43 _ q45)
     have q47 := Tropic.Lin.rzPlus _ _ _ q33 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q46)
     have q48 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q50 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
     have q52 := fun (q49 : Tropic.Good Mist.kit false false r) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q50 hr (Tropic.Step.of_zero Mist.kit r true q49)
     let q54 := Tropic.Step.one Mist.kit
     have q55 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q54 q2)) (Tropic.Op.leSub Mist.kit q54 q2) (Slack.one_le (AV.slack X) w)
     have q57 := fun (q53 : Tropic.Good Mist.kit false false q2) => have q56 := (Mist.Rule.bridge_nn q54 q2 true q55 (Tropic.Step.of_zero Mist.kit q2 true q53) :); (Tropic.Step.pos_one _ q56 :)
     have q58 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit r q2 q7 rfl q52 q57)
     have q59 := Tropic.Lin.ofGood Mist.kit q20 true q12 false q9 (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.spot_intro Mist.kit q20 3 q9 41 rfl rfl) (Tropic.Step.of_zero Mist.kit q9 false q58)
     have q60 := Tropic.Lin.plus Mist.kit q20 true q12 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q26 q48) (Tropic.Pack.spot (Nat.pow 41 3)) q59
     have q61 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q47) _ q60
     have q65 := fun (q63 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit q17 r)) => Iff.mp (Tropic.Op.ltNot Mist.kit r q17) small (@Iff.mpr _ _ (@Tropic.Op.leSub _ q17 r) (@Tropic.Step.sign_cover _ _ q63))
     have q66 := @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q50 hr
     have q68 := fun (q62 : Tropic.Good Mist.kit false false q17) => Mist.Rule.bridge_np q17 r false (Classical.byContradiction q65) q66 (Tropic.Step.of_zero _ _ true q62)
     have q69 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q14 q16) q68
     have q70 := Tropic.Lin.ofGood Mist.kit q20 true q12 false q19 (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.spot_intro Mist.kit q20 14 q19 41 rfl rfl) (Tropic.Step.of_zero Mist.kit q19 false q69)
     have q71 := Mist.Rule.bridge_l q17 r false (Classical.byContradiction q65) q66
     have q72 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 14)) q70 (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Lin.ofGood _ _ true q12 false _ _ q41 q71)
     have q74 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q54 q4)) (Tropic.Op.leSub Mist.kit q54 q4) (Slack.one_le q3 w)
     have q76 := fun (q73 : Tropic.Good Mist.kit true true q4) => Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q54 q4 true q74 q73)
     have q77 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q13)) (Tropic.Op.leSub Mist.kit q4 q13) (Slack.le_bound q3 w)
     have q78 := Tropic.spot_intro Mist.kit q20 17 (Tropic.Op.sub Mist.kit (Real.log q4) q15) 41 rfl rfl
     have q79 := Tropic.Lin.ofGood _ _ true q12 true _ _ q78 (Mist.Rule.bridge_lr q4 q13 false q77 q76)
     have q82 := fun (q80 : Tropic.Good Mist.kit true true q2) => Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q54 q2 true q55 q80)
     have q83 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q16)) (Tropic.Op.leSub Mist.kit q2 q16) (Slack.le_bound (AV.slack X) w)
     have q84 := Tropic.spot_intro Mist.kit q20 18 (Tropic.Op.sub Mist.kit q5 (Real.log q16)) 41 rfl rfl
     have q85 := Tropic.Lin.ofGood _ _ true q12 true _ _ q84 (Mist.Rule.bridge_lr q2 q16 false q83 q82)
     have q86 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17))) q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18))) q85
     have q87 := Tropic.Lin.plus _ _ _ _ _ q61 _ (Tropic.Lin.plus _ _ _ _ _ q72 _ q86)
     have q93 := fun (q91 : Tropic.Good Mist.kit true true q10) => have q92 := (Mist.Rule.bridge_nn q54 q4 true q74 (@Iff.mp _ _ (@Tropic.Step.inv_good _ q4 q10 rfl _ _) q91) :); (Tropic.Step.pos_one _ q92 :)
     have q95 := fun (q1 : ¬r * q2 ≤ q4⁻¹) => have q90 := (fun (q88 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q10)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q7 q10) q88) :);
       (Tropic.Lin.finish Mist.kit q20 true q12 true (Tropic.Pack.spot (Nat.pow 41 8)) (@Tropic.spot_intro _ _ 8 _ 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3))
          (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 6)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 41 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.Pack.spot (Nat.pow 41 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7)))))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 9)) (Tropic.Pack.spot (Nat.pow 41 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot (Nat.pow 41 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 41 16)) (Tropic.Pack.spot (Nat.pow 41 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 17)) (Tropic.Pack.spot
          (Nat.pow 41 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 18)) (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 41 1)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))) (Tropic.Pack.spot (Nat.pow 41 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot
          (Nat.pow 41 16))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18)))))) q87 0 (@Tropic.checked _ q20 _ 41 rfl rfl)
          (Mist.Rule.bridge_s q7 q10 false q90 q93) :)
     exact Classical.byContradiction q95)⟩
  exact ⟨_, chart.taylor c n, clear_iff w⟩

end SAV.Trap
