-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Metric.API
public import OAI.NumberTheory.ShaAV.MX.Eval.Pole

/-!
# Local budgets for the proximity term

Degree-contributing constants split into:

* a slack contribution depending only on the fixed variety and the prime;
* a proximity term from using the pole hyperplane, depending also on the
  evaluation center and the level.

We call an admissible multiplicative cost for the second part a budget.
It is a number `D ≥ 1`. At level `l`, evaluation on the fiber above `y`,
we aim for local bounds with log cost per degree

  (l+1) * log s + log D

where `s` is a sufficiently large slack, and `D` is any budget for `y`.
The budget inequality is normalized to allow `D = 1` above the origin.

To apply globally we will use an explicit budget (`proximity`) measuring
the reciprocal canonical norm of the denominator: this makes its average
log over all places directly computable.
-/

@[expose] public section
noncomputable section

namespace SAV.MX

open OAI.NumberTheory.RankCircuits EC

/-- Basic multiplicative slack. Among other things absorbs the archimedean
loss from summing over coordinates. -/
def baseSlack (X : AV) : Slack :=
  Slack.arch (2 * Fintype.card X.ι + 2) * X.slack

/-- A budget for the pole contribution at a point (downstairs). -/
structure Budget (X : AV) (b : X.ι → ℂ) (y : X) (w : World) (D : ℝ) : Prop where
  one : 1 ≤ D
  cover : X.size w y ≤ X.slack w * D * w.v (b ⬝ᵥ X.coord y)

/-- The local growth rate per degree. -/
def evalRate (s : Slack) (l : ℕ) (w : World) (D : ℝ) : ℝ :=
  s w ^ (l + 1) * D

lemma le_evalRate (s : Slack) (l : ℕ) (w : World) {D : ℝ} (hD : 1 ≤ D) :
    s w ≤ evalRate s l w D :=
  le_trans (le_self_pow₀ (s.one_le w) (Nat.succ_ne_zero l))
    (le_mul_of_one_le_right (pow_nonneg (s.nonneg w) _) hD)

lemma one_le_evalRate (s : Slack) (l : ℕ) (w : World) {D : ℝ} (hD : 1 ≤ D) :
    1 ≤ evalRate s l w D :=
  (s.one_le w).trans (le_evalRate s l w hD)

variable (X : AV)

def proximity (b : X.ι → ℂ) (y : X) (w : World) : ℝ :=
  baseSlack X w ^ 3 / (X.weight w y * w.v (b ⬝ᵥ X.coord y))

lemma slack_le_base (w : World) : X.slack w ≤ baseSlack X w := by
  rw [baseSlack, Slack.mul_apply, Slack.arch_apply]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := (AV.slack X).toFun w
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := World.loss w (2 * Nat.cast (Fintype.card X.ι) + 2)
   let q5 : ℝ := Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) q4
   let q6 : ℝ := Tropic.Op.mul Mist.kit q5 q2
   let q7 := Real.log q6
   let q8 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) q7
   have q9 := Tropic.spot_intro Mist.kit ({ base := 17, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Tropic.Step.one Mist.kit))) fun h => Real.log
                                              (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h => Real.log q5) fun h => Real.log q2)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5)
     (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q2)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => q8)) }) 0 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log
     (Tropic.Step.one Mist.kit))) 17 rfl rfl
   have q10 := Tropic.spot_intro Mist.kit ({ base := 17, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Tropic.Step.one Mist.kit))) fun h => Real.log
                                               (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h => Real.log q5) fun h => Real.log q2)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5)
     (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q2)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => q8)) }) 1 (Real.log (Tropic.Step.one Mist.kit)) 17 rfl rfl
   have q11 := Tropic.spot_intro Mist.kit ({ base := 17, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Tropic.Step.one Mist.kit))) fun h => Real.log
                                               (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h => Real.log q5) fun h => Real.log q2)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5)
     (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q2)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => q8)) }) 2 (Real.log q5) 17 rfl rfl
   have q12 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log (Tropic.Step.one Mist.kit))
   have q13 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 q12)
   have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ q11 _ _ (@Tropic.spot_intro _ _ 3 _ 17 rfl rfl) _ _ (@Tropic.spot_intro _ _ 4 _ 17 rfl rfl) rfl)
   have q15 := Tropic.spot_intro Mist.kit ({ base := 17, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Tropic.Step.one Mist.kit))) fun h => Real.log
                                               (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h => Real.log q5) fun h => Real.log q2)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5)
     (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q2)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => q8)) }) 5 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5)
     (Real.log q2)) q7) 17 rfl rfl
   have q16 := Tropic.spot_intro Mist.kit ({ base := 17, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Tropic.Step.one Mist.kit))) fun h => Real.log
                                               (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h => Real.log q5) fun h => Real.log q2)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5)
     (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q2)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => q8)) }) 6 q7 17 rfl rfl
   have q17 := Tropic.spot_intro Mist.kit ({ base := 17, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Tropic.Step.one Mist.kit))) fun h => Real.log
                                               (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h => Real.log q5) fun h => Real.log q2)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5)
     (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q2)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => q8)) }) 4 (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q2)) 17 rfl rfl
   have q18 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q2)) q7
   have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 7 q8 17 rfl rfl) _ _ q16 _ _ (@Tropic.spot_intro _ _ 3 _ 17 rfl rfl) (Tropic.Op.subRow Mist.kit (Real.log q2) q7)
   have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q18) _ (Tropic.Lin.rzNeg _ _ _ q19)
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14) _ q20
   have q22 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
   have q23 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q21) (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q10 q22)
   have q25 := Tropic.Op.maxX Mist.kit (Tropic.Step.one Mist.kit) q4
   have q27 := fun (q24 : Tropic.Good Mist.kit false false q5) => Mist.Rule.bridge_np q5 (Tropic.Step.one Mist.kit) false q25 (Tropic.Step.pos_one Mist.kit) (Tropic.Step.of_zero Mist.kit q5 true q24)
   have q29 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q2
   have q30 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q2)) q29 (Slack.one_le (AV.slack X) w)
   have q32 := fun (q28 : Tropic.Good Mist.kit false false q2) => have q31 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q2 true q30 (Tropic.Step.of_zero Mist.kit q2 true q28) :); (Tropic.Step.pos_one _ q31 :)
   have q33 := Tropic.Step.prod_nz Mist.kit q5 q2 q6 (@Eq.refl ℝ q6) q27 q32
   have q34 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q2)) q7) true (Mist.Rule.log_mul _ _ _ rfl q33)
   have q35 := Mist.Rule.bridge_l q5 (Tropic.Step.one Mist.kit) false q25 (Tropic.Step.pos_one Mist.kit)
   have q36 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Lin.ofGood _ _ true q8 false _ _ q9 q35) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q15 q34)
   have q43 := fun (q41 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.bridge_np q5 (Tropic.Step.one Mist.kit) false q25 (Tropic.Step.pos_one Mist.kit) (Tropic.Step.sign_cover _ _ q41)
   have q46 := fun (q44 : ¬Tropic.Good Mist.kit true false q2) => have q45 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q2 true q30 (Tropic.Step.sign_cover _ _ q44) :); (Tropic.Step.pos_one _ q45 :)
   have q47 := Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q43) (Classical.byContradiction q46)
   have q49 := fun (q40 : Tropic.Good Mist.kit true true q6) => Tropic.Step.prod_nz Mist.kit q5 q2 q6 (@Eq.refl ℝ q6) q27 q32 (Tropic.Step.sign_zero _ _ q47 q40)
   have q51 := fun (q1 : ¬q2 ≤ max 1 q4 * q2) => have q39 := (fun (q37 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) => have q38 := (@Iff.mpr (q2 ≤ max 1 q4 * q2) (Tropic.Good Mist.kit true true
     (Tropic.Op.sub Mist.kit q2 q6)) (Tropic.Op.leSub Mist.kit q2 q6) q37 :); (q1 q38 :) :);
     (Tropic.Lin.finish Mist.kit ({ base := 17, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Tropic.Step.one Mist.kit))) fun h => Real.log
                                      (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h => Real.log q5) fun h => Real.log q2)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q5)
        (Real.log q2)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q2)) q7) (Tropic.fork Mist.kit 6 (fun h => q7) fun h => q8)) }) true q8 true (Tropic.Pack.spot (Nat.pow 17 7))
        (@Tropic.spot_intro _ _ 7 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
        (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 2)) (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 17 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))))))) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Lin.plus _ _ _ _ _ q23 _ q36) 0 (@Tropic.checked _ _ _ 17 rfl rfl) (Mist.Rule.bridge_s q2 q6 false q39 q49) :)
   exact Classical.byContradiction q51)

lemma loss_le_base (w : World) {r : ℝ} (hr : r ≤ 2 * Fintype.card X.ι + 2) :
    w.loss r * X.slack w ≤ baseSlack X w := by
  rw [baseSlack, Slack.mul_apply, Slack.arch_apply]
  apply mul_le_mul_of_nonneg_right _ (X.slack.nonneg w)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := World.loss w r
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 : ℝ := 2 * Nat.cast (Fintype.card X.ι) + 2
   let q5 := World.loss w q4
   let q6 : ℝ := Tropic.Op.sub Mist.kit q2 (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) q5)
   let q7 := @Tropic.Basis.mk Mist.kit (nat_lit 21) (Tropic.fork Mist.kit (nat_lit 5) (Tropic.fork Mist.kit (nat_lit 2) (Tropic.fork Mist.kit (nat_lit 0) (fun (h : Nat) => Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit
     (Tropic.Step.one Mist.kit) q5) q5) (Tropic.fork Mist.kit (nat_lit 1) (fun (h : Nat) => q5) fun (h : Nat) => Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) q5)) (Tropic.fork Mist.kit (nat_lit 3) (fun (h : Nat) => q6)
     (Tropic.fork Mist.kit (nat_lit 4) (fun (h : Nat) => q2) fun (h : Nat) => Tropic.Op.sub Mist.kit r (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast (@Fintype.card X.ι X.fin)))
     (Mist.Rule.nat (nat_lit 2)))))) (Tropic.fork Mist.kit (nat_lit 8) (Tropic.fork Mist.kit (nat_lit 6) (fun (h : Nat) => Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast
     (@Fintype.card X.ι X.fin))) (Mist.Rule.nat (nat_lit 2))) (Tropic.fork Mist.kit (nat_lit 7) (fun (h : Nat) => r) fun (h : Nat) => Tropic.Op.sub Mist.kit q2 r)) (Tropic.fork Mist.kit (nat_lit 10) (Tropic.fork Mist.kit (nat_lit 9) (fun
     (h : Nat) => Tropic.Op.sub Mist.kit q5 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast (@Fintype.card X.ι X.fin))) (Mist.Rule.nat (nat_lit 2)))) fun (h : Nat) =>
     Tropic.Op.sub Mist.kit q2 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit (nat_lit 11) (fun (h : Nat) => Tropic.Step.one Mist.kit) fun (h : Nat) => Tropic.Op.sub Mist.kit q5 (Tropic.Step.one Mist.kit)))))
   have q8 := Tropic.spot_intro Mist.kit q7 0 (Tropic.Op.sub Mist.kit (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) q5) q5) 21 rfl rfl
   have q9 := Tropic.spot_intro Mist.kit q7 2 (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) q5) 21 rfl rfl
   have q10 := Tropic.Op.subRow Mist.kit (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) q5) q5
   have q11 := Tropic.Lin.radd _ _ _ _ q8 _ _ (Tropic.spot_intro Mist.kit q7 1 q5 21 rfl rfl) _ _ q9 q10
   have q12 := Tropic.Op.subRow Mist.kit q2 (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) q5)
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q7 3 q6 21 rfl rfl) _ _ q9 _ _ (Tropic.spot_intro Mist.kit q7 4 q2 21 rfl rfl) q12
   have q14 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q11) _ (Tropic.Lin.rzNeg _ _ _ q13)
   have q15 := Tropic.spot_intro Mist.kit q7 8 (Tropic.Op.sub Mist.kit q2 r) 21 rfl rfl
   have q16 := Tropic.Lin.radd _ _ _ _ q15 _ _ (Tropic.spot_intro Mist.kit q7 7 r 21 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q7 4 q2 21 rfl rfl) (Tropic.Op.subRow Mist.kit q2 r)
   have q17 := Tropic.spot_intro Mist.kit q7 9 (Tropic.Op.sub Mist.kit q5 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast (@Fintype.card X.ι X.fin))) (Mist.Rule.nat
     (nat_lit 2)))) 21 rfl rfl
   have q18 := Tropic.spot_intro Mist.kit q7 6 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast (@Fintype.card X.ι X.fin))) (Mist.Rule.nat (nat_lit 2))) 21 rfl rfl
   have q19 := Tropic.Op.subRow Mist.kit q5 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast (@Fintype.card X.ι X.fin))) (Mist.Rule.nat (nat_lit 2)))
   have q20 := Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ (Tropic.spot_intro Mist.kit q7 1 q5 21 rfl rfl) q19
   have q21 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzNeg _ _ _ q20)
   have q22 := Tropic.spot_intro Mist.kit q7 5 (Tropic.Op.sub Mist.kit r (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast (@Fintype.card X.ι X.fin))) (Mist.Rule.nat
     (nat_lit 2)))) 21 rfl rfl
   have q23 := Tropic.Op.subRow Mist.kit r (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast (@Fintype.card X.ι X.fin))) (Mist.Rule.nat (nat_lit 2)))
   have q24 := Tropic.Lin.radd _ _ _ _ q22 _ _ q18 _ _ (Tropic.spot_intro Mist.kit q7 7 r 21 rfl rfl) q23
   have q25 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q21)
   have q26 := Tropic.Op.maxY Mist.kit (Tropic.Step.one Mist.kit) q5
   have q27 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q25) (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Lin.ofGood _ _ true q6 false _ _ q8 q26)
   have q29 := Tropic.spot_intro Mist.kit q7 10 (Tropic.Op.sub Mist.kit q2 (Tropic.Step.one Mist.kit)) 21 rfl rfl
   have q30 := Tropic.spot_intro Mist.kit q7 11 (Tropic.Step.one Mist.kit) 21 rfl rfl
   have q31 := Tropic.Op.subRow Mist.kit q2 (Tropic.Step.one Mist.kit)
   have q32 := Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ (Tropic.spot_intro Mist.kit q7 4 q2 21 rfl rfl) q31
   have q33 := Tropic.Op.subRow Mist.kit q5 (Tropic.Step.one Mist.kit)
   have q34 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q7 12 _ 21 rfl rfl) _ _ q30 _ _ (Tropic.spot_intro Mist.kit q7 1 q5 21 rfl rfl) q33
   have q35 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.rzNeg _ _ _ q34)
   have q36 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q14 _ q35)
   have q37 := Tropic.Lin.plus _ _ _ _ _ q36 (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Lin.ofGood _ _ true q6 false _ _ q8 q26)
   have q39 := Tropic.Op.eqSub Mist.kit q2 (Tropic.Step.one Mist.kit)
   have q46 := Tropic.Op.eqSub Mist.kit q5 (Tropic.Step.one Mist.kit)
   have q56 := Tropic.Op.leSub Mist.kit q2 (Tropic.Op.sup Mist.kit (Tropic.Step.one Mist.kit) q5)
   have q66 := Tropic.Op.eqSub Mist.kit q5 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast (@Fintype.card X.ι X.fin))) (Mist.Rule.nat (nat_lit 2)))
   have q70 := Tropic.Op.leSub Mist.kit r (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast (@Fintype.card X.ι X.fin))) (Mist.Rule.nat (nat_lit 2)))
   have q71 := @Iff.mp (r ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast (@Fintype.card X.ι X.fin)))
     (Mist.Rule.nat (nat_lit 2))))) q70 hr
   have q74 := fun (q1 : ¬q2 ≤ max 1 q5) => have q58 := (fun (q55 : Tropic.Good Mist.kit true true q6) => have q57 := (@Iff.mpr (q2 ≤ max 1 q5) (Tropic.Good Mist.kit true true q6) q56 q55 :); (q1 q57 :) :); have q60 := (fun
     (q28 : ¬(q2 = r ∧ ¬Mist.Ultra (World.v w))) => have q40 := (And.left (@Tropic.Op.orElim _ _ (@World.loss_cases w r) q28) :); have q41 := (@Iff.mp (q2 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q2
     (Tropic.Step.one Mist.kit))) q39 q40 :); have q42 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log (Tropic.Step.one Mist.kit))) true (Mist.Rule.bridge_eq _ _ q41) :); have q44 := (fun
     (q38 : ¬Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 (Tropic.Step.one Mist.kit))) => Mist.Rule.bridge_s _ _ false q38 (Tropic.Step.pos_one Mist.kit) q42 :); have q45 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q29
     (Classical.byContradiction q44) :); have q48 := (And.right (@Tropic.Op.orElim _ _ (@World.loss_cases w r) q28) :); have q50 := (fun (q47 : q5 = q4 ∧ ¬Mist.Ultra (World.v w)) => Iff.mp (Iff.refl (¬Mist.Ultra (World.v w)))
     (@And.right _ _ q47) q48 :); have q51 := (And.left (Tropic.Op.orElim _ _ (World.loss_cases w q4) q50) :); have q52 := (@Iff.mp (q5 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q5
     (Tropic.Step.one Mist.kit))) q46 q51 :); have q53 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro _ q7 12 _ 21 rfl rfl) (Tropic.Step.of_zero _ _ false q52) :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 21 10))) q45 (Tropic.Pack.spot (Nat.pow 21 12)) q53 :); (Tropic.Lin.finish Mist.kit q7 true q6 true (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.spot_intro Mist.kit q7 3 q6 21 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 12)) (Tropic.Pack.spot
     (Nat.pow 21 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1))))))) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 10))) (Tropic.Pack.spot (Nat.pow 21 12))))
     (Tropic.Lin.plus _ _ _ _ _ q37 _ q54) 0 (@Tropic.checked _ q7 _ 21 rfl rfl) q58 :) :); have q61 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q2 r)) (Tropic.Op.eqSub Mist.kit q2 r) (And.left
     (Classical.byContradiction q60)) :); have q62 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q15 (Tropic.Step.of_zero _ _ true q61) :); have q65 := (fun (q63 : ¬(q5 = q4 ∧ ¬Mist.Ultra (World.v w))) => Iff.mp (Iff.refl (¬Mist.Ultra (World.v w)))
     (And.right (Classical.byContradiction q60)) (@And.right _ _ (@Tropic.Op.orElim _ _ (World.loss_cases w q4) q63)) :); have q67 := (@Iff.mp (q5 = q4) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q5 (Tropic.Op.add Mist.kit
     (Tropic.Op.mul Mist.kit (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast (@Fintype.card X.ι X.fin))) (Mist.Rule.nat (nat_lit 2))))) q66 (And.left (Classical.byContradiction q65)) :);
     have q68 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q17 (Tropic.Step.of_zero _ _ false q67) :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q62 (Tropic.Pack.spot (Nat.pow 21 9)) q68 :);
     have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q22 q71) _ q69 :);
     (Tropic.Lin.finish Mist.kit q7 true q6 true (Tropic.Pack.spot (Nat.pow 21 3)) (@Tropic.spot_intro _ _ 3 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3))
        (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 21 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))))) (Tropic.Pack.spot (Nat.pow 21 0))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Pack.spot (Nat.pow 21 9))))) (Tropic.Lin.plus _ _ _ _ _ q27 _ q72) 0
        (@Tropic.checked _ q7 _ 21 rfl rfl) q58 :)
   exact Classical.byContradiction q74)

lemma loss_le_base' (w : World) {r : ℝ} (hr : r ≤ 2 * Fintype.card X.ι + 2) :
    w.loss r ≤ baseSlack X w := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := World.loss w r
   let q3 := (baseSlack X).toFun w
   have q4 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
   let q5 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
   let q6 := (AV.slack X).toFun w
   let q7 : ℝ := Tropic.Op.mul Mist.kit q2 q6
   have q8 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2) (Tropic.fork Mist.kit 3
                                              (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q2) (Real.log q6)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Real.log
     (Tropic.Step.one Mist.kit)) (Real.log q6)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 0 q5 21 rfl rfl
   have q9 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2) (Tropic.fork Mist.kit 3
                                              (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q2) (Real.log q6)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Real.log
     (Tropic.Step.one Mist.kit)) (Real.log q6)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 1 (Real.log q3) 21 rfl rfl
   have q10 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                               (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log (Tropic.Step.one Mist.kit)) (Real.log q6)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 2 (Real.log q2) 21 rfl rfl
   have q11 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q9 _ _ q10 q4)
   have q12 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ q10 _ _ (@Tropic.spot_intro _ _ 3 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 4 _ 21 rfl rfl) rfl)
   have q13 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                               (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log (Tropic.Step.one Mist.kit)) (Real.log q6)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 5 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Real.log q7)) 21 rfl rfl
   have q14 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                               (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log (Tropic.Step.one Mist.kit)) (Real.log q6)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 6 (Real.log q7) 21 rfl rfl
   have q15 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                               (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log (Tropic.Step.one Mist.kit)) (Real.log q6)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 4 (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) 21 rfl rfl
   have q16 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Real.log q7)
   have q17 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                               (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log (Tropic.Step.one Mist.kit)) (Real.log q6)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 7 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) 21 rfl rfl
   have q18 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q3)
   have q19 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q6)
   have q20 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                               (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log (Tropic.Step.one Mist.kit)) (Real.log q6)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 8 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q6)) 21 rfl rfl
   have q21 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                               (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log (Tropic.Step.one Mist.kit)) (Real.log q6)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 3 (Real.log q6) 21 rfl rfl
   have q22 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                               (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log (Tropic.Step.one Mist.kit)) (Real.log q6)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 9 (Real.log (Tropic.Step.one Mist.kit)) 21 rfl rfl
   have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q9 _ _ q14 q18) _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q22 q19)
   have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q16) _ q23
   have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q11 _ q12) _ q24
   let q28 : ℝ := Tropic.Op.sub Mist.kit q2 q3
   have q32 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q3
   have q33 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q3)) q32 (Slack.one_le (baseSlack X) w)
   have q35 := fun (q31 : Tropic.Good Mist.kit true true q3) => have q34 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q3 true q33 q31 :); (Tropic.Step.pos_one _ q34 :)
   have q39 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q6
   have q40 := @Iff.mp (1 ≤ q6) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q6)) q39 (Slack.one_le (AV.slack X) w)
   have q42 := fun (q38 : Tropic.Good Mist.kit false false q6) => have q41 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q6 true q40 (Tropic.Step.of_zero Mist.kit q6 true q38) :); (Tropic.Step.pos_one _ q41 :)
   have q52 := fun (q50 : ¬Tropic.Good Mist.kit true false q6) => have q51 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q6 true q40 (Tropic.Step.sign_cover _ _ q50) :); (Tropic.Step.pos_one _ q51 :)
   have q56 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q3)) (Tropic.Op.leSub Mist.kit q7 q3) (loss_le_base _ w hr)
   have q58 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
   have q59 := Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) q6 false q40 (Tropic.Step.pos_one Mist.kit)
   have q60 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q22 q58) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q20 q59)
   have q66 := fun (q1 : ¬q2 ≤ q3) => have q30 := (fun (q27 : ¬Tropic.Good Mist.kit true false q28) => have q29 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q28) (Tropic.Op.leSub Mist.kit q2 q3) (Tropic.Step.sign_cover _ _ q27) :);
     (q1 q29 :) :); have q37 := (fun (q26 : Tropic.Good Mist.kit false false q2) => Mist.Rule.bridge_np q2 q3 false (Classical.byContradiction q30) q35 (Tropic.Step.of_zero Mist.kit q2 true q26) :);
     have q43 := (Tropic.Step.prod_nz Mist.kit q2 q6 q7 rfl q37 q42 :); have q44 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)) (Real.log q7)) true
     (Mist.Rule.log_mul _ _ _ rfl q43) :); have q45 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q25) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q13 q44) :); have q49 := (fun
     (q47 : ¬Tropic.Good Mist.kit true false q2) => Mist.Rule.bridge_np q2 q3 false (Classical.byContradiction q30) q35 (Tropic.Step.sign_cover _ _ q47) :); have q53 := (Tropic.Step.prod_sign _ _ _ q7 rfl _ _ (Classical.byContradiction q49)
     (Classical.byContradiction q52) :); have q55 := (fun (q46 : Tropic.Good Mist.kit true true q7) => Tropic.Step.prod_nz Mist.kit q2 q6 q7 rfl q37 q42 (Tropic.Step.sign_zero _ _ q53 q46) :);
     have q57 := (Tropic.Lin.ofGood _ _ true q5 true _ _ q17 (Mist.Rule.bridge_lr q7 q3 false q56 q55) :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q57 _ q60 :); have q64 := (fun
     (q62 : Tropic.Good Mist.kit true true q28) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit q2 q3) q62) :);
     (Tropic.Lin.finish Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2) (Tropic.fork Mist.kit 3
                                      (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q6)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
        (Real.log q2) (Real.log q6)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q3)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Real.log
        (Tropic.Step.one Mist.kit)) (Real.log q6)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) true q5 true (Tropic.Pack.spot (Nat.pow 21 0)) (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))
        (Tropic.Lin.plus _ _ _ _ _ q45 _ q61) 0 (@Tropic.checked _ _ _ 21 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q64 q35) :)
   exact Classical.byContradiction q66)

lemma two_le_base (w : World) : w.loss 2 ≤ baseSlack X w := by
  apply loss_le_base'
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 : ℝ := Nat.cast (Fintype.card X.ι)
   let q4 : ℝ := Tropic.Op.sub Mist.kit (Mist.Rule.nat 2) (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3) (Mist.Rule.nat 2))
   have q5 := Tropic.spot_intro Mist.kit ({ base := 9, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3) fun h => Mist.Rule.nat 2) (Tropic.fork Mist.kit 2 (fun h =>
     Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3) (Mist.Rule.nat 2)) fun h => q4) }) 0 (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3) 9 rfl rfl
   have q6 := Tropic.spot_intro Mist.kit ({ base := 9, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3) fun h => Mist.Rule.nat 2) (Tropic.fork Mist.kit 2 (fun h =>
     Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3) (Mist.Rule.nat 2)) fun h => q4) }) 1 (Mist.Rule.nat 2) 9 rfl rfl
   have q7 := Tropic.spot_intro Mist.kit ({ base := 9, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3) fun h => Mist.Rule.nat 2) (Tropic.fork Mist.kit 2 (fun h =>
     Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3) (Mist.Rule.nat 2)) fun h => q4) }) 2 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3) (Mist.Rule.nat 2)) 9 rfl rfl
   have q8 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3) (Mist.Rule.nat 2))
   have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 q8)
   have q10 := Tropic.spot_intro Mist.kit ({ base := 9, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3) fun h => Mist.Rule.nat 2) (Tropic.fork Mist.kit 2 (fun h =>
     Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3) (Mist.Rule.nat 2)) fun h => q4) }) 3 q4 9 rfl rfl
   have q11 := Tropic.Op.subRow Mist.kit (Mist.Rule.nat 2) (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3) (Mist.Rule.nat 2))
   have q12 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q7 _ _ q6 q11)
   have q13 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q12)
   have q16 := fun (q14 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q14)
   have q17 := @Eq.refl ℝ (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3)
   have q18 := Tropic.Step.prod_sign Mist.kit (Mist.Rule.nat 2) q3 (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3) q17 false false (Classical.byContradiction q16) (Mist.nnonneg (Fintype.card X.ι))
   have q19 := Tropic.Lin.plus _ _ _ _ _ q13 (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Lin.ofGood _ _ _ q4 false _ _ q5 q18)
   have q21 := Tropic.Op.leSub Mist.kit (Mist.Rule.nat 2) (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3) (Mist.Rule.nat 2))
   have q25 := fun (q1 : ¬2 ≤ 2 * q3 + 2) => have q23 := (fun (q20 : Tropic.Good Mist.kit true true q4) => have q22 := (@Iff.mpr (2 ≤ 2 * q3 + 2) (Tropic.Good Mist.kit true true q4) q21 q20 :); (q1 q22 :) :);
     (Tropic.Lin.finish Mist.kit ({ base := 9, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3) fun h => Mist.Rule.nat 2) (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit
        (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3) (Mist.Rule.nat 2)) fun h => q4) }) true q4 true (Tropic.Pack.spot (Nat.pow 9 3)) (@Tropic.spot_intro _ _ 3 _ 9 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9 0)) (Tropic.Pack.spot (Nat.pow 9 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 9 3)) (Tropic.Pack.spot (Nat.pow 9 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9 1)))))) (Tropic.Pack.spot (Nat.pow 9 0))) q19 0 (@Tropic.checked _ _ _ 9 rfl rfl) q23 :)
   exact Classical.byContradiction q25)

lemma card_le_base (w : World) :
    w.loss (Fintype.card X.ι) ≤ baseSlack X w := by
  apply loss_le_base'
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Nat.cast (Fintype.card X.ι)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q4 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
   let q5 : ℝ := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
   have q6 := Tropic.spot_intro Mist.kit ({ base := 554581, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) fun h => Tropic.Step.one Mist.kit)
                                              (Tropic.fork Mist.kit 2 (fun h => q5) (Tropic.fork Mist.kit 3 (fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))))
                                              (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)))
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) fun h => Mist.Rule.nat 2)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))
     (Tropic.fork Mist.kit 9 (fun h => q2) fun h => Tropic.Op.sub Mist.kit q2 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))))) }) 2 q5 554581 rfl rfl
   have q7 := Tropic.spot_intro Mist.kit ({ base := 554581, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) fun h => Tropic.Step.one Mist.kit)
                                              (Tropic.fork Mist.kit 2 (fun h => q5) (Tropic.fork Mist.kit 3 (fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))))
                                              (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)))
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) fun h => Mist.Rule.nat 2)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))
     (Tropic.fork Mist.kit 9 (fun h => q2) fun h => Tropic.Op.sub Mist.kit q2 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))))) }) 0 (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) 554581 rfl rfl
   have q8 := Tropic.spot_intro Mist.kit ({ base := 554581, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) fun h => Tropic.Step.one Mist.kit)
                                              (Tropic.fork Mist.kit 2 (fun h => q5) (Tropic.fork Mist.kit 3 (fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))))
                                              (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)))
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) fun h => Mist.Rule.nat 2)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))
     (Tropic.fork Mist.kit 9 (fun h => q2) fun h => Tropic.Op.sub Mist.kit q2 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))))) }) 3 (Mist.Rule.scale 100000 (Real.log
     (Mist.Rule.nat 2))) 554581 rfl rfl
   have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 q4)
   have q10 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 554581 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 554581 rfl rfl) 1 69314 (@Mist.Rule.scale_row _ 69314)) 4) _
     (Tropic.Lin.rzTimes _ _ _ q9 4)
   have q11 := Mist.Rule.scale_row (Tropic.Step.one Mist.kit) 69315
   have q12 := Tropic.spot_intro Mist.kit ({ base := 554581, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) fun h => Tropic.Step.one Mist.kit)
                                               (Tropic.fork Mist.kit 2 (fun h => q5) (Tropic.fork Mist.kit 3 (fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))))
                                               (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)))
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) fun h => Mist.Rule.nat 2)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))
     (Tropic.fork Mist.kit 9 (fun h => q2) fun h => Tropic.Op.sub Mist.kit q2 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))))) }) 4 (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) 554581 rfl rfl
   have q13 := Tropic.spot_intro Mist.kit ({ base := 554581, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) fun h => Tropic.Step.one Mist.kit)
                                               (Tropic.fork Mist.kit 2 (fun h => q5) (Tropic.fork Mist.kit 3 (fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))))
                                               (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)))
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) fun h => Mist.Rule.nat 2)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))
     (Tropic.fork Mist.kit 9 (fun h => q2) fun h => Tropic.Op.sub Mist.kit q2 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))))) }) 1 (Tropic.Step.one Mist.kit) 554581 rfl rfl
   have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ q11)
   have q15 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))
   have q16 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 554581 rfl rfl) _ _ q12 _ _ q8 q15
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q14 4) _ (Tropic.Lin.rzTimes _ _ _ q16 4)
   have q18 := Tropic.spot_intro Mist.kit ({ base := 554581, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) fun h => Tropic.Step.one Mist.kit)
                                               (Tropic.fork Mist.kit 2 (fun h => q5) (Tropic.fork Mist.kit 3 (fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))))
                                               (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)))
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) fun h => Mist.Rule.nat 2)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))
     (Tropic.fork Mist.kit 9 (fun h => q2) fun h => Tropic.Op.sub Mist.kit q2 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))))) }) 6 (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) 554581 rfl rfl
   have q19 := Tropic.spot_intro Mist.kit ({ base := 554581, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) fun h => Tropic.Step.one Mist.kit)
                                               (Tropic.fork Mist.kit 2 (fun h => q5) (Tropic.fork Mist.kit 3 (fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))))
                                               (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)))
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) fun h => Mist.Rule.nat 2)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))
     (Tropic.fork Mist.kit 9 (fun h => q2) fun h => Tropic.Op.sub Mist.kit q2 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))))) }) 7 (Mist.Rule.nat 2) 554581 rfl rfl
   have q20 := Tropic.spot_intro Mist.kit ({ base := 554581, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) fun h => Tropic.Step.one Mist.kit)
                                               (Tropic.fork Mist.kit 2 (fun h => q5) (Tropic.fork Mist.kit 3 (fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))))
                                               (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)))
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) fun h => Mist.Rule.nat 2)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))
     (Tropic.fork Mist.kit 9 (fun h => q2) fun h => Tropic.Op.sub Mist.kit q2 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))))) }) 8 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit
     (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2)) 554581 rfl rfl
   have q21 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))
   have q22 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 q21)
   have q23 := Tropic.Lin.rscale _ _ _ _ q19 _ _ q13 _ _ (Tropic.Op.castRow Mist.kit 2)
   have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q22 2) _ (Tropic.Lin.rzTimes _ _ _ q23 2)
   have q25 := Tropic.spot_intro Mist.kit ({ base := 554581, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) fun h => Tropic.Step.one Mist.kit)
                                               (Tropic.fork Mist.kit 2 (fun h => q5) (Tropic.fork Mist.kit 3 (fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))))
                                               (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)))
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) fun h => Mist.Rule.nat 2)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))
     (Tropic.fork Mist.kit 9 (fun h => q2) fun h => Tropic.Op.sub Mist.kit q2 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))))) }) 10 (Tropic.Op.sub Mist.kit q2 (Tropic.Op.add Mist.kit
     (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))) 554581 rfl rfl
   have q26 := Tropic.spot_intro Mist.kit ({ base := 554581, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) fun h => Tropic.Step.one Mist.kit)
                                               (Tropic.fork Mist.kit 2 (fun h => q5) (Tropic.fork Mist.kit 3 (fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))))
                                               (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)))
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) fun h => Mist.Rule.nat 2)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))
     (Tropic.fork Mist.kit 9 (fun h => q2) fun h => Tropic.Op.sub Mist.kit q2 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))))) }) 9 q2 554581 rfl rfl
   have q27 := Tropic.Op.subRow Mist.kit q2 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))
   have q28 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q25 _ _ q20 _ _ q26 q27)
   have q29 := Tropic.Lin.rscale _ _ _ _ q18 _ _ q26 _ _ (@Mist.Rule.scaleLeft q2 _ 2 rfl)
   have q30 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzTimes _ _ _ q28 2)
   have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q10 _ q17) _ (Tropic.Lin.rzPlus _ _ _ q24 _ q30)
   have q32 := Tropic.spot_intro Mist.kit ({ base := 554581, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) fun h => Tropic.Step.one Mist.kit)
                                               (Tropic.fork Mist.kit 2 (fun h => q5) (Tropic.fork Mist.kit 3 (fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))))
                                               (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)))
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) fun h => Mist.Rule.nat 2)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))
     (Tropic.fork Mist.kit 9 (fun h => q2) fun h => Tropic.Op.sub Mist.kit q2 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))))) }) 5 (Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log
     (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))) 554581 rfl rfl
   have q33 := Tropic.Step.sign_cover Mist.kit (Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))) Mist.Rule.log_two_upper
   have q34 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 554581 5))) (Tropic.Lin.ofGood _ _ true q5 true _ _ q32 q33) 4
   have q35 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q31) _ q34
   have q38 := fun (q36 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q36)
   have q39 := @Eq.refl ℝ (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2)
   have q40 := Tropic.Step.prod_sign Mist.kit (Mist.Rule.nat 2) q2 (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) q39 false false (Classical.byContradiction q38) (Mist.nnonneg (Fintype.card X.ι))
   have q42 := Tropic.Op.leSub Mist.kit q2 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))
   have q49 := fun (q1 : ¬q2 ≤ 2 * q2 + 2) => have q44 := (fun (q41 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit q2 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2)))) =>
     have q43 := (@Iff.mpr (q2 ≤ 2 * q2 + 2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2)))) q42 (Tropic.Step.sign_cover _ _ q41) :);
     (q1 q43 :) :); have q45 := (Tropic.Lin.ofGood _ _ _ q5 _ _ _ q25 (Classical.byContradiction q44) :); have q46 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 554581 10)) q45 2 :); have q47 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 554581 6)) (Tropic.Lin.ofGood _ _ _ q5 false _ _ q18 q40) _ q46 :);
     (Tropic.Lin.finish Mist.kit ({ base := 554581, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) fun h => Tropic.Step.one Mist.kit)
                                      (Tropic.fork Mist.kit 2 (fun h => q5) (Tropic.fork Mist.kit 3 (fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))))
                                      (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)))
        (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) fun h => Mist.Rule.nat 2)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))
        (Tropic.fork Mist.kit 9 (fun h => q2) fun h => Tropic.Op.sub Mist.kit q2 (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q2) (Mist.Rule.nat 2))))) }) true q5 true (Tropic.Pack.spot (Nat.pow 554581 2))
        (@Tropic.spot_intro _ _ 2 _ 554581 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 554581 0)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 554581 1)) 69314))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 554581 2)) (Tropic.Pack.spot
        (Nat.pow 554581 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 554581 3))))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 554581 4)) 1)
        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 554581 1)) 69315)))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 554581 5)) (Tropic.Pack.spot (Nat.pow 554581 4)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 554581 3)))) 4))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 554581 6)) (Tropic.Pack.spot
        (Nat.pow 554581 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 554581 8))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 554581 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 554581 1)) 2))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 554581 6)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 554581 9)) 2)))
        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 554581 10)) (Tropic.Pack.spot (Nat.pow 554581 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 554581 9))))) 2))))
        (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 554581 5))) 4)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 554581 6)) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 554581 10)) 2)))
        (Tropic.Lin.plus _ _ _ _ _ q35 _ q47) 3 (@Tropic.checked _ _ _ 554581 rfl rfl) Mist.Rule.log_two_lower :)
   exact Classical.byContradiction q49)

variable {X} {K : OAI.NumberTheory.ShaFiniteness.Amb} {b : X.ι → ℂ} {y : X} {w : World} {D : ℝ}

lemma budget_one (h : X.size w y ≤ w.v (b ⬝ᵥ X.coord y)) :
    Budget X b y w 1 :=
  ⟨le_rfl, by (set_option backward.isDefEq.respectTransparency false in
               let q2 := PV.size X.toPV w y
               let q3 := (AV.slack X).toFun w
               let q4 := DFunLike.coe (World.v w) (b ⬝ᵥ X.coord y)
               let q5 : ℝ := Tropic.Step.one Mist.kit
               let q6 : ℝ := Tropic.Op.mul Mist.kit q3 q5
               let q7 := Real.log q6
               let q8 : ℝ := Tropic.Op.mul Mist.kit q6 q4
               let q9 := Real.log q8
               let q10 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) q9
               have q11 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q5) fun h =>
                                                           Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7)
                                                           (Tropic.fork Mist.kit 4 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4))
                 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) fun h => q9)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q10) fun h => Real.log q2)
                 (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3)))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                 (Real.log q5)) q7) 29 rfl rfl
               have q12 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q5) fun h =>
                                                           Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7)
                                                           (Tropic.fork Mist.kit 4 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4))
                 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) fun h => q9)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q10) fun h => Real.log q2)
                 (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3)))) }) 4 q7 29 rfl rfl
               have q13 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q5) fun h =>
                                                           Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7)
                                                           (Tropic.fork Mist.kit 4 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4))
                 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) fun h => q9)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q10) fun h => Real.log q2)
                 (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3)))) }) 2 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) 29 rfl rfl
               have q14 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7
               have q15 := Tropic.Lin.radd _ _ _ _ q12 _ _ (@Tropic.spot_intro _ _ 5 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 29 rfl rfl) rfl
               have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q14) _ (Tropic.Lin.rzNeg _ _ _ q15)
               have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 29 rfl rfl) _ _
                 (@Tropic.spot_intro _ _ 2 _ 29 rfl rfl) rfl)) _ q16
               have q18 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q5) fun h =>
                                                           Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7)
                                                           (Tropic.fork Mist.kit 4 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4))
                 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) fun h => q9)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q10) fun h => Real.log q2)
                 (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3)))) }) 7 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7
                 (Real.log q4)) q9) 29 rfl rfl
               have q19 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q5) fun h =>
                                                           Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7)
                                                           (Tropic.fork Mist.kit 4 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4))
                 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) fun h => q9)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q10) fun h => Real.log q2)
                 (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3)))) }) 8 q9 29 rfl rfl
               have q20 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q5) fun h =>
                                                           Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7)
                                                           (Tropic.fork Mist.kit 4 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4))
                 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) fun h => q9)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q10) fun h => Real.log q2)
                 (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3)))) }) 6 (Tropic.Op.add Mist.kit q7 (Real.log q4)) 29 rfl rfl
               have q21 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9
               have q22 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 q10 29 rfl rfl) _ _ q19 _ _ (@Tropic.spot_intro _ _ 10 _ 29 rfl rfl) (Tropic.Op.subRow Mist.kit (Real.log q2) q9)
               have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 q21) _ (Tropic.Lin.rzNeg _ _ _ q22)
               have q24 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q5) fun h =>
                                                           Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7)
                                                           (Tropic.fork Mist.kit 4 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4))
                 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) fun h => q9)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q10) fun h => Real.log q2)
                 (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3)))) }) 11 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)) 29 rfl rfl
               have q25 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q5) fun h =>
                                                           Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7)
                                                           (Tropic.fork Mist.kit 4 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4))
                 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) fun h => q9)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q10) fun h => Real.log q2)
                 (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3)))) }) 5 (Real.log q4) 29 rfl rfl
               have q26 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q5) fun h =>
                                                           Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7)
                                                           (Tropic.fork Mist.kit 4 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4))
                 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) fun h => q9)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q10) fun h => Real.log q2)
                 (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3)))) }) 10 (Real.log q2) 29 rfl rfl
               have q27 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q4)
               have q28 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q3)
               have q29 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q5) fun h =>
                                                           Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7)
                                                           (Tropic.fork Mist.kit 4 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4))
                 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) fun h => q9)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q10) fun h => Real.log q2)
                 (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3)))) }) 12 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3)) 29 rfl rfl
               have q30 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q5) fun h =>
                                                           Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7)
                                                           (Tropic.fork Mist.kit 4 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4))
                 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) fun h => q9)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q10) fun h => Real.log q2)
                 (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3)))) }) 0 (Real.log q3) 29 rfl rfl
               have q31 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q5) fun h =>
                                                           Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7)
                                                           (Tropic.fork Mist.kit 4 (fun h => q7) fun h => Real.log q4))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4))
                 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) fun h => q9)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q10) fun h => Real.log q2)
                 (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3)))) }) 1 (Real.log q5) 29 rfl rfl
               have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ q26 q27) _ (Tropic.Lin.radd _ _ _ _ q29 _ _ q30 _ _ q31 q28)
               have q33 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q32)
               have q35 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q3)) (Tropic.Op.leSub Mist.kit q5 q3) (Slack.one_le (AV.slack X) w)
               have q37 := fun (q34 : Tropic.Good Mist.kit false false q3) => have q36 := (Mist.Rule.bridge_nn q5 q3 true q35 (Tropic.Step.of_zero Mist.kit q3 true q34) :); (Tropic.Step.pos_one _ q36 :)
               have q40 := fun (q38 : Tropic.Good Mist.kit false false q5) => Tropic.Step.pos_one _ (Tropic.Step.of_zero Mist.kit q5 true q38)
               have q41 := Tropic.Step.prod_nz Mist.kit q3 q5 q6 rfl q37 q40
               have q42 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7) true (Mist.Rule.log_mul _ _ _ rfl q41)
               have q43 := Tropic.Step.of_zero Mist.kit (Real.log q5) false Real.log_one
               have q44 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 1)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q31 q43) 2
               have q45 := Tropic.Lin.plus _ _ _ _ _ q44 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q11 q42)
               have q46 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q33) _ q45
               have q48 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4)) (Tropic.Op.leSub Mist.kit q2 q4) h
               have q50 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q2)) (Tropic.Op.leSub Mist.kit q5 q2) (PV.one_le_size X.toPV w y)
               have q52 := fun (q47 : Tropic.Good Mist.kit false false q4) => have q49 := (Mist.Rule.bridge_nn q2 q4 true q48 (Tropic.Step.of_zero Mist.kit q4 true q47) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q5 q2 true q50 q49) :)
               have q53 := Tropic.Step.prod_nz Mist.kit q6 q4 q8 (@Eq.refl ℝ q8) q41 q52
               have q54 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) true (Mist.Rule.log_mul _ _ _ rfl q53)
               have q57 := fun (q55 : Tropic.Good Mist.kit true true q2) => Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q5 q2 true q50 q55)
               have q58 := Tropic.Lin.ofGood _ _ true q10 true _ _ q24 (Mist.Rule.bridge_lr q2 q4 false q48 q57)
               have q59 := Mist.Rule.bridge_lr q5 q3 false q35 (Tropic.Step.pos_one Mist.kit)
               have q60 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) q58 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Lin.ofGood _ _ true q10 true _ _ q29 q59)
               have q61 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q18 q54) _ q60
               have q68 := fun (q66 : ¬Tropic.Good Mist.kit true false q3) => have q67 := (Mist.Rule.bridge_nn q5 q3 true q35 (Tropic.Step.sign_cover _ _ q66) :); (Tropic.Step.pos_one _ q67 :)
               have q71 := fun (q69 : ¬Tropic.Good Mist.kit true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q69)
               have q72 := Tropic.Step.prod_sign _ _ _ q6 rfl _ _ (Classical.byContradiction q68) (Classical.byContradiction q71)
               have q73 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (b ⬝ᵥ X.coord y)
               have q74 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q8) false false q72 (And.left q73)
               have q76 := fun (q65 : Tropic.Good Mist.kit true true q8) => Tropic.Step.prod_nz Mist.kit q6 q4 q8 (@Eq.refl ℝ q8) q41 q52 (Tropic.Step.sign_zero _ _ q74 q65)
               have q78 := fun (q1 : ¬q2 ≤ q3 * 1 * q4) => have q64 := (fun (q62 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q8)) => have q63 := (@Iff.mpr (q2 ≤ q3 * 1 * q4) (Tropic.Good Mist.kit true true
                 (Tropic.Op.sub Mist.kit q2 q8)) (Tropic.Op.leSub Mist.kit q2 q8) q62 :); (q1 q63 :) :);
                 (Tropic.Lin.finish Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit
                                                  (Real.log q3) (Real.log q5))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)) q7) (Tropic.fork Mist.kit 4 (fun h => q7) fun h =>
                                                  Real.log q4))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.add Mist.kit q7 (Real.log q4)) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit
                    (Tropic.Op.add Mist.kit q7 (Real.log q4)) q9) fun h => q9)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q10) fun h => Real.log q2) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2)
                    (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3)))) }) true q10 true (Tropic.Pack.spot (Nat.pow 29 9)) (@Tropic.spot_intro _ _ 9 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))
                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))) (Tropic.Pack.swap (Tropic.Pack.plus
                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.Pack.spot (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                    (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9))
                    (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.spot (Nat.pow 29 5)))
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))))))
                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 29 1)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.plus
                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12)))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q61) 0 (@Tropic.checked _ _ _ 29 rfl rfl)
                    (Mist.Rule.bridge_s q2 q8 false q64 q76) :)
               exact Classical.byContradiction q78)⟩

lemma Budget.ne (h : Budget X b y w D) :
    b ⬝ᵥ X.coord y ≠ 0 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := b ⬝ᵥ X.coord y
   have q5 := @Mist.Abs.basic ℂ Complex.instField (World.v w) q2
   have q7 := @Eq.refl ℝ (Tropic.Op.mul Mist.kit (Tropic.Op.mul Mist.kit ((AV.slack X).toFun w) D) (DFunLike.coe (World.v w) q2))
   have q9 := Tropic.Op.leSub Mist.kit (PV.size X.toPV w y) (Tropic.Op.mul Mist.kit (Tropic.Op.mul Mist.kit ((AV.slack X).toFun w) D) (DFunLike.coe (World.v w) q2))
   have q10 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (PV.size X.toPV w y) (Tropic.Op.mul Mist.kit (Tropic.Op.mul Mist.kit ((AV.slack X).toFun w) D) (DFunLike.coe (World.v w) q2)))) q9 (cover h)
   have q13 := fun (q1 : ¬q2 ≠ 0) => have q4 := (fun (q3 : ¬q2 = 0) => q1 (Iff.mpr (Iff.refl (¬q2 = 0)) q3) :); have q6 := (Iff.mpr (And.right q5) (Classical.byContradiction q4) :); have q8 := (Tropic.Step.of_zero _ _ true
     (Tropic.Step.prod_right _ _ _ _ q7 q6) :); have q11 := (Mist.Rule.bridge_nn (PV.size X.toPV w y) (Tropic.Op.mul Mist.kit (Tropic.Op.mul Mist.kit ((AV.slack X).toFun w) D) (DFunLike.coe (World.v w) q2)) true q10 q8 :);
     have q12 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) (PV.size X.toPV w y) true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) (@PV.one_le_size _ w y)) q11 :); (Tropic.Step.pos_one _ q12 :)
   exact Classical.byContradiction q13)

lemma Budget.pos (h : Budget X b y w D) : 0 < D :=
  zero_lt_one.trans_le h.one

variable [MetricKit] [X.Standard] [X.Algebraic]

lemma size_zero_le (X : AV) [X.Standard] [X.Algebraic] (w : World) :
    X.size w 0 ≤ X.slack w := by
  simpa only [X.weight_zero, one_mul] using X.weight_upper w 0

lemma Pole.bound_base (h : Pole X K b) (w : World) (i) :
    w.v (b i) ≤ baseSlack X w := by
  refine (h.bound w i).trans ((mul_le_mul_of_nonneg_left (size_zero_le X w)
    (by (set_option backward.isDefEq.respectTransparency false in
         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let q3 : ℝ := Nat.cast (Fintype.card X.ι)
         let q4 := World.loss w (2 * q3)
         have q6 := Tropic.Op.eqSub Mist.kit q4 (Tropic.Step.one Mist.kit)
         have q10 := fun (q8 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q8)
         have q11 := @Eq.refl ℝ (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3)
         have q12 := Tropic.Step.prod_sign Mist.kit (Mist.Rule.nat 2) q3 (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3) q11 false false (Classical.byContradiction q10) (Mist.nnonneg (Fintype.card X.ι))
         have q13 := Tropic.Op.eqSub Mist.kit q4 (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3)
         have q22 := fun (q1 : ¬0 ≤ q4) => have q16 := (fun (q7 : q4 = 2 * q3 ∧ ¬Mist.Ultra (World.v w)) => have q14 := (@Iff.mp (q4 = 2 * q3) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q4 (Tropic.Op.mul Mist.kit
           (Mist.Rule.nat 2) q3))) q13 (And.left q7) :); have q15 := (Mist.Rule.bridge_nn q4 (Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3) false (Tropic.Step.of_zero _ _ false q14) q12 :); (q1 q15 :) :); have q17 := (And.left
           (Tropic.Op.orElim _ _ (@World.loss_cases w _) q16) :); have q18 := (@Iff.mp (q4 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q4 (Tropic.Step.one Mist.kit))) q6 q17 :); have q20 := (fun
           (q5 : Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => have q19 := (Mist.Rule.bridge_nn q4 (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero _ _ false q18) q5 :); (q1 q19 :) :);
           (Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q20) :)
         exact Classical.byContradiction q22))).trans (loss_le_base X w (by (set_option backward.isDefEq.respectTransparency false in
                                                                             have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                             let q3 : ℝ := Nat.cast (Fintype.card X.ι)
                                                                             let q4 := 2 * q3
                                                                             let q5 := q4 + 2
                                                                             let q6 : ℝ := Tropic.Step.one Mist.kit
                                                                             have q7 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q6)
                                                                             let q8 : ℝ := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q6)
                                                                             let q9 : ℝ := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q6)
                                                                             let q10 : ℝ := Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3
                                                                             let q11 : ℝ := Tropic.Op.add Mist.kit q10 (Mist.Rule.nat 2)
                                                                             let q12 : ℝ := Tropic.Op.sub Mist.kit q10 q11
                                                                             let q13 : (Tropic.Basis Mist.kit) := { base := 277289, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                                                      Mist.Rule.scale 69314 q6) fun h => q6) (Tropic.fork Mist.kit 2 (fun h => q8) (Tropic.fork Mist.kit 3 (fun h =>
                                                                                                                      Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Mist.Rule.scale 69315 q6))) (Tropic.fork Mist.kit 6
                                                                               (Tropic.fork Mist.kit 5 (fun h => q9) fun h => q10) (Tropic.fork Mist.kit 7 (fun h => Mist.Rule.nat 2) (Tropic.fork Mist.kit 8 (fun h => q11) fun h => q12))) }
                                                                             have q14 := Tropic.spot_intro Mist.kit q13 2 q8 277289 rfl rfl
                                                                             have q15 := Tropic.spot_intro Mist.kit q13 0 (Mist.Rule.scale 69314 q6) 277289 rfl rfl
                                                                             have q16 := Tropic.spot_intro Mist.kit q13 3 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 277289 rfl rfl
                                                                             have q17 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q7)
                                                                             have q18 := Tropic.spot_intro Mist.kit q13 4 (Mist.Rule.scale 69315 q6) 277289 rfl rfl
                                                                             have q19 := Tropic.spot_intro Mist.kit q13 1 q6 277289 rfl rfl
                                                                             have q20 := Tropic.Lin.rscale Mist.kit q13 (Mist.Rule.scale 69315 q6) (Tropic.Pack.spot (Nat.pow 277289 4)) q18 q6 (Tropic.Pack.spot
                                                                               (Nat.pow 277289 1)) q19 1 69315 (Mist.Rule.scale_row q6 69315)
                                                                             have q21 := Tropic.Lin.rzNeg Mist.kit q13 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 277289 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                               (Tropic.Pack.spot (Nat.pow 277289 1)) 69315))) q20
                                                                             have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q17 2) _ (Tropic.Lin.rzTimes _ _ _ q21 2)
                                                                             have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 277289 rfl rfl) _ _
                                                                               (@Tropic.spot_intro _ _ 1 _ 277289 rfl rfl) 1 69314 (@Mist.Rule.scale_row _ 69314)) 2) _ q22
                                                                             have q24 := Tropic.spot_intro Mist.kit q13 5 q9 277289 rfl rfl
                                                                             have q25 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q6)
                                                                             have q26 := Tropic.Lin.rzTimes Mist.kit q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 277289 5)) (Tropic.Pack.spot (Nat.pow 277289 4)))
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 277289 3)))) (Tropic.Lin.radd _ _ _ _ q24 _ _ q18 _ _ q16 q25) 2
                                                                             have q27 := Tropic.spot_intro Mist.kit q13 6 q10 277289 rfl rfl
                                                                             have q28 := Tropic.spot_intro Mist.kit q13 7 (Mist.Rule.nat 2) 277289 rfl rfl
                                                                             have q29 := Tropic.spot_intro Mist.kit q13 8 q11 277289 rfl rfl
                                                                             have q30 := Tropic.Lin.radd _ _ _ _ q27 _ _ q28 _ _ q29 (@Eq.refl ℝ q11)
                                                                             have q31 := Tropic.Lin.rzNeg Mist.kit q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 277289 6)) (Tropic.Pack.spot (Nat.pow 277289 7)))
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 277289 8)))) q30
                                                                             have q32 := Tropic.Lin.rscale _ _ _ _ q28 _ _ q19 _ _ (Tropic.Op.castRow Mist.kit 2)
                                                                             have q33 := Tropic.spot_intro Mist.kit q13 9 q12 277289 rfl rfl
                                                                             have q34 := Tropic.Lin.radd _ _ _ _ q33 _ _ q29 _ _ q27 (Tropic.Op.subRow Mist.kit q10 q11)
                                                                             have q35 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.rzNeg _ _ _ q34)
                                                                             have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q31) _ q35
                                                                             have q37 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q36)
                                                                             have q38 := Tropic.Step.sign_cover Mist.kit q9 Mist.Rule.log_two_upper
                                                                             have q39 := Tropic.Lin.ofGood Mist.kit q13 true q8 true q9 (Tropic.Pack.spot (Nat.pow 277289 5)) q24 q38
                                                                             have q40 := Tropic.Lin.times Mist.kit q13 true q8 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 277289 5))) q39 2
                                                                             have q47 := fun (q1 : ¬q4 ≤ q5) => have q43 := (fun (q41 : ¬Tropic.Good Mist.kit true false q12) => have q42 := (@Iff.mpr (q4 ≤ q5)
                                                                               (Tropic.Good Mist.kit true true q12) (Tropic.Op.leSub Mist.kit q10 q11) (Tropic.Step.sign_cover _ _ q41) :); (q1 q42 :) :);
                                                                               have q44 := (Tropic.Lin.ofGood Mist.kit q13 true q8 false q12 (Tropic.Pack.spot (Nat.pow 277289 9)) q33 (Classical.byContradiction q43) :);
                                                                               have q45 := (Tropic.Lin.plus Mist.kit q13 true q8 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 277289 5))) 2) q40 (Tropic.Pack.spot
                                                                               (Nat.pow 277289 9)) q44 :); (Tropic.Lin.finish Mist.kit q13 true q8 true (Tropic.Pack.spot (Nat.pow 277289 2)) (@Tropic.spot_intro _ _ 2 _ 277289 rfl rfl)
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                              (Nat.pow 277289 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 277289 1)) 69314))) 2) (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 277289 2)) (Tropic.Pack.spot
                                                                                                              (Nat.pow 277289 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 277289 3))))) 2) (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 277289 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                              (Tropic.Pack.spot (Nat.pow 277289 1)) 69315)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 277289 5)) (Tropic.Pack.spot (Nat.pow 277289 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                              (Nat.pow 277289 3)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 277289 6))
                                                                                                              (Tropic.Pack.spot (Nat.pow 277289 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 277289 8)))))) (Tropic.Pack.plus
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 277289 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                              (Tropic.Pack.spot (Nat.pow 277289 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                              (Nat.pow 277289 9)) (Tropic.Pack.spot (Nat.pow 277289 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 277289 6))))))))
                                                                                                              (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 277289 5))) 2) (Tropic.Pack.spot
                                                                                                              (Nat.pow 277289 9)))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q45) 1 (@Tropic.checked _ q13 _ 277289 rfl rfl) Mist.Rule.log_two_lower :)
                                                                             exact Classical.byContradiction q47))))

lemma Pole.bound_dot (h : Pole X K b) (w : World) (y : X) :
    w.v (b ⬝ᵥ X.coord y) ≤ baseSlack X w ^ 2 * X.size w y := by
  refine (w.v_sum _ _ (r := baseSlack X w * X.size w y) (by (set_option backward.isDefEq.respectTransparency false in
                                                             let q2 := (baseSlack X).toFun w
                                                             let q3 := PV.size X.toPV w y
                                                             have q6 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q2
                                                             have q7 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q2)) q6 (Slack.one_le (baseSlack X) w)
                                                             have q9 := fun (q5 : ¬Tropic.Good Mist.kit true false q2) => have q8 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q2 true q7 (Tropic.Step.sign_cover _ _ q5) :);
                                                               (Tropic.Step.pos_one _ q8 :)
                                                             have q12 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q3
                                                             have q13 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q3)) q12 (PV.one_le_size X.toPV w y)
                                                             have q16 := fun (q1 : ¬0 ≤ q2 * q3) => have q11 := (fun (q4 : Tropic.Good Mist.kit true false q3) => have q10 := (Tropic.Step.prod_sign _ _ _
                                                               (Tropic.Op.mul Mist.kit q2 q3) rfl _ _ (Classical.byContradiction q9) q4 :); (q1 q10 :) :); have q14 := (Mist.Rule.bridge_np (Tropic.Step.one Mist.kit) q3 true q13 q11 :);
                                                               have q15 := (Tropic.Step.sign_cover Mist.kit (Tropic.Step.one Mist.kit) q14 :); (Tropic.Step.pos_one _ q15 :)
                                                             exact Classical.byContradiction q16)) ?_).trans ?_
  · intro i _
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 _
     let q2 := DFunLike.coe (World.v w) (b i * X.coord y i)
     let q3 := (baseSlack X).toFun w
     let q4 := PV.size X.toPV w y
     let q5 : ℝ := Tropic.Op.mul Mist.kit q3 q4
     let q6 := Real.log q5
     let q7 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) q6
     let q8 := DFunLike.coe (World.v w) (b i)
     let q9 := DFunLike.coe (World.v w) (X.coord y i)
     let q10 : ℝ := Tropic.Op.mul Mist.kit q8 q9
     have q11 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3))
       (Tropic.fork Mist.kit 8 (fun h => Real.log q8) fun h => Real.log q9)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 0 (Real.log q3) 29 rfl rfl
     have q12 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3))
       (Tropic.fork Mist.kit 8 (fun h => Real.log q8) fun h => Real.log q9)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 1 (Real.log q4) 29 rfl rfl
     have q13 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3))
       (Tropic.fork Mist.kit 8 (fun h => Real.log q8) fun h => Real.log q9)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 2 (Tropic.Op.add Mist.kit (Real.log q3)
       (Real.log q4)) 29 rfl rfl
     have q14 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4))
     have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q14)
     have q16 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3))
       (Tropic.fork Mist.kit 8 (fun h => Real.log q8) fun h => Real.log q9)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q3) (Real.log q4)) q6) 29 rfl rfl
     have q17 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3))
       (Tropic.fork Mist.kit 8 (fun h => Real.log q8) fun h => Real.log q9)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 4 q6 29 rfl rfl
     have q18 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6
     have q19 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q13 q18)
     have q20 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3))
       (Tropic.fork Mist.kit 8 (fun h => Real.log q8) fun h => Real.log q9)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 5 q7 29 rfl rfl
     have q21 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3))
       (Tropic.fork Mist.kit 8 (fun h => Real.log q8) fun h => Real.log q9)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 6 (Real.log q2) 29 rfl rfl
     have q22 := Tropic.Lin.radd _ _ _ _ q20 _ _ q17 _ _ q21 (Tropic.Op.subRow Mist.kit (Real.log q2) q6)
     have q23 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q3)
     have q24 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 7 _ 29 rfl rfl) _ _ q11 _ _ (@Tropic.spot_intro _ _ 8 _ 29 rfl rfl) q23
     have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q24
     have q26 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3))
       (Tropic.fork Mist.kit 8 (fun h => Real.log q8) fun h => Real.log q9)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 8 (Real.log q8) 29 rfl rfl
     have q27 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3))
       (Tropic.fork Mist.kit 8 (fun h => Real.log q8) fun h => Real.log q9)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 9 (Real.log q9) 29 rfl rfl
     have q28 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3))
       (Tropic.fork Mist.kit 8 (fun h => Real.log q8) fun h => Real.log q9)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 10 (Tropic.Op.add Mist.kit (Real.log q8)
       (Real.log q9)) 29 rfl rfl
     have q29 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9))
     have q30 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 11 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 12 _ 29 rfl rfl) _ _ q28 (@Tropic.Op.subRow _ _ _))
     have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q26 _ _ q27 _ _ q28 q29) _ q30
     have q32 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ _ _ _ q21 _ _ (@Tropic.spot_intro _ _ 12 _ 29 rfl rfl) (@Mist.Rule.eq_log q2 q10 (@Mist.Abs.mul _ _ _ _ _)))
     have q33 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3))
       (Tropic.fork Mist.kit 8 (fun h => Real.log q8) fun h => Real.log q9)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 13 (Tropic.Op.sub Mist.kit (Real.log q9)
       (Real.log q4)) 29 rfl rfl
     have q34 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log q4)
     have q35 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.radd _ _ _ _ q33 _ _ q12 _ _ q27 q34)
     have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q25) _ (Tropic.Lin.rzPlus _ _ _ q31 _ q35)
     have q42 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q3)) (Tropic.Op.leSub Mist.kit q8 q3) (@bound_base _ _ _ qi1 qi2 qi3 h w i)
     have q43 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (b i)
     have q45 := fun (q41 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q8 q3 true q42 q41 (And.left q43)
     have q47 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q4)) (Tropic.Op.leSub Mist.kit q9 q4) (@And.left _ _ (@PV.le_size' _ w y i))
     have q48 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord y i)
     have q50 := fun (q46 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q9 q4 true q47 q46 (And.left q48)
     have q51 := Tropic.Step.prod_sign _ _ _ q5 rfl _ _ (Classical.byContradiction q45) (Classical.byContradiction q50)
     have q52 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (b i) (X.coord y i)
     have q69 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3))
       (Tropic.fork Mist.kit 8 (fun h => Real.log q8) fun h => Real.log q9)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 7 (Tropic.Op.sub Mist.kit (Real.log q8)
       (Real.log q3)) 29 rfl rfl
     have q81 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3))
       (Tropic.fork Mist.kit 8 (fun h => Real.log q8) fun h => Real.log q9)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) 11 (Tropic.Op.sub Mist.kit
       (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) (Real.log q10)) 29 rfl rfl
     have q93 := fun (q1 : ¬q2 ≤ q3 * q4) => have q40 := (fun (q38 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q5)) => have q39 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q5))
       (Tropic.Op.leSub Mist.kit q2 q5) q38 :); (q1 q39 :) :); have q56 := (fun (q37 : Tropic.Good Mist.kit false false q3) => have q53 := (Mist.Rule.bridge_nn q8 q3 true q42 (Tropic.Step.of_zero Mist.kit q3 true q37) :);
       have q54 := (Tropic.Step.prod_sign Mist.kit q8 q9 q10 rfl true false q53 (And.left q48) :); have q55 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q52) q54 :);
       (Mist.Rule.bridge_pn q2 q5 false q40 q51 q55 :) :); have q61 := (fun (q57 : Tropic.Good Mist.kit false false q4) => have q58 := (Mist.Rule.bridge_nn q9 q4 true q47 (Tropic.Step.of_zero Mist.kit q4 true q57) :);
       have q59 := (Tropic.Step.prod_sign Mist.kit q8 q9 q10 rfl false true (And.left q43) q58 :); have q60 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q52) q59 :);
       (Mist.Rule.bridge_pn q2 q5 false q40 q51 q60 :) :); have q62 := (Tropic.Step.prod_nz Mist.kit q3 q4 q5 rfl q56 q61 :); have q63 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
       (Real.log q4)) q6) true (Mist.Rule.log_mul _ _ _ rfl q62) :); have q64 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q36) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))
       (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q16 q63) :); have q68 := (fun (q65 : Tropic.Good Mist.kit true true q8) => have q66 := (Tropic.Step.prod_sign Mist.kit q8 q9 q10 (@Eq.refl ℝ q10) true false q65 (And.left q48) :);
       have q67 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q52) q66 :); (Mist.Rule.bridge_pn q2 q5 false q40 q51 q67 :) :);
       have q70 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q69 (Mist.Rule.bridge_lr q8 q3 false q42 q68) :); have q74 := (fun (q71 : Tropic.Good Mist.kit false false q8) => have q72 := (Tropic.Step.prod_sign Mist.kit q8 q9 q10
       (@Eq.refl ℝ q10) true false (Tropic.Step.of_zero Mist.kit q8 true q71) (And.left q48) :); have q73 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q52) q72 :);
       (Mist.Rule.bridge_pn q2 q5 false q40 q51 q73 :) :); have q78 := (fun (q75 : Tropic.Good Mist.kit false false q9) => have q76 := (Tropic.Step.prod_sign Mist.kit q8 q9 q10 (@Eq.refl ℝ q10) false true (And.left q43)
       (Tropic.Step.of_zero Mist.kit q9 true q75) :); have q77 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q52) q76 :);
       (Mist.Rule.bridge_pn q2 q5 false q40 q51 q77 :) :); have q79 := (Tropic.Step.prod_nz Mist.kit q8 q9 q10 rfl q74 q78 :); have q80 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8)
       (Real.log q9)) (Real.log q10)) false (Mist.Rule.log_mul _ _ _ rfl q79) :); have q85 := (fun (q82 : Tropic.Good Mist.kit true true q9) => have q83 := (Tropic.Step.prod_sign Mist.kit q8 q9 q10 (@Eq.refl ℝ q10) false true
       (And.left q43) q82 :); have q84 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true q52) q83 :); (Mist.Rule.bridge_pn q2 q5 false q40 q51 q84 :) :);
       have q86 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q33 (Mist.Rule.bridge_lr q9 q4 false q47 q85) :); have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q81 q80)
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))) q86 :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) q70 _ q87 :); have q91 := (fun (q89 : Tropic.Good Mist.kit true true q5) =>
       Tropic.Step.prod_nz Mist.kit q3 q4 q5 rfl q56 q61 (Tropic.Step.sign_zero _ _ q51 q89) :);
       (Tropic.Lin.finish Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                        (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                        (Tropic.fork Mist.kit 5 (fun h => q7) fun h => Real.log q2))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q3)) (Tropic.fork Mist.kit 8
          (fun h => Real.log q8) fun h => Real.log q9)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8)
          (Real.log q9)) (Real.log q10)) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)))) }) true q7 true (Tropic.Pack.spot (Nat.pow 29 5))
          (@Tropic.spot_intro _ _ 5 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0))
          (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11))
          (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 29 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))))
          (Tropic.Lin.plus _ _ _ _ _ q64 _ q88) 0 (@Tropic.checked _ _ _ 29 rfl rfl) (Mist.Rule.bridge_s q2 q5 false q40 q91) :)
     exact Classical.byContradiction q93)
  · rw [Finset.card_univ]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := World.loss w (Nat.cast (Fintype.card X.ι))
     let q3 := (baseSlack X).toFun w
     let q4 := PV.size X.toPV w y
     let q5 : ℝ := Tropic.Op.mul Mist.kit q3 q4
     let q6 := Real.log q5
     let q7 : ℝ := Tropic.Op.mul Mist.kit q2 q5
     let q8 := Real.log q7
     let q9 : ℝ := Tropic.Op.pow Mist.kit q3 2
     let q10 : ℝ := Tropic.Op.mul Mist.kit q9 q4
     let q11 := Real.log q10
     let q12 : ℝ := Tropic.Op.sub Mist.kit q8 q11
     have q13 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) q6))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q6) q8) fun h => q8) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4)) q11) fun h => q11) (Tropic.fork Mist.kit 13 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q2)
       (Real.log q3)))) }) 0 (Real.log q3) 33 rfl rfl
     have q14 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) q6))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q6) q8) fun h => q8) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4)) q11) fun h => q11) (Tropic.fork Mist.kit 13 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q2)
       (Real.log q3)))) }) 1 (Real.log q4) 33 rfl rfl
     have q15 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) q6))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q6) q8) fun h => q8) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4)) q11) fun h => q11) (Tropic.fork Mist.kit 13 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q2)
       (Real.log q3)))) }) 2 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) 33 rfl rfl
     have q16 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4))
     have q17 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) q6))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q6) q8) fun h => q8) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4)) q11) fun h => q11) (Tropic.fork Mist.kit 13 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q2)
       (Real.log q3)))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) 33 rfl rfl
     have q18 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) q6))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q6) q8) fun h => q8) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4)) q11) fun h => q11) (Tropic.fork Mist.kit 13 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q2)
       (Real.log q3)))) }) 4 q6 33 rfl rfl
     have q19 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6
     have q20 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q15 q19)
     have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q16) _ q20
     have q22 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 33 rfl rfl) _ _ q18 _ _ (@Tropic.spot_intro _ _ 6 _ 33 rfl rfl) rfl
     have q23 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) q6))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q6) q8) fun h => q8) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4)) q11) fun h => q11) (Tropic.fork Mist.kit 13 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q2)
       (Real.log q3)))) }) 7 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q6) q8) 33 rfl rfl
     have q24 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) q6))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q6) q8) fun h => q8) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4)) q11) fun h => q11) (Tropic.fork Mist.kit 13 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q2)
       (Real.log q3)))) }) 8 q8 33 rfl rfl
     have q25 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) q6))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q6) q8) fun h => q8) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4)) q11) fun h => q11) (Tropic.fork Mist.kit 13 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q2)
       (Real.log q3)))) }) 6 (Tropic.Op.add Mist.kit (Real.log q2) q6) 33 rfl rfl
     have q26 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q6) q8
     have q27 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q23 _ _ q24 _ _ q25 q26)
     have q28 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q27)
     have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 9 _ 33 rfl rfl) _ _ q13 1 2 (@Mist.Rule.log_pow q3 2)) _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _
       (@Tropic.spot_intro _ _ 9 _ 33 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro _ _ 10 _ 33 rfl rfl) rfl))
     have q30 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 13 q12 33 rfl rfl) _ _ (@Tropic.spot_intro _ _ 12 q11 33 rfl rfl) _ _ q24 (Tropic.Op.subRow Mist.kit q8 q11)
     have q31 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) q6))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q6) q8) fun h => q8) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4)) q11) fun h => q11) (Tropic.fork Mist.kit 13 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q2)
       (Real.log q3)))) }) 14 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)) 33 rfl rfl
     have q32 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) q6))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q6) q8) fun h => q8) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4)) q11) fun h => q11) (Tropic.fork Mist.kit 13 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q2)
       (Real.log q3)))) }) 5 (Real.log q2) 33 rfl rfl
     have q33 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
     have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q30) _ (Tropic.Lin.radd _ _ _ _ q31 _ _ q13 _ _ q32 q33)
     have q35 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) q6))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q6) q8) fun h => q8) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4)) q11) fun h => q11) (Tropic.fork Mist.kit 13 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q2)
       (Real.log q3)))) }) 11 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4)) q11) 33 rfl rfl
     have q36 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) q6))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q6) q8) fun h => q8) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4)) q11) fun h => q11) (Tropic.fork Mist.kit 13 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q2)
       (Real.log q3)))) }) 12 q11 33 rfl rfl
     have q37 := Tropic.spot_intro Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                                 (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                                 (Tropic.fork Mist.kit 5 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) q6))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q6) q8) fun h => q8) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4))) (Tropic.fork Mist.kit 12
       (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4)) q11) fun h => q11) (Tropic.fork Mist.kit 13 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q2)
       (Real.log q3)))) }) 10 (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4)) 33 rfl rfl
     have q38 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4)) q11
     have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q35 _ _ q36 _ _ q37 q38) _ q34
     have q40 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q39)
     have q46 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q4
     have q47 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q4)) q46 (PV.one_le_size X.toPV w y)
     have q49 := fun (q45 : ¬Tropic.Good Mist.kit true false q4) => have q48 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q4 true q47 (Tropic.Step.sign_cover _ _ q45) :); (Tropic.Step.pos_one _ q48 :)
     have q50 := Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit q3 q9 1 rfl) (Classical.byContradiction q49)
     have q53 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q3
     have q54 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q3)) q53 (Slack.one_le (baseSlack X) w)
     have q56 := fun (q52 : ¬Tropic.Good Mist.kit true false q3) => have q55 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q3 true q54 (Tropic.Step.sign_cover _ _ q52) :); (Tropic.Step.pos_one _ q55 :)
     have q57 := Tropic.Step.prod_sign _ _ _ q5 rfl _ _ (Classical.byContradiction q56) (Classical.byContradiction q49)
     have q72 := fun (q69 : Tropic.Good Mist.kit false false q9) => have q70 := (@Iff.mp (Tropic.Good Mist.kit false false q9) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q9 1 rfl) q69 :);
       have q71 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q3 true q54 (Tropic.Step.of_zero Mist.kit q3 true q70) :); (Tropic.Step.pos_one _ q71 :)
     have q82 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) (Tropic.Op.leSub Mist.kit q2 q3) (card_le_base X w)
     have q90 := fun (q1 : (¬q2 * (q3 * q4) ≤ q3 ^ 2 * q4 :)) => have q44 := (fun (q42 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q10)) => have q43 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
       (Tropic.Op.sub Mist.kit q7 q10)) (Tropic.Op.leSub Mist.kit q7 q10) q42 :); (q1 q43 :) :); have q59 := (fun (q51 : ¬Tropic.Good Mist.kit true false q2) => have q58 := (Tropic.Step.prod_sign _ q2 _ q7 rfl true false
       (Tropic.Step.sign_cover _ _ q51) q57 :); (Mist.Rule.bridge_pn q7 q10 false q44 q50 q58 :) :); have q61 := (fun (q41 : Tropic.Good Mist.kit false false q5) => have q60 := (Tropic.Step.prod_sign _ _ _ q7 rfl _ _
       (Classical.byContradiction q59) (Tropic.Step.of_zero Mist.kit q5 true q41) :); (Mist.Rule.bridge_pn q7 q10 false q44 q50 q60 :) :); have q62 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q3) (Real.log q4)) q6) false (Mist.Rule.log_mul _ _ _ rfl q61) :); have q63 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q40) (Tropic.Pack.spot (Nat.pow 33 3))
       (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q17 q62) :); have q66 := (fun (q64 : Tropic.Good Mist.kit false false q2) => have q65 := (Tropic.Step.prod_sign _ _ _ q7 rfl _ false (Tropic.Step.of_zero Mist.kit q2 true q64) q57 :);
       (Mist.Rule.bridge_pn q7 q10 false q44 q50 q65 :) :); have q67 := (Tropic.Step.prod_nz Mist.kit q2 q5 q7 rfl q66 q61 :); have q68 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q2) q6) q8) false (Mist.Rule.log_mul _ _ _ rfl q67) :); have q76 := (fun (q73 : Tropic.Good Mist.kit false false q4) => have q74 := (Tropic.Step.of_zero Mist.kit q5 true
       (Tropic.Step.prod_right Mist.kit q3 q4 q5 rfl q73) :); have q75 := (Tropic.Step.prod_sign _ _ _ q7 rfl _ _ (Classical.byContradiction q59) q74 :); (Mist.Rule.bridge_pn q7 q10 false q44 q50 q75 :) :);
       have q77 := (Tropic.Step.prod_nz Mist.kit q9 q4 q10 (@Eq.refl ℝ q10) q72 q76 :); have q78 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4)) q11) true
       (Mist.Rule.log_mul _ _ _ rfl q77) :); have q81 := (fun (q79 : Tropic.Good Mist.kit true true q2) => have q80 := (Tropic.Step.prod_sign _ _ _ q7 rfl _ false q79 q57 :); (Mist.Rule.bridge_pn q7 q10 false q44 q50 q80 :) :);
       have q83 := (Tropic.Lin.ofGood _ _ true q12 true _ _ q31 (Mist.Rule.bridge_lr q2 q3 false q82 q81) :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))
       (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q35 q78) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14))) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q23 q68) _ q84 :);
       have q88 := (fun (q86 : Tropic.Good Mist.kit true true q10) => Tropic.Step.prod_nz Mist.kit q9 q4 q10 (@Eq.refl ℝ q10) q72 q76 (Tropic.Step.sign_zero _ _ q50 q86) :);
       (Tropic.Lin.finish Mist.kit ({ base := 33, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit
                                        (Real.log q3) (Real.log q4))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q4)) q6) fun h => q6)
                                        (Tropic.fork Mist.kit 5 (fun h => Real.log q2) fun h => Tropic.Op.add Mist.kit (Real.log q2) q6))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h =>
          Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q6) q8) fun h => q8) (Tropic.fork Mist.kit 9 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4))) (Tropic.fork Mist.kit 12
          (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q4)) q11) fun h => q11) (Tropic.fork Mist.kit 13 (fun h => q12) fun h => Tropic.Op.sub Mist.kit (Real.log q2)
          (Real.log q3)))) }) true q12 true (Tropic.Pack.spot (Nat.pow 33 13)) (@Tropic.spot_intro _ _ 13 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3))
          (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 5)) (Tropic.Pack.spot (Nat.pow 33 4)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.spot (Nat.pow 33 8))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 33 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 0)) 2))) (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 33 13)) (Tropic.Pack.spot (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 14)) (Tropic.Pack.spot (Nat.pow 33 0)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))))))) (Tropic.Pack.spot (Nat.pow 33 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 14)))))) (Tropic.Lin.plus _ _ _ _ _ q63 _ q85) 0 (@Tropic.checked _ _ _ 33 rfl rfl) (Mist.Rule.bridge_s q7 q10 false q44 q88) :)
     exact Classical.byContradiction q90)

lemma Pole.budget_zero (h : Pole X K b) (w : World) :
    Budget X b 0 w 1 := by
  refine ⟨le_rfl, ?_⟩
  simpa only [h.zero, map_one, mul_one] using size_zero_le X w

lemma Pole.budget_proximity (h : Pole X K b) (hy : b ⬝ᵥ X.coord y ≠ 0) (w : World) :
    Budget X b y w (proximity X b y w) := by
  constructor
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3
     let q2 := (baseSlack X).toFun w
     let q3 : ℝ := Tropic.Op.pow Mist.kit q2 3
     let q4 := AV.weight X w y
     let q5 := DFunLike.coe (World.v w) (b ⬝ᵥ X.coord y)
     let q6 : ℝ := Tropic.Op.mul Mist.kit q4 q5
     let q7 : ℝ := Tropic.Op.inv Mist.kit q6
     let q8 : ℝ := Tropic.Op.div Mist.kit q3 q6
     let q9 := Real.log q8
     let q10 : ℝ := Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) q9
     let q11 : ℝ := Tropic.Op.pow Mist.kit q2 2
     let q12 := PV.size X.toPV w y
     let q13 : ℝ := Tropic.Op.mul Mist.kit q11 q12
     let q14 : ℝ := Tropic.Op.mul Mist.kit q4 q12
     let q15 := (AV.slack X).toFun w
     have q16 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                 Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                 fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 2
       (Real.log q4) 57 rfl rfl
     have q17 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                 Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                 fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 3
       (Real.log q5) 57 rfl rfl
     have q18 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                 Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                 fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 4
       (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) 57 rfl rfl
     have q19 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))
     have q20 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 57 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 57 rfl rfl) _ _ q18 (@Tropic.Op.subRow _ _ _))
     have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 q19) _ q20
     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 57 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 57 rfl rfl) 1 3 (@Mist.Rule.log_pow _ 3)) _ q21
     have q23 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                 Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                 fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 7
       (Real.log q7) 57 rfl rfl
     have q24 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                 Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                 fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 6
       (Real.log q6) 57 rfl rfl
     have q25 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                 Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                 fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 8
       (Tropic.Step.zero Mist.kit) 57 rfl rfl
     have q26 := Tropic.Lin.radd _ _ _ _ q23 _ _ q24 _ _ q25 (Mist.Rule.log_inv q6)
     have q27 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 57 rfl rfl) _ _ q23 _ _ (@Tropic.spot_intro _ _ 9 _ 57 rfl rfl) rfl)
     have q28 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                 Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                 fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 10
       (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) 57 rfl rfl
     have q29 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                 Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                 fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15)
       (Real.log q2))))) }) 11 q9 57 rfl rfl
     have q30 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                 Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                 fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 9
       (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) 57 rfl rfl
     have q31 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9
     have q32 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) q9
     have q33 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 12 q10 57 rfl rfl) _ _ q29 _ _ (@Tropic.spot_intro _ _ 13 _ 57 rfl rfl) q32
     have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q30 q31) _ (Tropic.Lin.rzNeg _ _ _ q33)
     have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q27) _ q34
     have q36 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                 Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                 fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 14
       (Real.log q11) 57 rfl rfl
     have q37 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                 Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                 fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 1
       (Real.log q2) 57 rfl rfl
     have q38 := Tropic.Lin.rscale _ _ _ _ q36 _ _ q37 _ _ (Mist.Rule.log_pow q2 2)
     have q39 := Tropic.Lin.radd _ _ _ _ q36 _ _ (@Tropic.spot_intro _ _ 15 _ 57 rfl rfl) _ _ (@Tropic.spot_intro _ _ 16 _ 57 rfl rfl) rfl
     have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q38) _ q39
     have q41 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                 Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                 fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 17
       (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) 57 rfl rfl
     have q42 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                 Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                 fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 18
       (Real.log q13) 57 rfl rfl
     have q43 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                 Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                 fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 16
       (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) 57 rfl rfl
     have q44 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)
     have q45 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q41 _ _ q42 _ _ q43 q44)
     have q46 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                 Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                 fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 19
       (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q13)) 57 rfl rfl
     have q47 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q13)
     have q48 := Tropic.Lin.rzPlus _ _ _ q45 _ (Tropic.Lin.radd _ _ _ _ q46 _ _ q42 _ _ q17 q47)
     have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ q16 _ _ (@Tropic.spot_intro _ _ 15 _ 57 rfl rfl) _ _ (@Tropic.spot_intro _ _ 20 _ 57 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ _ _ _
       (@Tropic.spot_intro _ _ 21 _ 57 rfl rfl) _ _ (@Tropic.spot_intro _ _ 22 _ 57 rfl rfl) _ _ (@Tropic.spot_intro _ _ 20 _ 57 rfl rfl) (@Tropic.Op.subRow _ _ _))
     have q50 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                 Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                 fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 23
       (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) 57 rfl rfl
     have q51 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                 Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                 fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 24
       (Real.log q15) 57 rfl rfl
     have q52 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                 Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                 fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 22
       (Real.log q14) 57 rfl rfl
     have q53 := Tropic.Op.subRow Mist.kit (Real.log q14) (Real.log q15)
     have q54 := Tropic.Op.subRow Mist.kit (Real.log q15) (Real.log q2)
     have q55 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 25 _ 57 rfl rfl) _ _ q37 _ _ q51 q54
     have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q50 _ _ q51 _ _ q52 q53) _ q55
     have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q40 _ q48) _ (Tropic.Lin.rzPlus _ _ _ q49 _ q56)
     have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q35) _ q57
     have q59 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q60 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q10 _ q58) (Tropic.Pack.spot (Nat.pow 57 8)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q25 q59)
     have q62 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q4
     have q64 := fun (q61 : Tropic.Good Mist.kit false false q4) => @Iff.mp (0 < q4) (¬Tropic.Good Mist.kit true true q4) q62 (@AV.weight_pos qi1 _ qi2 qi3 w y) (Tropic.Step.of_zero Mist.kit q4 true q61)
     have q67 := fun (q65 : Tropic.Good Mist.kit false false q5) => Iff.mp (Iff.refl (¬b ⬝ᵥ X.coord y = 0)) hy (@Iff.mp _ _ (@And.right _ _ (@Mist.Abs.basic _ _ _ _)) q65)
     have q68 := Tropic.Step.prod_nz Mist.kit q4 q5 q6 rfl q64 q67
     have q69 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)) false (Mist.Rule.log_mul _ _ _ rfl q68)
     have q70 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                                 Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                 fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 5
       (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)) 57 rfl rfl
     have q72 := Tropic.Step.inv_good Mist.kit q6 q7 (@Eq.refl ℝ q7) false false
     have q73 := Tropic.Step.inv_good Mist.kit q6 q7 (@Eq.refl ℝ q7) true false
     have q76 := fun (q74 : ¬Tropic.Good Mist.kit true false q4) => @Iff.mp (0 < q4) (¬Tropic.Good Mist.kit true true q4) q62 (@AV.weight_pos qi1 _ qi2 qi3 w y) (Tropic.Step.sign_cover _ _ q74)
     have q77 := Tropic.Step.prod_sign _ _ q5 q6 rfl _ false (Classical.byContradiction q76) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q78 := Tropic.Step.inv_good Mist.kit q6 q7 (@Eq.refl ℝ q7) true true
     have q83 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q13)) (Tropic.Op.leSub Mist.kit q5 q13) (@bound_dot _ _ _ qi1 qi2 qi3 h w y)
     have q87 := fun (q81 : ¬Tropic.Good Mist.kit true false q12) => have q82 := (Tropic.Step.prod_sign _ _ _ _ rfl false true (Tropic.Step.pow_even Mist.kit q2 q11 1 rfl) (Tropic.Step.sign_cover _ _ q81) :);
       have q84 := (Tropic.Step.prod_sign Mist.kit q4 q5 q6 (@Eq.refl ℝ q6) false true (Classical.byContradiction q76) (Mist.Rule.bridge_nn q5 q13 true q83 q82) :); have q85 := (Tropic.Step.sign_zero _ _ (Iff.mpr q73 q77)
       (Iff.mpr q78 q84) :); (Tropic.Step.prod_nz Mist.kit q4 q5 q6 rfl q64 q67 (Iff.mp q72 q85) :)
     have q92 := fun (q71 : Tropic.Good Mist.kit false false q3) => have q79 := (@Iff.mp (Tropic.Good Mist.kit false false q3) (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q3 2 rfl) q71 :);
       have q80 := (@Iff.mpr (Tropic.Good Mist.kit false false q11) (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q11 1 rfl) q79 :); have q88 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _
       (Tropic.Step.of_zero Mist.kit q11 true q80) (Classical.byContradiction q87) :); have q89 := (Tropic.Step.prod_sign Mist.kit q4 q5 q6 (@Eq.refl ℝ q6) false true (Classical.byContradiction q76)
       (Mist.Rule.bridge_nn q5 q13 true q83 q88) :); have q90 := (Tropic.Step.sign_zero _ _ (Iff.mpr q73 q77) (Iff.mpr q78 q89) :); (Tropic.Step.prod_nz Mist.kit q4 q5 q6 rfl q64 q67 (Iff.mp q72 q90) :)
     have q95 := fun (q93 : Tropic.Good Mist.kit false false q7) => Tropic.Step.prod_nz Mist.kit q4 q5 q6 (@Eq.refl ℝ q6) q64 q67 (Iff.mp q72 q93)
     have q96 := Tropic.Step.prod_nz Mist.kit q3 q7 q8 (Tropic.Op.divRow Mist.kit q3 q6) q92 q95
     have q97 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q3 q6) q96
     have q98 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) true q97
     have q99 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
     have q100 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2)
                                                  fun h => Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                  fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 13
       (Real.log (Tropic.Step.one Mist.kit)) 57 rfl rfl
     have q101 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 10))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q28 q98) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 13))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q100 q99)
     have q102 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 5)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q70 q69) _ q101
     have q108 := fun (q103 : Tropic.Good Mist.kit false false q11) => have q104 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Tropic.Step.of_zero Mist.kit q11 true q103) (Classical.byContradiction q87) :);
       have q105 := (Tropic.Step.prod_sign Mist.kit q4 q5 q6 (@Eq.refl ℝ q6) false true (Classical.byContradiction q76) (Mist.Rule.bridge_nn q5 q13 true q83 q104) :); have q106 := (Tropic.Step.sign_zero _ _ (Iff.mpr q73 q77)
       (Iff.mpr q78 q105) :); (Tropic.Step.prod_nz Mist.kit q4 q5 q6 rfl q64 q67 (Iff.mp q72 q106) :)
     have q114 := fun (q109 : Tropic.Good Mist.kit false false q12) => have q110 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit q2 q11 1 rfl) (Tropic.Step.of_zero Mist.kit q12 true q109) :);
       have q111 := (Tropic.Step.prod_sign Mist.kit q4 q5 q6 (@Eq.refl ℝ q6) false true (Classical.byContradiction q76) (Mist.Rule.bridge_nn q5 q13 true q83 q110) :); have q112 := (Tropic.Step.sign_zero _ _ (Iff.mpr q73 q77)
       (Iff.mpr q78 q111) :); (Tropic.Step.prod_nz Mist.kit q4 q5 q6 rfl q64 q67 (Iff.mp q72 q112) :)
     have q115 := Tropic.Step.prod_nz Mist.kit q11 q12 q13 (@Eq.refl ℝ q13) q108 q114
     have q116 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) false (Mist.Rule.log_mul _ _ _ rfl q115)
     have q121 := fun (q117 : Tropic.Good Mist.kit true true q5) => have q118 := (Tropic.Step.prod_sign _ _ _ q6 rfl _ _ (Classical.byContradiction q76) q117 :); have q119 := (Tropic.Step.sign_zero _ _ (Iff.mpr q73 q77)
       (Iff.mpr q78 q118) :); (Tropic.Step.prod_nz Mist.kit q4 q5 q6 rfl q64 q67 (Iff.mp q72 q119) :)
     have q122 := Tropic.Lin.ofGood _ _ true q10 true _ _ q46 (Mist.Rule.bridge_lr q5 q13 false q83 q121)
     have q123 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 57 17)) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q41 q116) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 19))) q122
     have q124 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2)
                                                  fun h => Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                  fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 21
       (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14)) 57 rfl rfl
     have q125 := Tropic.Step.prod_nz Mist.kit q4 q12 q14 rfl q64 q114
     have q126 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14)) true (Mist.Rule.log_mul _ _ _ rfl q125)
     have q128 := Tropic.Step.prod_sign _ _ _ q14 rfl _ _ (Classical.byContradiction q76) (Classical.byContradiction q87)
     have q130 := fun (q127 : Tropic.Good Mist.kit true true q14) => Tropic.Step.prod_nz Mist.kit q4 q12 q14 rfl q64 q114 (Tropic.Step.sign_zero _ _ q128 q127)
     have q131 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q14 q15)) (Tropic.Op.leSub Mist.kit q14 q15) (@AV.weight_upper qi1 _ qi2 qi3 w y)
     have q132 := Tropic.Lin.ofGood _ _ true q10 true _ _ q50 (Mist.Rule.bridge_lr q14 q15 false q131 q130)
     have q136 := fun (q133 : Tropic.Good Mist.kit true true q15) => have q134 := (Tropic.Step.sign_zero _ _ q128 (Mist.Rule.bridge_nn q14 q15 true q131 q133) :); (Tropic.Step.prod_nz Mist.kit q4 q12 q14 rfl q64 q114 q134 :)
     have q137 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 q2)) (Tropic.Op.leSub Mist.kit q15 q2) (slack_le_base X w)
     have q138 := Tropic.spot_intro Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2)
                                                  fun h => Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7)
                                                  fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit
                                                  (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
       (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17
       (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
       (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14))) (Tropic.fork Mist.kit 23
       (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2))))) }) 25
       (Tropic.Op.sub Mist.kit (Real.log q15) (Real.log q2)) 57 rfl rfl
     have q139 := Tropic.Lin.ofGood _ _ true q10 true _ _ q138 (Mist.Rule.bridge_lr q15 q2 false q137 q136)
     have q140 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 23))) q132 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 25))) q139
     have q141 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 21))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q124 q126) _ q140
     have q142 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q60 _ q102) _ (Tropic.Lin.plus _ _ _ _ _ q123 _ q141)
     have q144 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q8
     have q150 := fun (q149 : ¬Tropic.Good Mist.kit true false q15) => Mist.Rule.bridge_np q14 q15 true q131 q149 q128
     have q152 := fun (q148 : ¬Tropic.Good Mist.kit true false q2) => Mist.Rule.bridge_np q15 q2 true q137 q148 (Classical.byContradiction q150)
     have q153 := Iff.mpr (Tropic.Step.pow_odd Mist.kit q2 q3 1 rfl false) (Classical.byContradiction q152)
     have q154 := Tropic.Step.prod_sign _ _ _ q8 (Tropic.Op.divRow Mist.kit q3 q6) _ _ q153 (Iff.mpr q73 q77)
     have q156 := fun (q147 : Tropic.Good Mist.kit true true q8) => Tropic.Step.prod_nz Mist.kit q3 q7 q8 (Tropic.Op.divRow Mist.kit q3 q6) q92 q95 (Tropic.Step.sign_zero _ _ q154 q147)
     have q159 := fun (q1 : ¬1 ≤ proximity X b y w) => have q146 := (fun (q143 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q8)) => have q145 := (@Iff.mpr (1 ≤ proximity X b y w)
       (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q8)) q144 q143 :); (q1 q145 :) :); have q157 := (Mist.Rule.bridge_s (Tropic.Step.one Mist.kit) q8 false q146 q156 :);
       (Tropic.Lin.finish Mist.kit ({ base := 57, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q2) fun h =>
                                        Real.log q4)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit
                                        (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) (Real.log q6)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q7) fun h =>
                                        Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                                        (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) fun h => q10)))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13 (fun h => Real.log
          (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 14 (fun h => Real.log q11) fun h => Real.log q12)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Tropic.fork Mist.kit 17 (fun h =>
          Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q12)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Real.log q5)
          (Real.log q13)) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q12)) (Real.log q14)))
          (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q15)) (Tropic.fork Mist.kit 24 (fun h => Real.log q15) fun h => Tropic.Op.sub Mist.kit
          (Real.log q15) (Real.log q2))))) }) true q10 true (Tropic.Pack.spot (Nat.pow 57 12)) (@Tropic.spot_intro _ _ 12 _ 57 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 1)) 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 57 2)) (Tropic.Pack.spot (Nat.pow 57 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 5)) (Tropic.Pack.spot
          (Nat.pow 57 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 7)) (Tropic.Pack.spot (Nat.pow 57 6)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 0)) (Tropic.Pack.spot (Nat.pow 57 7))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 57 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 10)) (Tropic.Pack.spot (Nat.pow 57 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 9)))) (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 12)) (Tropic.Pack.spot (Nat.pow 57 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 13)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 57 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 57 14)) (Tropic.Pack.spot (Nat.pow 57 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 17))
          (Tropic.Pack.spot (Nat.pow 57 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 19)) (Tropic.Pack.spot (Nat.pow 57 18))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 57 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 2)) (Tropic.Pack.spot (Nat.pow 57 15))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 57 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 21)) (Tropic.Pack.spot (Nat.pow 57 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 20))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 23)) (Tropic.Pack.spot (Nat.pow 57 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 57 25)) (Tropic.Pack.spot (Nat.pow 57 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 24)))))))) (Tropic.Pack.spot (Nat.pow 57 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 5)) (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 57 17)) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 57 19)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 57 25))))))) q142 0
          (@Tropic.checked _ _ _ 57 rfl rfl) q157 :)
     exact Classical.byContradiction q159)
  · (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3
     let q2 := PV.size X.toPV w y
     let q3 := (AV.slack X).toFun w
     let q4 := b ⬝ᵥ X.coord y
     let q5 := DFunLike.coe (World.v w) q4
     let q6 := q3 * proximity X b y w * q5
     let q7 := (baseSlack X).toFun w
     let q8 : ℝ := Tropic.Op.pow Mist.kit q7 3
     let q9 := Real.log q7
     let q10 := AV.weight X w y
     let q11 := Real.log q5
     let q12 : ℝ := Tropic.Op.add Mist.kit (Real.log q10) q11
     let q13 : ℝ := Tropic.Op.mul Mist.kit q10 q5
     let q14 := Real.log q13
     let q15 : ℝ := Tropic.Op.sub Mist.kit q12 q14
     let q16 : ℝ := Tropic.Op.inv Mist.kit q13
     let q17 := Real.log q16
     let q18 : ℝ := Tropic.Op.add Mist.kit (Real.log q8) q17
     let q19 : ℝ := Tropic.Op.div Mist.kit q8 q13
     let q20 := Real.log q19
     let q21 : ℝ := Tropic.Op.sub Mist.kit q18 q20
     let q22 := Real.log q3
     let q23 : ℝ := Tropic.Op.mul Mist.kit q3 q19
     let q24 := Real.log q23
     let q25 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q22 q20) q24
     let q26 : ℝ := Tropic.Op.add Mist.kit q24 q11
     let q27 : ℝ := Tropic.Op.mul Mist.kit q23 q5
     let q28 := Real.log q27
     let q29 : ℝ := Tropic.Op.sub Mist.kit q26 q28
     let q30 := Real.log q2
     let q31 : ℝ := Tropic.Op.sub Mist.kit q30 q28
     let q32 : ℝ := Tropic.Op.mul Mist.kit q10 q2
     let q33 := Real.log q32
     let q34 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) q30) q33
     let q35 : ℝ := Tropic.Step.one Mist.kit
     let q36 : (Tropic.Basis Mist.kit) := { base := 67, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q8) (Tropic.fork Mist.kit 1 (fun h => q9) fun h =>
                                              Real.log q10)) (Tropic.fork Mist.kit 3 (fun h => q11) (Tropic.fork Mist.kit 4 (fun h => q12) fun h => q15))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q14)
                                              (Tropic.fork Mist.kit 7 (fun h => q17) fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q18) fun h => q21) (Tropic.fork Mist.kit 11 (fun h => q20)
                                              fun h => q22)))) (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.add Mist.kit q22 q20) (Tropic.fork Mist.kit 14 (fun h => q25) fun h => q24))
       (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q29) (Tropic.fork Mist.kit 18 (fun h => q28) fun h => q31))) (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 20 (fun h => q30) (Tropic.fork Mist.kit 21
       (fun h => Tropic.Op.add Mist.kit (Real.log q10) q30) fun h => q34)) (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 23 (fun h => q33) fun h => Tropic.Op.sub Mist.kit q33 q22) (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit
       (Real.log q35) q9) fun h => Real.log q35)))) }
     have q37 := Tropic.spot_intro Mist.kit q36 2 (Real.log q10) 67 rfl rfl
     have q38 := Tropic.Lin.radd _ _ _ _ q37 _ _ (Tropic.spot_intro Mist.kit q36 3 q11 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q36 4 q12 67 rfl rfl) (@Eq.refl ℝ q12)
     have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q36 5 q15 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q36 6 q14 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q36 4 q12 67 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q14)
     have q40 := Tropic.Lin.rzPlus _ _ _ q38 _ (Tropic.Lin.rzNeg _ _ _ q39)
     have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 67 rfl rfl) 1 3 (@Mist.Rule.log_pow _ 3)) _ q40
     have q42 := Tropic.spot_intro Mist.kit q36 8 (Tropic.Step.zero Mist.kit) 67 rfl rfl
     have q43 := Tropic.Lin.radd Mist.kit q36 q17 (Tropic.Pack.spot (Nat.pow 67 7)) (Tropic.spot_intro Mist.kit q36 7 q17 67 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 67 6)) (Tropic.spot_intro Mist.kit q36 6 q14 67 rfl rfl)
       (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 67 8)) q42 (Mist.Rule.log_inv q13)
     have q44 := Tropic.spot_intro Mist.kit q36 0 (Real.log q8) 67 rfl rfl
     have q45 := Tropic.Lin.radd _ _ _ _ q44 _ _ (Tropic.spot_intro Mist.kit q36 7 q17 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q36 9 q18 67 rfl rfl) rfl
     have q46 := Tropic.Lin.rzPlus _ _ _ q43 _ (Tropic.Lin.rzNeg _ _ _ q45)
     have q47 := Tropic.Lin.radd Mist.kit q36 q21 (Tropic.Pack.spot (Nat.pow 67 10)) (Tropic.spot_intro Mist.kit q36 10 q21 67 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 67 11)) (Tropic.spot_intro Mist.kit q36 11 q20 67 rfl rfl) q18
       (Tropic.Pack.spot (Nat.pow 67 9)) (Tropic.spot_intro Mist.kit q36 9 q18 67 rfl rfl) (Tropic.Op.subRow Mist.kit q18 q20)
     have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q36 12 q22 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q36 11 q20 67 rfl rfl) _ _ (@Tropic.spot_intro _ q36 13 _ 67 rfl rfl) rfl
     have q49 := Tropic.Lin.rzPlus _ _ _ q47 _ (Tropic.Lin.rzNeg _ _ _ q48)
     have q50 := Tropic.Lin.rzPlus _ _ _ q41 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q49)
     have q51 := Tropic.spot_intro Mist.kit q36 13 (Tropic.Op.add Mist.kit q22 q20) 67 rfl rfl
     have q52 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q22 q20) q24
     have q53 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q36 14 q25 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q36 15 q24 67 rfl rfl) _ _ q51 q52
     have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q36 15 q24 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q36 3 q11 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q36 16 q26 67 rfl rfl) rfl
     have q55 := Tropic.Lin.rzPlus _ _ _ q53 _ (Tropic.Lin.rzNeg _ _ _ q54)
     have q56 := Tropic.Lin.radd Mist.kit q36 q29 (Tropic.Pack.spot (Nat.pow 67 17)) (Tropic.spot_intro Mist.kit q36 17 q29 67 rfl rfl) q28 (Tropic.Pack.spot (Nat.pow 67 18)) (Tropic.spot_intro Mist.kit q36 18 q28 67 rfl rfl) q26
       (Tropic.Pack.spot (Nat.pow 67 16)) (Tropic.spot_intro Mist.kit q36 16 q26 67 rfl rfl) (Tropic.Op.subRow Mist.kit q26 q28)
     have q57 := Tropic.Lin.radd Mist.kit q36 q31 (Tropic.Pack.spot (Nat.pow 67 19)) (Tropic.spot_intro Mist.kit q36 19 q31 67 rfl rfl) q28 (Tropic.Pack.spot (Nat.pow 67 18)) (Tropic.spot_intro Mist.kit q36 18 q28 67 rfl rfl) q30
       (Tropic.Pack.spot (Nat.pow 67 20)) (Tropic.spot_intro Mist.kit q36 20 q30 67 rfl rfl) (Tropic.Op.subRow Mist.kit q30 q28)
     have q58 := Tropic.Lin.rzNeg Mist.kit q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 19)) (Tropic.Pack.spot (Nat.pow 67 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 20)))) q57
     have q59 := Tropic.Lin.rzPlus _ _ _ q55 _ (Tropic.Lin.rzPlus _ _ _ q56 _ q58)
     have q60 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q36 _ _ q37 q30 _ (Tropic.spot_intro Mist.kit q36 20 q30 67 rfl rfl) _ _ (@Tropic.spot_intro _ q36 21 _ 67 rfl rfl) rfl)
     have q61 := Tropic.spot_intro Mist.kit q36 21 (Tropic.Op.add Mist.kit (Real.log q10) q30) 67 rfl rfl
     have q62 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) q30) q33
     have q63 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q36 22 q34 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q36 23 q33 67 rfl rfl) _ _ q61 q62
     have q64 := Tropic.spot_intro Mist.kit q36 24 (Tropic.Op.sub Mist.kit q33 q22) 67 rfl rfl
     have q65 := Tropic.Lin.radd _ _ _ _ q64 _ _ (Tropic.spot_intro Mist.kit q36 12 q22 67 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q36 23 q33 67 rfl rfl) (Tropic.Op.subRow Mist.kit q33 q22)
     have q66 := Tropic.spot_intro Mist.kit q36 26 (Real.log q35) 67 rfl rfl
     have q67 := Tropic.spot_intro Mist.kit q36 25 (Tropic.Op.sub Mist.kit (Real.log q35) q9) 67 rfl rfl
     have q68 := Tropic.Lin.radd _ _ _ _ q67 _ _ (Tropic.spot_intro Mist.kit q36 1 q9 67 rfl rfl) _ _ q66 (Tropic.Op.subRow Mist.kit (Real.log q35) q9)
     have q69 := Tropic.Lin.rzPlus _ _ _ q65 _ (Tropic.Lin.rzTimes _ _ _ q68 3)
     have q70 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q60 _ q63) _ q69
     have q71 := Tropic.Lin.rzPlus _ _ _ q50 _ (Tropic.Lin.rzPlus _ _ _ q59 _ q70)
     have q72 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q73 := Tropic.Lin.plus Mist.kit q36 true q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
       (Nat.pow 67 1)) 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 2)) (Tropic.Pack.spot (Nat.pow 67 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 5)) (Tropic.Pack.spot (Nat.pow 67 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 67 7)) (Tropic.Pack.spot (Nat.pow 67 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 0)) (Tropic.Pack.spot (Nat.pow 67 7)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 10)) (Tropic.Pack.spot (Nat.pow 67 11))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 67 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 12)) (Tropic.Pack.spot (Nat.pow 67 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 13)))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 14)) (Tropic.Pack.spot (Nat.pow 67 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 13)))) (Tropic.Pack.swap (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 15)) (Tropic.Pack.spot (Nat.pow 67 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 17))
       (Tropic.Pack.spot (Nat.pow 67 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 19)) (Tropic.Pack.spot (Nat.pow 67 18))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 67 20))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 2)) (Tropic.Pack.spot (Nat.pow 67 20))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 67 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 22)) (Tropic.Pack.spot (Nat.pow 67 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 21))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 24)) (Tropic.Pack.spot (Nat.pow 67 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 23)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 67 25)) (Tropic.Pack.spot (Nat.pow 67 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 26)))) 3))))) (Tropic.Lin.ofZero _ _ true q31 _ q71) (Tropic.Pack.spot (Nat.pow 67 8))
       (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q42 q72)
     have q75 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q10
     have q77 := fun (q74 : Tropic.Good Mist.kit false false q10) => @Iff.mp (0 < q10) (¬Tropic.Good Mist.kit true true q10) q75 (@AV.weight_pos qi1 _ qi2 qi3 w y) (Tropic.Step.of_zero Mist.kit q10 true q74)
     have q80 := fun (q78 : Tropic.Good Mist.kit false false q5) => Iff.mp (Iff.refl (¬q4 = 0)) hy (@Iff.mp _ _ (@And.right _ _ (@Mist.Abs.basic _ _ _ q4)) q78)
     have q81 := Tropic.Step.prod_nz Mist.kit q10 q5 q13 rfl q77 q80
     have q82 := Tropic.Step.of_zero Mist.kit q15 false (Mist.Rule.log_mul _ _ _ rfl q81)
     have q83 := Tropic.Lin.ofGood Mist.kit q36 true q31 false q15 (Tropic.Pack.spot (Nat.pow 67 5)) (Tropic.spot_intro Mist.kit q36 5 q15 67 rfl rfl) q82
     have q85 := @Iff.mp (1 ≤ q7) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q35 q7)) (Tropic.Op.leSub Mist.kit q35 q7) (Slack.one_le (baseSlack X) w)
     have q88 := fun (q84 : Tropic.Good Mist.kit false false q8) => have q86 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q7 q8 1 rfl true) (Tropic.Step.of_zero Mist.kit q8 true q84) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q35 q7 true q85 q86) :)
     have q90 := Tropic.Step.inv_good Mist.kit q13 q16 (@Eq.refl ℝ q16) false false
     have q92 := fun (q89 : Tropic.Good Mist.kit false false q16) => Tropic.Step.prod_nz Mist.kit q10 q5 q13 (@Eq.refl ℝ q13) q77 q80 (Iff.mp q90 q89)
     have q93 := Tropic.Step.prod_nz Mist.kit q8 q16 q19 (Tropic.Op.divRow Mist.kit q8 q13) q88 q92
     have q94 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q8 q13) q93
     have q95 := Tropic.Lin.ofGood _ _ _ q31 _ _ _ (Tropic.spot_intro Mist.kit q36 10 q21 67 rfl rfl) (Tropic.Step.of_zero Mist.kit q21 true q94)
     have q98 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q35 q2)) (Tropic.Op.leSub Mist.kit q35 q2) (PV.one_le_size X.toPV w y)
     have q100 := fun (q97 : Tropic.Good Mist.kit false false q2) => have q99 := (Mist.Rule.bridge_nn q35 q2 true q98 (Tropic.Step.of_zero Mist.kit q2 true q97) :); (Tropic.Step.pos_one _ q99 :)
     have q103 := fun (q101 : ¬Tropic.Good Mist.kit true false q10) => @Iff.mp (0 < q10) (¬Tropic.Good Mist.kit true true q10) q75 (@AV.weight_pos qi1 _ qi2 qi3 w y) (Tropic.Step.sign_cover _ _ q101)
     have q106 := fun (q104 : ¬Tropic.Good Mist.kit true false q2) => have q105 := (Mist.Rule.bridge_nn q35 q2 true q98 (Tropic.Step.sign_cover _ _ q104) :); (Tropic.Step.pos_one _ q105 :)
     have q107 := Tropic.Step.prod_sign _ _ _ q32 rfl _ _ (Classical.byContradiction q103) (Classical.byContradiction q106)
     have q108 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q32 q3)) (Tropic.Op.leSub Mist.kit q32 q3) (@AV.weight_upper qi1 _ qi2 qi3 w y)
     have q111 := fun (q96 : Tropic.Good Mist.kit false false q3) => have q109 := (Mist.Rule.bridge_nn q32 q3 true q108 (Tropic.Step.of_zero Mist.kit q3 true q96) :);
       (Tropic.Step.prod_nz Mist.kit q10 q2 q32 rfl q77 q100 (Tropic.Step.sign_zero _ _ q107 q109) :)
     have q112 := Tropic.Step.prod_nz Mist.kit q3 q19 q23 rfl q111 q93
     have q113 := Tropic.Step.of_zero Mist.kit q25 true (Mist.Rule.log_mul _ _ _ rfl q112)
     have q114 := Tropic.Lin.ofGood Mist.kit q36 true q31 true q25 (Tropic.Pack.spot (Nat.pow 67 14)) (Tropic.spot_intro Mist.kit q36 14 q25 67 rfl rfl) q113
     have q115 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10))) q95 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 14))) q114
     have q116 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 5)) q83 _ q115
     have q117 := Tropic.Step.prod_nz Mist.kit q23 q5 q27 (@Eq.refl ℝ q27) q112 q80
     have q118 := Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q117)
     have q119 := Tropic.Lin.ofGood Mist.kit q36 true q31 true q29 (Tropic.Pack.spot (Nat.pow 67 17)) (Tropic.spot_intro Mist.kit q36 17 q29 67 rfl rfl) q118
     have q120 := Tropic.Step.prod_nz Mist.kit q10 q2 q32 rfl q77 q100
     have q121 := Tropic.Step.of_zero Mist.kit q34 true (Mist.Rule.log_mul _ _ _ rfl q120)
     have q122 := Tropic.Lin.ofGood Mist.kit q36 true q31 true q34 (Tropic.Pack.spot (Nat.pow 67 22)) (Tropic.spot_intro Mist.kit q36 22 q34 67 rfl rfl) q121
     have q123 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 17))) q119 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22))) q122
     have q126 := fun (q124 : Tropic.Good Mist.kit true true q32) => Tropic.Step.prod_nz Mist.kit q10 q2 q32 rfl q77 q100 (Tropic.Step.sign_zero _ _ q107 q124)
     have q127 := Tropic.Lin.ofGood _ _ true q31 true _ _ q64 (Mist.Rule.bridge_lr q32 q3 false q108 q126)
     have q128 := Tropic.Step.of_zero Mist.kit (Real.log q35) false Real.log_one
     have q129 := Tropic.Lin.times Mist.kit q36 true q31 (Tropic.Pack.spot (Nat.pow 67 26)) (Tropic.Lin.ofGood _ _ _ q31 _ _ _ q66 q128) 3
     have q130 := Mist.Rule.bridge_lr q35 q7 false q85 (Tropic.Step.pos_one Mist.kit)
     have q131 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 25))) (Tropic.Lin.ofGood _ _ true q31 true _ _ q67 q130) 3
     have q132 := Tropic.Lin.plus Mist.kit q36 true q31 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 26)) 3) q129 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 25))) 3) q131
     have q133 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 24))) q127 _ q132
     have q134 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q73 _ q116) _ (Tropic.Lin.plus _ _ _ _ _ q123 _ q133)
     let q136 : ℝ := Tropic.Op.sub Mist.kit q2 q27
     have q141 := fun (q140 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q32 q3 true q108 q140 q107
     have q145 := fun (q142 : ¬Tropic.Good Mist.kit true false q8) => have q143 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q7 q8 1 rfl true) (Tropic.Step.sign_cover _ _ q142) :);
       (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q35 q7 true q85 q143) :)
     have q146 := Tropic.Step.inv_good Mist.kit q13 q16 (@Eq.refl ℝ q16) true false
     have q147 := Tropic.Step.prod_sign _ _ q5 q13 rfl _ false (Classical.byContradiction q103) (@And.left _ _ (@Mist.Abs.basic _ _ _ q4))
     have q148 := Tropic.Step.prod_sign _ _ _ q19 (Tropic.Op.divRow Mist.kit q8 q13) _ _ (Classical.byContradiction q145) (Iff.mpr q146 q147)
     have q149 := Tropic.Step.prod_sign _ _ _ q23 rfl _ false (Classical.byContradiction q141) q148
     have q150 := @Mist.Abs.basic ℂ Complex.instField (World.v w) q4
     have q151 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q27) false false q149 (And.left q150)
     have q153 := fun (q139 : Tropic.Good Mist.kit true true q27) => Tropic.Step.prod_nz Mist.kit q23 q5 q27 (@Eq.refl ℝ q27) q112 q80 (Tropic.Step.sign_zero _ _ q151 q139)
     have q155 := fun (q1 : ¬q2 ≤ q6) => have q138 := (fun (q135 : Tropic.Good Mist.kit true true q136) => have q137 := (@Iff.mpr (q2 ≤ q6) (Tropic.Good Mist.kit true true q136) (Tropic.Op.leSub Mist.kit q2 q27) q135 :); (q1 q137 :) :);
       (Tropic.Lin.finish Mist.kit q36 true q31 true (Tropic.Pack.spot (Nat.pow 67 19)) (@Tropic.spot_intro _ _ 19 _ 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 1)) 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 67 2)) (Tropic.Pack.spot (Nat.pow 67 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 5)) (Tropic.Pack.spot (Nat.pow 67 6)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 7)) (Tropic.Pack.spot (Nat.pow 67 6))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 67 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 0)) (Tropic.Pack.spot (Nat.pow 67 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 9))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 10)) (Tropic.Pack.spot (Nat.pow 67 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 9)))) (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 12)) (Tropic.Pack.spot (Nat.pow 67 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 13)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 14)) (Tropic.Pack.spot (Nat.pow 67 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 67 15)) (Tropic.Pack.spot (Nat.pow 67 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 17)) (Tropic.Pack.spot
          (Nat.pow 67 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 19)) (Tropic.Pack.spot (Nat.pow 67 18))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 67 20))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 2)) (Tropic.Pack.spot (Nat.pow 67 20))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 67 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 22)) (Tropic.Pack.spot (Nat.pow 67 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 21))))) (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 24)) (Tropic.Pack.spot (Nat.pow 67 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 23)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 67 25)) (Tropic.Pack.spot (Nat.pow 67 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 26)))) 3))))) (Tropic.Pack.spot (Nat.pow 67 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 5))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 17)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 24))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 67 26)) 3) (Tropic.Pack.times
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 25))) 3))))) q134 0 (@Tropic.checked _ q36 _ 67 rfl rfl) (Mist.Rule.bridge_s q2 q27 false q138 q153) :)
     exact Classical.byContradiction q155)

end SAV.MX
