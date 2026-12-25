-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaFiniteness.Jets.StampDisk
public import OAI.NumberTheory.ShaFiniteness.Jets.Arc

/-!
## Height of substitution on paths
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC FF Filter Jet

variable {E : Geo} {K : Amb} {P : Pt}

namespace Stamp

variable {x : Stamp E} {j k n : ℕ} {z z' : ℂ}

def Paid (x : Stamp E) (n : ℕ) (z : ℂ) : Prop := x.w.v z ≤ x.M ^ n

lemma Paid.inc (h : x.Paid j z) (hle : j ≤ n) : x.Paid n z :=
  le_trans h (pow_le_pow_right₀ x.one hle)

lemma Paid.raise [NeZero n] (h : x.Paid j z) (hle : j ≤ n*k) :
    (x.boost n).Paid k z := by
  simpa only [Paid,boost_M,boost_w,pow_mul] using h.inc hle

lemma paid_zero : x.Paid n 0 := by
  rw [Paid,map_zero]
  exact pow_nonneg x.pos.le _

lemma Paid.mul (h : x.Paid j z) (h' : x.Paid k z') : x.Paid (j+k) (z*z') := by
  rw [Paid,map_mul,pow_add]
  exact mul_le_mul h h' (x.w.v.nonneg _) (pow_nonneg x.pos.le _)

lemma paid_pow (h : x.w.v z ≤ x.M) (n) : x.Paid n (z ^ n) := by
  rw [Paid,map_pow]
  exact pow_le_pow_left₀ (x.w.v.nonneg _) h _

lemma loss (x : Stamp E) (n) : x.w.loss (n:ℕ) ≤ x.M ^ n := by
  have h : (n:ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  rcases x.w.loss_cases n with ⟨h₁,h₂⟩|⟨h₁,-⟩
  · rw [h₁]; exact h.trans (pow_le_pow_left₀ (by norm_num) (by (set_option backward.isDefEq.respectTransparency false in
                                                                have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                have q3 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log (RankCircuits.Mist.Rule.nat 2)) (Real.log x.M)
                                                                let q4 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log (RankCircuits.Mist.Rule.nat 2)) (Real.log x.M)
                                                                let q5 := Geo.slack E x.w
                                                                let q6 := World.loss x.w 2
                                                                have q7 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                  ({ base := 17, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                       (fun h => q4) fun h => Real.log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => Real.log (RankCircuits.Mist.Rule.nat 2)) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q5) (Real.log x.M))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q5) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q5))
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log q6) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log
                                                                  (RankCircuits.Mist.Rule.nat 2)))) }) 0 q4 17 rfl rfl
                                                                have q8 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                  ({ base := 17, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                       (fun h => q4) fun h => Real.log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => Real.log (RankCircuits.Mist.Rule.nat 2)) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q5) (Real.log x.M))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q5) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q5))
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log q6) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log
                                                                  (RankCircuits.Mist.Rule.nat 2)))) }) 1 (Real.log x.M) 17 rfl rfl
                                                                have q9 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                  ({ base := 17, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                       (fun h => q4) fun h => Real.log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => Real.log (RankCircuits.Mist.Rule.nat 2)) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q5) (Real.log x.M))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q5) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q5))
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log q6) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log
                                                                  (RankCircuits.Mist.Rule.nat 2)))) }) 2 (Real.log (RankCircuits.Mist.Rule.nat 2)) 17 rfl rfl
                                                                have q10 := RankCircuits.Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 q3
                                                                have q11 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q5) (Real.log x.M)
                                                                have q12 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 3 _ 17 rfl rfl) _ _ q8 _ _ (@RankCircuits.Tropic.spot_intro _ _ 4 _ 17 rfl rfl) q11
                                                                have q13 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q10) _ q12
                                                                have q14 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q6) (Real.log q5)
                                                                have q15 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                  ({ base := 17, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                       (fun h => q4) fun h => Real.log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => Real.log (RankCircuits.Mist.Rule.nat 2)) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q5) (Real.log x.M))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q5) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q5))
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log q6) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log
                                                                  (RankCircuits.Mist.Rule.nat 2)))) }) 5 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q5)) 17 rfl rfl
                                                                have q16 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                  ({ base := 17, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                       (fun h => q4) fun h => Real.log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => Real.log (RankCircuits.Mist.Rule.nat 2)) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q5) (Real.log x.M))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q5) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q5))
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log q6) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log
                                                                  (RankCircuits.Mist.Rule.nat 2)))) }) 4 (Real.log q5) 17 rfl rfl
                                                                have q17 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                  ({ base := 17, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                       (fun h => q4) fun h => Real.log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => Real.log (RankCircuits.Mist.Rule.nat 2)) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q5) (Real.log x.M))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q5) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q5))
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log q6) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log
                                                                  (RankCircuits.Mist.Rule.nat 2)))) }) 6 (Real.log q6) 17 rfl rfl
                                                                have q18 := RankCircuits.Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ q17 q14
                                                                have q19 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Mist.Rule.nat 2))
                                                                have q20 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 7 _ 17 rfl rfl) _ _ q9 _ _ q17 q19
                                                                have q21 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q18 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q20)
                                                                have q22 := RankCircuits.Tropic.Lin.ofZero _ _ true q4 _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q13 _ q21)
                                                                have q24 := RankCircuits.Tropic.Op.eqSub RankCircuits.Mist.kit q6 (RankCircuits.Mist.Rule.nat 2)
                                                                have q26 := Iff.refl (¬RankCircuits.Mist.Ultra (World.v x.w))
                                                                have q28 := fun (q25 : ¬(q6 = 2 ∧ ¬RankCircuits.Mist.Ultra (World.v x.w))) => have q27 := (And.right (@RankCircuits.Tropic.Op.orElim _ _ (@World.loss_cases _ _) q25) :);
                                                                  (Iff.mp q26 h₂ q27 :)
                                                                have q29 := @Iff.mp (q6 = 2) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6
                                                                  (RankCircuits.Mist.Rule.nat 2))) q24 (And.left (Classical.byContradiction q28))
                                                                have q30 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q6 q5
                                                                have q31 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 q5)) q30 (@And.right _ _
                                                                  (@Geo.slack_basic E _))
                                                                have q34 := fun (q23 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q5) => have q32 := (RankCircuits.Mist.Rule.bridge_nn q6 q5 true q31 q23 :);
                                                                  (RankCircuits.Mist.Rule.bridge_np q6 (RankCircuits.Mist.Rule.nat 2) false (RankCircuits.Tropic.Step.of_zero _ _ false q29) (RankCircuits.Mist.Rule.pos_nat 0) q32 :)
                                                                have q35 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q5 x.M
                                                                have q36 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q5 x.M)) q35 (@slack E x)
                                                                have q37 := RankCircuits.Mist.Rule.bridge_lr q5 x.M false q36 q34
                                                                have q38 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                  ({ base := 17, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                       (fun h => q4) fun h => Real.log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => Real.log (RankCircuits.Mist.Rule.nat 2)) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q5) (Real.log x.M))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q5) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q5))
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log q6) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log
                                                                  (RankCircuits.Mist.Rule.nat 2)))) }) 3 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q5) (Real.log x.M)) 17 rfl rfl
                                                                have q39 := RankCircuits.Tropic.Lin.ofGood _ _ true q4 true _ _ q38 q37
                                                                have q40 := RankCircuits.Tropic.Lin.plus _ _ _ _ _ q22 (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 17 3))) q39
                                                                have q41 := RankCircuits.Mist.Rule.bridge_np q6 (RankCircuits.Mist.Rule.nat 2) false (RankCircuits.Tropic.Step.of_zero _ _ false q29) (RankCircuits.Mist.Rule.pos_nat 0)
                                                                have q42 := RankCircuits.Mist.Rule.bridge_lr q6 q5 false q31 q41
                                                                have q43 := RankCircuits.Tropic.Lin.ofGood _ _ true q4 true _ _ q15 q42
                                                                have q44 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                  ({ base := 17, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0
                                                                       (fun h => q4) fun h => Real.log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => Real.log (RankCircuits.Mist.Rule.nat 2)) fun h =>
                                                                       RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q5) (Real.log x.M))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q5) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q5))
                                                                  (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log q6) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log
                                                                  (RankCircuits.Mist.Rule.nat 2)))) }) 7 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Mist.Rule.nat 2))) 17 rfl rfl
                                                                have q45 := RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log
                                                                  (RankCircuits.Mist.Rule.nat 2))) false (RankCircuits.Mist.Rule.bridge_eq _ _ q29)
                                                                have q46 := RankCircuits.Tropic.Lin.ofGood _ _ _ q4 _ _ _ q44 q45
                                                                have q47 := RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 17 5))) q43 (RankCircuits.Tropic.Pack.spot
                                                                  (Nat.pow 17 7)) q46
                                                                have q49 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2) x.M
                                                                have q56 := fun (q52 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true x.M) => have q53 := (RankCircuits.Mist.Rule.bridge_nn q5 x.M true q36 q52 :);
                                                                  have q54 := (RankCircuits.Mist.Rule.bridge_nn q6 q5 true q31 q53 :);
                                                                  (RankCircuits.Mist.Rule.bridge_np q6 (RankCircuits.Mist.Rule.nat 2) false (RankCircuits.Tropic.Step.of_zero _ _ false q29) (RankCircuits.Mist.Rule.pos_nat 0) q54 :)
                                                                have q59 := fun (q1 : ¬2 ≤ x.M) => have q51 := (fun (q48 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                  (RankCircuits.Mist.Rule.nat 2) x.M)) => have q50 := (@Iff.mpr (2 ≤ x.M) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true
                                                                  (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Mist.Rule.nat 2) x.M)) q49 q48 :); (q1 q50 :) :); have q57 := (RankCircuits.Mist.Rule.bridge_s
                                                                  (RankCircuits.Mist.Rule.nat 2) x.M false q51 q56 :);
                                                                  (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit ({ base := 17, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 3 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1
                                                                                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => q4) fun h => Real.log x.M)
                                                                                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2 (fun h => Real.log (RankCircuits.Mist.Rule.nat 2)) fun h =>
                                                                                                                             RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q5) (Real.log x.M)))
                                                                                                                             (RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h =>
                                                                     Real.log q5) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log q5)) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h =>
                                                                     Real.log q6) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q6) (Real.log (RankCircuits.Mist.Rule.nat 2)))) }) true q4 true
                                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 17 0)) (@RankCircuits.Tropic.spot_intro _ _ 0 _ 17 rfl rfl) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 17 0)) (RankCircuits.Tropic.Pack.spot (Nat.pow 17 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                     (Nat.pow 17 2))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 17 3)) (RankCircuits.Tropic.Pack.spot
                                                                     (Nat.pow 17 1))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 17 4))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                     (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 17 5)) (RankCircuits.Tropic.Pack.spot (Nat.pow 17 4))) (RankCircuits.Tropic.Pack.swap
                                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 17 6)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 17 7)) (RankCircuits.Tropic.Pack.spot (Nat.pow 17 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot
                                                                     (Nat.pow 17 6))))))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 17 3)))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap
                                                                     (RankCircuits.Tropic.Pack.spot (Nat.pow 17 5))) (RankCircuits.Tropic.Pack.spot (Nat.pow 17 7)))) (RankCircuits.Tropic.Lin.plus _ _ _ _ _ q40 _ q47) 0
                                                                     (@RankCircuits.Tropic.checked _ _ _ 17 rfl rfl) q57 :)
                                                                exact Classical.byContradiction q59)) _)
  · rw [h₁]; exact one_le_pow₀ x.one

lemma paid_sum {f : Fin k → ℂ} (h : ∀ i, x.Paid n (f i)) :
    x.Paid (k+n) (∑ i, f i) := by
  apply (x.w.v_sum _ _ (pow_nonneg x.pos.le n) (fun i _ => h i)).trans
  rw [Finset.card_univ,Fintype.card_fin,pow_add]
  exact mul_le_mul_of_nonneg_right (x.loss _) (pow_nonneg x.pos.le _)

def Ready (x : Stamp E) (L : Chart E P) :=
  (x.disk P).half.Holds L.t x.M ∧ (x.disk P).half.Price L (x.M^47)

variable {L M : Chart E P} {f : FF E}

lemma Ready.jet (h : x.Ready L) (hf : (x.disk P).half.Holds f (x.M^n)) (i : Fin k) :
    x.Paid (n+47*k) (cf i ((L.jet k).get f)) := by
  apply (hf.cauchy h.2 i).trans
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ x.one (by omega)

lemma Ready.change_pow (hL : x.Ready L) (hM : x.Ready M) (i j : Fin k) :
    x.Paid (48*k) (cf i (L.changeParam M k (ind ^ j.val))) := by
  rw [Chart.change_pow]
  exact (hM.jet (hL.1.pow _) i).inc (by omega)
lemma Ready.change (hL : x.Ready L) (hM : x.Ready M)
    {p : Jet k ℂ} (hp : ∀ i, x.Paid n (cf i p)) (i) :
    x.Paid (n+49*k) (cf i (L.changeParam M k p)) := by
  rw [expand p, map_sum,map_sum,show n+49*k = k+(n+48*k) by omega]
  apply paid_sum
  intro j
  rw [map_mul,← Jet.algebraMap_eq, AlgEquiv.commutes, Jet.algebraMap_eq,cf_con_mul]
  exact (hp j).mul (hL.change_pow hM i j)

/-- Cauchy-type estimate on readings along a path (uniform in both jet lengths). -/
def Funded (x : Stamp E) (a : Option (Arc E K)) :=
  ∀ {P f n}, (x.disk P).half.Holds f (x.M^n) → ∀ {k} (i : Fin k),
    x.Paid (n+96*k) (cf i ((along P a k).get f))

variable {a : Option (Arc E K)}

lemma Funded.move (h : x.Funded a) (hf : (x.disk P).Holds f (x.M^n)) (i : Fin j) (r : Fin k) :
    x.Paid (n+46*j+96*k) (cf r (cf i (((along P a k).move j).get f))) := by
  rw [Read.cf_move (along P a k) (hf.reg (x.disk P).mem)]
  apply h
  apply (hf.moving x.tiny i).mono
  rw [pow_add,pow_mul,Stamp.radius]
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ (by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (Geo.slack E x.w) 14) (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit
                              (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                            have q3 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit (Geo.slack E x.w) (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit (Geo.slack E x.w) 14) 7 rfl
                            have q4 := @Eq.refl ℝ (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)))
                            have q5 := RankCircuits.Tropic.Step.inv_good _ _ _ q4 true false
                            have q6 := @Eq.refl ℝ (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))
                            have q7 := RankCircuits.Tropic.Step.inv_good _ _ _ q6 true false
                            have q8 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit x.M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32) 16 rfl
                            have q9 := RankCircuits.Tropic.Step.prod_sign _ _ _ _ q2 false _ q3 (Iff.mpr q5 (Iff.mpr q7 q8))
                            have q10 := fun (q1 : (¬0 ≤ Geo.slack E x.w ^ 14 / (x.M ^ 32)⁻¹ :)) => q1 q9
                            exact Classical.byContradiction q10)) (show _ ≤ x.M ^ 46 by (set_option backward.isDefEq.respectTransparency false in
                                                                                         let q2 := Geo.slack E x.w
                                                                                         let q3 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit q2 14
                                                                                         let q4 : ℝ := RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)
                                                                                         let q5 : ℝ := RankCircuits.Tropic.Op.div RankCircuits.Mist.kit q3 q4
                                                                                         let q6 := Real.log q5
                                                                                         let q7 : ℝ := RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 46
                                                                                         let q8 : ℝ := RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q6 (Real.log q7)
                                                                                         have q9 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                                           ({ base := 169, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h =>
                                                                                                Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                                (fun h => Real.log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q4) fun h =>
                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log
                                                                                           (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6))
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7)
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2)
                                                                                           (Real.log x.M)))) }) 0 (Real.log q3) 169 rfl rfl
                                                                                         have q10 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                                           ({ base := 169, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h =>
                                                                                                Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                                (fun h => Real.log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q4) fun h =>
                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log
                                                                                           (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6))
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7)
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2)
                                                                                           (Real.log x.M)))) }) 1 (Real.log q2) 169 rfl rfl
                                                                                         have q11 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q9 _ _ q10 _ _ (RankCircuits.Mist.Rule.log_pow q2 14)
                                                                                         have q12 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                                           ({ base := 169, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h =>
                                                                                                Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                                (fun h => Real.log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q4) fun h =>
                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log
                                                                                           (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6))
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7)
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2)
                                                                                           (Real.log x.M)))) }) 2 (Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) 169 rfl rfl
                                                                                         have q13 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                                           ({ base := 169, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h =>
                                                                                                Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                                (fun h => Real.log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q4) fun h =>
                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log
                                                                                           (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6))
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7)
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2)
                                                                                           (Real.log x.M)))) }) 3 (Real.log x.M) 169 rfl rfl
                                                                                         have q14 := RankCircuits.Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ (RankCircuits.Mist.Rule.log_pow x.M 32)
                                                                                         have q15 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q11) _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q14)
                                                                                         have q16 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _
                                                                                           (@RankCircuits.Tropic.spot_intro _ _ 4 _ 169 rfl rfl) _ _ q12 _ _ (@RankCircuits.Tropic.spot_intro _ _ 5 _ 169 rfl rfl)
                                                                                           (@RankCircuits.Mist.Rule.log_inv _)) _ (@RankCircuits.Tropic.Lin.rzNeg _ _ _ (@RankCircuits.Tropic.Lin.radd _ _ _ _
                                                                                           (@RankCircuits.Tropic.spot_intro _ _ 6 _ 169 rfl rfl) _ _ (@RankCircuits.Tropic.spot_intro _ _ 4 _ 169 rfl rfl) _ _
                                                                                           (@RankCircuits.Tropic.spot_intro _ _ 5 _ 169 rfl rfl) (@RankCircuits.Mist.Rule.log_inv q4)))
                                                                                         have q17 := RankCircuits.Tropic.Lin.radd _ _ _ _ q9 _ _ (@RankCircuits.Tropic.spot_intro _ _ 6 _ 169 rfl rfl) _ _
                                                                                           (@RankCircuits.Tropic.spot_intro _ _ 7 _ 169 rfl rfl) rfl
                                                                                         have q18 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                                           ({ base := 169, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h =>
                                                                                                Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                                (fun h => Real.log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q4) fun h =>
                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log
                                                                                           (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6))
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7)
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2)
                                                                                           (Real.log x.M)))) }) 8 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log
                                                                                           (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6) 169 rfl rfl
                                                                                         have q19 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                                           ({ base := 169, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h =>
                                                                                                Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                                (fun h => Real.log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q4) fun h =>
                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log
                                                                                           (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6))
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7)
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2)
                                                                                           (Real.log x.M)))) }) 9 q6 169 rfl rfl
                                                                                         have q20 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                                           ({ base := 169, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h =>
                                                                                                Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                                (fun h => Real.log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q4) fun h =>
                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log
                                                                                           (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6))
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7)
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2)
                                                                                           (Real.log x.M)))) }) 7 (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log
                                                                                           (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) 169 rfl rfl
                                                                                         have q21 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log
                                                                                           (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6
                                                                                         have q22 := RankCircuits.Tropic.Lin.radd _ _ _ _ q18 _ _ q19 _ _ q20 q21
                                                                                         have q23 := RankCircuits.Tropic.Lin.rzPlus _ _ _ q17 _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q22)
                                                                                         have q24 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit q6 (Real.log q7)
                                                                                         have q25 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 11 q8 169 rfl rfl) _ _
                                                                                           (@RankCircuits.Tropic.spot_intro _ _ 10 _ 169 rfl rfl) _ _ q19 q24
                                                                                         have q26 := RankCircuits.Tropic.Op.subRow RankCircuits.Mist.kit (Real.log q2) (Real.log x.M)
                                                                                         have q27 := RankCircuits.Tropic.Lin.radd _ _ _ _ (@RankCircuits.Tropic.spot_intro _ _ 12 _ 169 rfl rfl) _ _ q13 _ _ q10 q26
                                                                                         have q28 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzNeg _ _ _ q25) _ (RankCircuits.Tropic.Lin.rzTimes _ _ _ q27 14)
                                                                                         have q29 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (@RankCircuits.Tropic.Lin.rscale _ _ _ _
                                                                                           (@RankCircuits.Tropic.spot_intro _ _ 10 _ 169 rfl rfl) _ _ q13 1 46 (@RankCircuits.Mist.Rule.log_pow _ 46)) _ q28
                                                                                         have q30 := RankCircuits.Tropic.Lin.rzPlus _ _ _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q15 _ q16) _ (RankCircuits.Tropic.Lin.rzPlus _ _ _ q23 _ q29)
                                                                                         have q31 := RankCircuits.Tropic.Op.divRow RankCircuits.Mist.kit q3 q4
                                                                                         have q34 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q5 q7
                                                                                         have q37 := RankCircuits.Tropic.Step.pow_even RankCircuits.Mist.kit x.M q7 23 rfl
                                                                                         have q44 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2
                                                                                         have q45 := @Iff.mp (1 ≤ q2) (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                           (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2)) q44 (@And.left _ _ (@Geo.slack_basic E _))
                                                                                         have q47 := fun (q43 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q2) => have q46 := (RankCircuits.Mist.Rule.bridge_nn
                                                                                           (RankCircuits.Tropic.Step.one RankCircuits.Mist.kit) q2 true q45 q43 :); (RankCircuits.Tropic.Step.pos_one _ q46 :)
                                                                                         have q48 := RankCircuits.Tropic.Op.leSub RankCircuits.Mist.kit q2 x.M
                                                                                         have q49 := @Iff.mp _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q2 x.M)) q48
                                                                                           (@slack E x)
                                                                                         have q50 := RankCircuits.Mist.Rule.bridge_lr q2 x.M false q49 q47
                                                                                         have q51 := RankCircuits.Tropic.spot_intro RankCircuits.Mist.kit
                                                                                           ({ base := 169, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h =>
                                                                                                Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                                (fun h => Real.log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q4) fun h =>
                                                                                                RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log
                                                                                           (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6))
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7)
                                                                                           (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2)
                                                                                           (Real.log x.M)))) }) 12 (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2) (Real.log x.M)) 169 rfl rfl
                                                                                         have q52 := RankCircuits.Tropic.Lin.ofGood _ _ true q8 true _ _ q51 q50
                                                                                         have q53 := RankCircuits.Tropic.Lin.times _ _ _ _ (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 169 12))) q52 14
                                                                                         have q57 := RankCircuits.Tropic.Step.inv_good _ _ _ (@Eq.refl ℝ q4) false false
                                                                                         have q58 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit x.M (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32) 31 rfl
                                                                                         have q59 := RankCircuits.Tropic.Step.pow_zero_link RankCircuits.Mist.kit x.M q7 45 rfl
                                                                                         have q62 := @Eq.refl ℝ (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4)
                                                                                         have q63 := RankCircuits.Tropic.Step.inv_good RankCircuits.Mist.kit q4 (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4) q62 false false
                                                                                         have q70 := fun (q1 : (¬q2 ^ 14 / (x.M ^ 32)⁻¹ ≤ x.M ^ 46 :)) => have q36 := (fun (q33 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true
                                                                                           (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q5 q7)) => have q35 := (@Iff.mpr _ (RankCircuits.Tropic.Good RankCircuits.Mist.kit true true
                                                                                           (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit q5 q7)) q34 q33 :); (q1 q35 :) :); have q40 := (fun
                                                                                           (q32 : RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q5) =>
                                                                                           have q38 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q5 true q32 :); (RankCircuits.Mist.Rule.bridge_pn q5 q7 false q36 q37 q38 :) :);
                                                                                           have q41 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit (RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                           (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6) false
                                                                                           (RankCircuits.Mist.Rule.log_mul _ _ _ q31 q40) :); have q42 := (RankCircuits.Tropic.Lin.ofGood _ _ _ q8 _ _ _ q18 q41 :);
                                                                                           have q54 := (RankCircuits.Tropic.Lin.plus _ _ _ _ (RankCircuits.Tropic.Pack.spot (Nat.pow 169 8)) q42 _ q53 :);
                                                                                           have q55 := (RankCircuits.Tropic.Lin.plus _ _ _ _ _ (RankCircuits.Tropic.Lin.ofZero _ _ true q8 _ q30) _ q54 :); have q67 := (fun
                                                                                           (q56 : RankCircuits.Tropic.Good RankCircuits.Mist.kit true true q7) => have q60 := (@Iff.mp
                                                                                           (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false q7) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false x.M) q59
                                                                                           (RankCircuits.Tropic.Step.sign_zero _ _ q37 q56) :); have q61 := (@Iff.mpr (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false
                                                                                           (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32)) (RankCircuits.Tropic.Good RankCircuits.Mist.kit false false x.M) q58 q60 :);
                                                                                           have q64 := (RankCircuits.Tropic.Step.prod_right _ q3 _ q5 q31 (Iff.mpr q63 (Iff.mpr q57 q61)) :);
                                                                                           have q65 := (RankCircuits.Tropic.Step.of_zero RankCircuits.Mist.kit q5 true q64 :); (RankCircuits.Mist.Rule.bridge_pn q5 q7 false q36 q37 q65 :) :);
                                                                                           have q68 := (RankCircuits.Mist.Rule.bridge_s q5 q7 false q36 q67 :);
                                                                                           (RankCircuits.Tropic.Lin.finish RankCircuits.Mist.kit
                                                                                              ({ base := 169, env := RankCircuits.Tropic.fork RankCircuits.Mist.kit 5 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 2
                                                                                                   (RankCircuits.Tropic.fork RankCircuits.Mist.kit 0 (fun h => Real.log q3) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 1 (fun h =>
                                                                                                   Real.log q2) fun h => Real.log (RankCircuits.Tropic.Op.pow RankCircuits.Mist.kit x.M 32))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 3
                                                                                                   (fun h => Real.log x.M) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 4 (fun h => Real.log q4) fun h =>
                                                                                                   RankCircuits.Tropic.Step.zero RankCircuits.Mist.kit))) (RankCircuits.Tropic.fork RankCircuits.Mist.kit 8
                                                                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 6 (fun h => Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))
                                                                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 7 (fun h => RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log
                                                                                              (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit
                                                                                              (RankCircuits.Tropic.Op.add RankCircuits.Mist.kit (Real.log q3) (Real.log (RankCircuits.Tropic.Op.inv RankCircuits.Mist.kit q4))) q6))
                                                                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 10 (RankCircuits.Tropic.fork RankCircuits.Mist.kit 9 (fun h => q6) fun h => Real.log q7)
                                                                                              (RankCircuits.Tropic.fork RankCircuits.Mist.kit 11 (fun h => q8) fun h => RankCircuits.Tropic.Op.sub RankCircuits.Mist.kit (Real.log q2)
                                                                                              (Real.log x.M)))) }) true q8 true (RankCircuits.Tropic.Pack.spot (Nat.pow 169 11)) (@RankCircuits.Tropic.spot_intro _ _ 11 _ 169 rfl rfl)
                                                                                              (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                              (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 169 0)) 1)
                                                                                              (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 169 1)) 14))))
                                                                                              (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 169 2)) 1)
                                                                                              (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot (Nat.pow 169 3)) 32)))))
                                                                                              (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 169 4))
                                                                                              (RankCircuits.Tropic.Pack.spot (Nat.pow 169 2))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 169 5))))
                                                                                              (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 169 6))
                                                                                              (RankCircuits.Tropic.Pack.spot (Nat.pow 169 4))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 169 5)))))))
                                                                                              (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                              (RankCircuits.Tropic.Pack.spot (Nat.pow 169 0)) (RankCircuits.Tropic.Pack.spot (Nat.pow 169 6))) (RankCircuits.Tropic.Pack.swap
                                                                                              (RankCircuits.Tropic.Pack.spot (Nat.pow 169 7)))) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                              (RankCircuits.Tropic.Pack.spot (Nat.pow 169 8)) (RankCircuits.Tropic.Pack.spot (Nat.pow 169 9))) (RankCircuits.Tropic.Pack.swap
                                                                                              (RankCircuits.Tropic.Pack.spot (Nat.pow 169 7)))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.times
                                                                                              (RankCircuits.Tropic.Pack.spot (Nat.pow 169 10)) 1) (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.spot
                                                                                              (Nat.pow 169 3)) 46))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                              (RankCircuits.Tropic.Pack.spot (Nat.pow 169 11)) (RankCircuits.Tropic.Pack.spot (Nat.pow 169 10))) (RankCircuits.Tropic.Pack.swap
                                                                                              (RankCircuits.Tropic.Pack.spot (Nat.pow 169 9))))) (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.plus
                                                                                              (RankCircuits.Tropic.Pack.spot (Nat.pow 169 12)) (RankCircuits.Tropic.Pack.spot (Nat.pow 169 3))) (RankCircuits.Tropic.Pack.swap
                                                                                              (RankCircuits.Tropic.Pack.spot (Nat.pow 169 1)))) 14))))) (RankCircuits.Tropic.Pack.plus (RankCircuits.Tropic.Pack.spot (Nat.pow 169 8))
                                                                                              (RankCircuits.Tropic.Pack.times (RankCircuits.Tropic.Pack.swap (RankCircuits.Tropic.Pack.spot (Nat.pow 169 12))) 14))) q55 0
                                                                                              (@RankCircuits.Tropic.checked _ _ _ 169 rfl rfl) q68 :)
                                                                                         exact Classical.byContradiction q70)) _).trans
      (pow_le_pow_right₀ (one_le_pow₀ x.one) i.isLt.le))
    (pow_nonneg x.pos.le _)

end Stamp
open Stamp

namespace Postage

variable [NumberField K]

lemma ready {L : Chart E P} (h : L.Based K) :
    ∀ᶠ x in postage E, x.Ready L := chart h

lemma funded (a : Option (Arc E K)) :
    ∀ᶠ x in postage E, x.Funded a := by
  cases a with
  | none =>
    refine Eventually.of_forall ?_
    intro x P f n hf k i
    rw [along,Read.constantAt_get,Jet.algebraMap_eq,cf_con]
    split
    · exact Paid.inc hf.center (by omega)
    · exact paid_zero
  | some a =>
    filter_upwards [ready a.hL, ready a.hM, ready (Chart.based_std a.hL.point)] with x hL hM hS
    intro P f n hf k i
    rw [along, Read.atPoint_get, Arc.read_get,
      show n+96*k = n+47*k+49*k by omega]
    apply hM.change hS
    intro r
    apply hL.jet
    exact hf.shift _ (by simp [Disk.mem_iff])

end Postage
end OAI.NumberTheory.ShaFiniteness.Jets
