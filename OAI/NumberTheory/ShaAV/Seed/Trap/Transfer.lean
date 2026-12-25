-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Seed.Trap.Frame
public import OAI.NumberTheory.ShaAV.Seed.Ram.Continuation
public import OAI.NumberTheory.ShaAV.Metric.API
import OAI.NumberTheory.ShaAV.Seed.Trap.Continue
import OAI.NumberTheory.ShaAV.Metric.Group

/-!
# Transfer under multiplication maps of arbitrary size

An approximate continuation on the valuation ring induces an approximate
homomorphism on points of X:

* Use `continue_graph` to see that, applying φ to the frames of x,y,x+y,
  we are close to those of some x',y',x'+y'.
* The relation "φ(frame x) is close to frame x'" thus gives a well-defined
  homomorphism (on points over our field) to points modulo the subgroup of
  points of small invariant distance to 0 (with suitably increased threshold).
* Hence φ(frame (m•x+b)) is close to frame (m•x'+b) for any m, b over the base.
-/

noncomputable section
namespace SAV.Trap

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

section Add

variable (X : AV) (w : World) (K L : Amb) (φ : ℂ → ℂ)

/-- Approximate continuation compatible with multiplication and translation. -/
@[expose] public def Carries (δ : ℝ) : Prop :=
  ∀ x, X.Rat L x → ∃ y : X,
    w.sup (φ ∘ frame X w x - frame X w y) < δ ∧
    ∀ (m : ℕ) (b : X), X.Rat K b →
      w.sup (φ ∘ frame X w (m • x + b) - frame X w (m • y + b)) < δ

variable {K L} {r δ : ℝ}

private def Close (r : ℝ) (x y : X) : Prop :=
  w.sup (φ ∘ frame X w x - frame X w y) < r

private theorem carries [Mist.Ultra w.v] [MetricKit] [X.Standard] [X.Algebraic]
    (d : X.Defined K) (hL : K ≤ L) (fix : ∀ z ∈ K, φ z = z)
    (hr : 0 < r) (hδ : X.slack w * r ≤ δ)
    (add : ∀ x y, X.Rat L x → X.Rat L y → ∃ a b,
      Close X w φ r x a ∧ Close X w φ r y b ∧ Close X w φ r (x+y) (a+b)) :
    Carries X w K L φ δ := by
  let R := Close X w φ r
  have uniq {x a b} (ha : R x a) (hb : R x b) : X.gap w a b < δ := by
    have : X.chord w a b < r := by
      rw [← frame_dist]
      exact tri w (by rw [w.sup_sub_comm]; exact ha) hb
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2 qi3 qi4
     let q2 := AV.gap X w a b
     let q3 := Real.log q2
     let q4 := PV.chord X.toPV w a b
     let q5 := Real.log q4
     let q6 : ℝ := Tropic.Op.sub Mist.kit (Real.log r) q5
     let q7 := (AV.slack X).toFun w
     let q8 := Real.log q7
     let q9 : ℝ := Tropic.Op.add Mist.kit q8 (Real.log r)
     let q10 : ℝ := Tropic.Op.mul Mist.kit q7 r
     let q11 := Real.log q10
     let q12 : ℝ := Tropic.Op.sub Mist.kit q9 q11
     let q13 : ℝ := Tropic.Op.add Mist.kit q8 q5
     let q14 : ℝ := Tropic.Op.mul Mist.kit q7 q4
     let q15 := Real.log q14
     let q16 : ℝ := Tropic.Op.sub Mist.kit q13 q15
     let q17 : (Tropic.Basis Mist.kit) := { base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log δ) q3) (Tropic.fork Mist.kit 1 (fun h => q3) fun h =>
                                              Real.log δ)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q6) fun h => q5) (Tropic.fork Mist.kit 5 (fun h => Real.log r) fun h => q8))) (Tropic.fork Mist.kit 10
       (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => q9) fun h => q12) (Tropic.fork Mist.kit 9 (fun h => q11) fun h => Tropic.Op.sub Mist.kit q11 (Real.log δ))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => q13)
       fun h => q16) (Tropic.fork Mist.kit 13 (fun h => q15) fun h => Tropic.Op.sub Mist.kit q3 q15))) }
     have q18 := Tropic.spot_intro Mist.kit q17 0 (Tropic.Op.sub Mist.kit (Real.log δ) q3) 31 rfl rfl
     have q19 := Tropic.spot_intro Mist.kit q17 2 (Real.log δ) 31 rfl rfl
     have q20 := Tropic.Lin.radd _ _ _ _ q18 _ _ (Tropic.spot_intro Mist.kit q17 1 q3 31 rfl rfl) _ _ q19 (Tropic.Op.subRow Mist.kit (Real.log δ) q3)
     have q21 := Tropic.spot_intro Mist.kit q17 5 (Real.log r) 31 rfl rfl
     have q22 := Tropic.Lin.radd Mist.kit q17 q6 (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.spot_intro Mist.kit q17 3 q6 31 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 31 4)) (Tropic.spot_intro Mist.kit q17 4 q5 31 rfl rfl) (Real.log r)
       (Tropic.Pack.spot (Nat.pow 31 5)) q21 (Tropic.Op.subRow Mist.kit (Real.log r) q5)
     have q23 := Tropic.Lin.rzNeg Mist.kit q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))) q22
     have q24 := Tropic.Lin.radd Mist.kit q17 q12 (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.spot_intro Mist.kit q17 8 q12 31 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.spot_intro Mist.kit q17 9 q11 31 rfl rfl) q9
       (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.spot_intro Mist.kit q17 7 q9 31 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q11)
     have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 6 q8 31 rfl rfl) _ _ q21 _ _ (Tropic.spot_intro Mist.kit q17 7 q9 31 rfl rfl) rfl
     have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ q24
     have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q20 _ q23) _ q26
     have q28 := Tropic.Lin.radd Mist.kit q17 q16 (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.spot_intro Mist.kit q17 12 q16 31 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.spot_intro Mist.kit q17 13 q15 31 rfl rfl) q13
       (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.spot_intro Mist.kit q17 11 q13 31 rfl rfl) (Tropic.Op.subRow Mist.kit q13 q15)
     have q29 := Tropic.Lin.rzNeg Mist.kit q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11)))) q28
     have q30 := Tropic.spot_intro Mist.kit q17 14 (Tropic.Op.sub Mist.kit q3 q15) 31 rfl rfl
     have q31 := Tropic.Lin.radd _ _ _ _ q30 _ _ (Tropic.spot_intro Mist.kit q17 13 q15 31 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 1 q3 31 rfl rfl) (Tropic.Op.subRow Mist.kit q3 q15)
     have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 6 q8 31 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 4 q5 31 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 11 q13 31 rfl rfl) rfl
     have q33 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q17 10 _ 31 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro Mist.kit q17 9 q11 31 rfl rfl) (Tropic.Op.subRow Mist.kit q11 (Real.log δ))
     have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q33 _ q32) _ (Tropic.Lin.rzPlus _ _ _ q29 _ q31)
     have q35 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q34)
     have q41 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q7
     have q42 := @Iff.mp (1 ≤ q7) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q7)) q41 (Slack.one_le (AV.slack X) w)
     have q44 := fun (q40 : Tropic.Good Mist.kit false false q7) => have q43 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q7 true q42 (Tropic.Step.of_zero Mist.kit q7 true q40) :); (Tropic.Step.pos_one _ q43 :)
     have q48 := fun (q46 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q4)) => have q47 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q4)) (Tropic.Op.leSub Mist.kit r q4) q46 :);
       (Iff.mp (Tropic.Op.ltNot Mist.kit q4 r) this q47 :)
     have q50 := fun (q45 : Tropic.Good Mist.kit false false r) => Mist.Rule.bridge_pn r q4 false q48 (PV.chord_nonneg X.toPV w a b) (Tropic.Step.of_zero Mist.kit r true q45)
     have q52 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q53 := Mist.Rule.eq_sign _ (Tropic.Step.one Mist.kit) false (@World.loss_ultra _ qi1 2)
     let q55 := World.loss w 2
     have q56 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q55)) (Tropic.Op.leSub Mist.kit q4 q55) (PV.chord_le X.toPV w a b)
     have q58 := fun (q54 : ¬Tropic.Good Mist.kit true false q55) => Mist.Rule.bridge_np q4 q55 true q56 q54 (PV.chord_nonneg X.toPV w a b)
     have q59 := @Iff.mp (Tropic.Good Mist.kit true false q55) (Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) q53 (Classical.byContradiction q58)
     have q61 := fun (q51 : ¬Tropic.Good Mist.kit true false q7) => Mist.Rule.bridge_np (Tropic.Step.one Mist.kit) q7 true q42 q51 q59
     have q64 := fun (q62 : ¬Tropic.Good Mist.kit true false r) => Mist.Rule.bridge_pn r q4 false q48 (PV.chord_nonneg X.toPV w a b) (Tropic.Step.sign_cover _ _ q62)
     have q65 := Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Classical.byContradiction q61) (Classical.byContradiction q64)
     have q66 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 δ)) (Tropic.Op.leSub Mist.kit q10 δ) hδ
     have q69 := fun (q39 : Tropic.Good Mist.kit true true δ) => have q67 := (Tropic.Step.sign_zero _ _ q65 (Mist.Rule.bridge_nn q10 δ true q66 q39) :); (Tropic.Step.prod_nz Mist.kit q7 r q10 rfl q44 q50 q67 :)
     have q71 := Tropic.Step.prod_nz Mist.kit q7 r q10 rfl q44 q50
     have q72 := Tropic.Step.of_zero Mist.kit q12 true (Mist.Rule.log_mul _ _ _ rfl q71)
     have q73 := Tropic.Lin.ofGood Mist.kit q17 true q6 true q12 (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.spot_intro Mist.kit q17 8 q12 31 rfl rfl) q72
     have q77 := fun (q75 : Tropic.Good Mist.kit true true q10) => Tropic.Step.prod_nz Mist.kit q7 r q10 rfl q44 q50 (Tropic.Step.sign_zero _ _ q65 q75)
     have q78 := Tropic.spot_intro Mist.kit q17 10 (Tropic.Op.sub Mist.kit q11 (Real.log δ)) 31 rfl rfl
     have q79 := Tropic.Lin.ofGood _ _ true q6 true _ _ q78 (Mist.Rule.bridge_lr q10 δ false q66 q77)
     have q82 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q14)) (Tropic.Op.leSub Mist.kit q2 q14) (@AV.gap_le_chord _ w qi2 qi3 qi4 a b)
     have q105 := fun (q1 : ¬q2 < δ) => have q37 := (fun (q36 : ¬Tropic.Op.le Mist.kit δ q2) => q1 (Iff.mpr (Tropic.Op.ltNot Mist.kit q2 δ) q36) :); have q38 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit δ q2))
       (Tropic.Op.leSub Mist.kit δ q2) (Classical.byContradiction q37) :); have q70 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q18 (Mist.Rule.bridge_lr δ q2 false q38 q69) :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 31 0))) q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))) q73 :); have q86 := (fun (q80 : Tropic.Good Mist.kit false false q4) => have q81 := (Tropic.Step.prod_sign _ _ _ q14 rfl _ _
       (Classical.byContradiction q61) (Tropic.Step.of_zero Mist.kit q4 true q80) :); have q83 := (Mist.Rule.bridge_nn δ q2 true q38 (Mist.Rule.bridge_nn q2 q14 true q82 q81) :); have q84 := (Tropic.Step.sign_zero _ _ q65
       (Mist.Rule.bridge_nn q10 δ true q66 q83) :); (Tropic.Step.prod_nz Mist.kit q7 r q10 rfl q44 q50 q84 :) :); have q87 := (Tropic.Step.prod_nz Mist.kit q7 q4 q14 rfl q44 q86 :); have q88 := (Tropic.Step.of_zero Mist.kit q16 false
       (Mist.Rule.log_mul _ _ _ rfl q87) :); have q89 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro Mist.kit q17 12 q16 31 rfl rfl) q88 :); have q93 := (fun (q90 : Tropic.Good Mist.kit true true q2) =>
       have q91 := (Mist.Rule.bridge_nn q10 δ true q66 (Mist.Rule.bridge_nn δ q2 true q38 q90) :); (Tropic.Step.prod_nz Mist.kit q7 r q10 rfl q44 q50 (Tropic.Step.sign_zero _ _ q65 q91) :) :);
       have q94 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q30 (Mist.Rule.bridge_lr q2 q14 false q82 q93) :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 12)) q89 (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 14))) q94 :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) q79 _ q95 :); have q97 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q35 _ q74) _ q96 :);
       have q103 := (fun (q98 : Tropic.Good Mist.kit true true q4) => have q99 := (Tropic.Step.prod_sign _ _ _ q14 rfl _ _ (Classical.byContradiction q61) q98 :); have q100 := (Mist.Rule.bridge_nn δ q2 true q38
       (Mist.Rule.bridge_nn q2 q14 true q82 q99) :); have q101 := (Tropic.Step.sign_zero _ _ q65 (Mist.Rule.bridge_nn q10 δ true q66 q100) :); (Tropic.Step.prod_nz Mist.kit q7 r q10 rfl q44 q50 q101 :) :);
       (Tropic.Lin.finish Mist.kit q17 true q6 true (Tropic.Pack.spot (Nat.pow 31 3)) (@Tropic.spot_intro _ _ 3 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
          (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot
          (Nat.pow 31 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.Pack.spot (Nat.pow 31 9))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 31 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14))
          (Tropic.Pack.spot (Nat.pow 31 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 1))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))))
          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))))) q97 0 (@Tropic.checked _ q17 _ 31 rfl rfl)
          (Mist.Rule.bridge_s r q4 false q48 q103) :)
     exact Classical.byContradiction q105)
  have total {x} (hx : X.Rat L x) : ∃ y, R x y := by
    obtain ⟨a, _, ha, -⟩ := add x x hx hx
    exact ⟨a, ha⟩
  have le : r ≤ δ := by (set_option backward.isDefEq.respectTransparency false in
                         have q2 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log δ)
                         let q3 : ℝ := Tropic.Op.sub Mist.kit (Real.log r) (Real.log δ)
                         let q4 := (AV.slack X).toFun w
                         let q5 := Real.log q4
                         let q6 : ℝ := Tropic.Op.add Mist.kit q5 (Real.log r)
                         let q7 : ℝ := Tropic.Op.mul Mist.kit q4 r
                         let q8 := Real.log q7
                         let q9 : ℝ := Tropic.Op.sub Mist.kit q6 q8
                         let q10 : ℝ := Tropic.Step.one Mist.kit
                         let q11 : (Tropic.Basis Mist.kit) := { base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q3) fun h => Real.log δ) (Tropic.fork Mist.kit 2 (fun h => Real.log r)
                                                                  (Tropic.fork Mist.kit 3 (fun h => q5) fun h => q6))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q9) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
                           Tropic.Op.sub Mist.kit q8 (Real.log δ)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) q5) fun h => Real.log q10))) }
                         have q12 := Tropic.spot_intro Mist.kit q11 1 (Real.log δ) 21 rfl rfl
                         have q13 := Tropic.spot_intro Mist.kit q11 2 (Real.log r) 21 rfl rfl
                         have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q11 0 q3 21 rfl rfl) _ _ q12 _ _ q13 q2
                         have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q11 3 q5 21 rfl rfl) _ _ q13 _ _ (Tropic.spot_intro Mist.kit q11 4 q6 21 rfl rfl) rfl
                         have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ (Tropic.Lin.rzNeg _ _ _ q15)
                         have q17 := Tropic.Lin.radd Mist.kit q11 q9 (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro Mist.kit q11 5 q9 21 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.spot_intro Mist.kit q11 6 q8 21 rfl rfl) q6
                           (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro Mist.kit q11 4 q6 21 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
                         have q18 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q11 7 _ 21 rfl rfl) _ _ q12 _ _ (Tropic.spot_intro Mist.kit q11 6 q8 21 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log δ))
                         have q19 := Tropic.spot_intro Mist.kit q11 9 (Real.log q10) 21 rfl rfl
                         have q20 := Tropic.spot_intro Mist.kit q11 8 (Tropic.Op.sub Mist.kit (Real.log q10) q5) 21 rfl rfl
                         have q21 := Tropic.Lin.radd _ _ _ _ q20 _ _ (Tropic.spot_intro Mist.kit q11 3 q5 21 rfl rfl) _ _ q19 (Tropic.Op.subRow Mist.kit (Real.log q10) q5)
                         have q22 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q21)
                         have q23 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q22)
                         have q25 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q4)) (Tropic.Op.leSub Mist.kit q10 q4) (Slack.one_le (AV.slack X) w)
                         have q27 := fun (q24 : Tropic.Good Mist.kit false false q4) => have q26 := (Mist.Rule.bridge_nn q10 q4 true q25 (Tropic.Step.of_zero Mist.kit q4 true q24) :); (Tropic.Step.pos_one _ q26 :)
                         have q29 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) r
                         have q31 := fun (q28 : Tropic.Good Mist.kit false false r) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q29 hr (Tropic.Step.of_zero Mist.kit r true q28)
                         have q32 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit q4 r q7 rfl q27 q31)
                         have q33 := Tropic.Lin.ofGood _ _ _ q3 _ _ _ (Tropic.spot_intro Mist.kit q11 5 q9 21 rfl rfl) (Tropic.Step.of_zero Mist.kit q9 true q32)
                         have q34 := Tropic.Lin.plus _ _ _ _ _ q23 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q33
                         have q38 := fun (q36 : ¬Tropic.Good Mist.kit true false q4) => have q37 := (Mist.Rule.bridge_nn q10 q4 true q25 (Tropic.Step.sign_cover _ _ q36) :); (Tropic.Step.pos_one _ q37 :)
                         have q41 := fun (q39 : ¬Tropic.Good Mist.kit true false r) => @Iff.mp (0 < r) (¬Tropic.Good Mist.kit true true r) q29 hr (Tropic.Step.sign_cover _ _ q39)
                         have q42 := Tropic.Step.prod_sign _ _ _ q7 rfl _ _ (Classical.byContradiction q38) (Classical.byContradiction q41)
                         have q44 := fun (q35 : Tropic.Good Mist.kit true true q7) => Tropic.Step.prod_nz Mist.kit q4 r q7 rfl q27 q31 (Tropic.Step.sign_zero _ _ q42 q35)
                         have q45 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 δ)) (Tropic.Op.leSub Mist.kit q7 δ) hδ
                         have q46 := Tropic.spot_intro Mist.kit q11 7 (Tropic.Op.sub Mist.kit q8 (Real.log δ)) 21 rfl rfl
                         have q47 := Tropic.Lin.ofGood _ _ true q3 true _ _ q46 (Mist.Rule.bridge_lr q7 δ false q45 q44)
                         have q48 := Tropic.Step.of_zero Mist.kit (Real.log q10) false Real.log_one
                         have q49 := Mist.Rule.bridge_lr q10 q4 false q25 (Tropic.Step.pos_one Mist.kit)
                         have q50 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q19 q48) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Lin.ofGood _ _ true q3 true _ _ q20 q49)
                         have q51 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q47 _ q50
                         have q58 := fun (q55 : Tropic.Good Mist.kit true true δ) => have q56 := (Tropic.Step.sign_zero _ _ q42 (Mist.Rule.bridge_nn q7 δ true q45 q55) :); (Tropic.Step.prod_nz Mist.kit q4 r q7 rfl q27 q31 q56 :)
                         have q60 := fun (q1 : ¬r ≤ δ) => have q54 := (fun (q52 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r δ)) => have q53 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r δ))
                           (Tropic.Op.leSub Mist.kit r δ) q52 :); (q1 q53 :) :); (Tropic.Lin.finish Mist.kit q11 true q3 true (Tropic.Pack.spot (Nat.pow 21 0)) (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot
                                                                                    (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                    (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))
                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap
                                                                                    (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 3)))
                                                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                                    (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))
                                                                                    (Tropic.Lin.plus _ _ _ _ _ q34 _ q51) 0 (@Tropic.checked _ q11 _ 21 rfl rfl) (Mist.Rule.bridge_s r δ false q54 q58) :)
                         exact Classical.byContradiction q60)
  intro x hx
  obtain ⟨y, hy⟩ := total hx
  refine ⟨y, lt_of_lt_of_le hy le, fun m b hb => ?_⟩
  have rat k : X.Rat L ((k : ℕ) • x + b) :=
    (d.mono hL).rat_add ((d.mono hL).rat_nsmul _ hx) (hb.mono hL)
  suffices step : ∀ c, R (m • x + b) c → X.gap w c (m • y + b) < δ by
    obtain ⟨c, hc⟩ := total (rat m)
    exact tri w (lt_of_lt_of_le hc le) (by
      rw [frame_dist]
      exact (X.chord_le_gap ..).trans_lt (step c hc))
  induction m with
  | zero =>
    rw [zero_smul, zero_smul, zero_add]
    intro c hc
    refine uniq hc ?_
    have fixed : φ ∘ frame X w b = frame X w b :=
      funext fun i => fix _ (frame_mem X w b hb i)
    simpa [R, Close, fixed] using hr
  | succ m ih =>
    rw [succ_nsmul', succ_nsmul', add_assoc, add_assoc]
    obtain ⟨a, z, ha, hz, haz⟩ := add _ _ hx (rat m)
    intro c hc
    exact (X.gap_triangle ..).trans_lt (max_lt (uniq hc haz)
      ((X.gap_add ..).trans_lt (max_lt (uniq ha hy) (ih z hz))))

end Add

/-- For a fixed AV over F, and any prescribed precision δ,
there is a precision ε of approximate continuation sufficient to induce
`Carries` to precision δ, uniformly over all finite places and extensions. -/
public theorem transfer [MetricKit] (X : AV) [X.Standard] [X.Algebraic]
    {F : Amb} [NumberField F] (d : X.Defined F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧
      ∀ (p : Nat.Primes) (e : Pad p) (K L : Amb), F ≤ K → K ≤ L →
        ∀ φ, Continuation K L e ε φ →
          Carries X (.fin e) (K ⊔ ur e) (L ⊔ ur e) φ δ := by
  let r := min (δ / X.slack.bound) 1
  have hr : 0 < r := lt_min (div_pos hδ X.slack.bound_pos) one_pos
  have hr' : r ≤ 1 := min_le_right ..
  obtain ⟨η, hη, approx⟩ := continue_graph X d r hr hr'
  refine ⟨min η δ, lt_min hη hδ, min_le_right .., fun p e K L hK hL φ cont => ?_⟩
  let w := World.fin e
  have hF : F ≤ K ⊔ ur e := hK.trans le_sup_left
  have le : K ⊔ ur e ≤ L ⊔ ur e := sup_le_sup_right hL _
  have small : X.slack w * r ≤ δ := by
    unfold r
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := (AV.slack X).toFun w
     let q3 := Slack.bound (AV.slack X)
     let q4 := q2 * min (δ / q3) 1
     let q5 : ℝ := Tropic.Op.inv Mist.kit q3
     let q6 : ℝ := Tropic.Op.add Mist.kit (Real.log δ) (Real.log q5)
     let q7 : ℝ := Tropic.Op.div Mist.kit δ q3
     let q8 := Real.log q7
     let q9 : ℝ := Tropic.Op.sub Mist.kit q6 q8
     let q10 : ℝ := Tropic.Step.one Mist.kit
     let q11 : ℝ := Tropic.Op.inf Mist.kit q7 q10
     let q12 := Real.log q11
     let q13 := Real.log q2
     let q14 : ℝ := Tropic.Op.add Mist.kit q13 q12
     let q15 : ℝ := Tropic.Op.mul Mist.kit q2 q11
     let q16 := Real.log q15
     let q17 : ℝ := Tropic.Op.sub Mist.kit q14 q16
     let q18 : ℝ := Tropic.Op.sub Mist.kit q16 (Real.log δ)
     let q19 : (Tropic.Basis Mist.kit) := { base := 31, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h => Tropic.Step.zero Mist.kit))
                                              (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Real.log δ) fun h => q6) (Tropic.fork Mist.kit 5 (fun h => q9) fun h => q8))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 8
       (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit q8 q12) fun h => q12) (Tropic.fork Mist.kit 9 (fun h => q13) fun h => q14)) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => q17) fun h => q16)
       (Tropic.fork Mist.kit 13 (fun h => q18) fun h => Tropic.Op.sub Mist.kit q13 (Real.log q3)))) }
     have q20 := Tropic.spot_intro Mist.kit q19 0 (Real.log q5) 31 rfl rfl
     have q21 := Tropic.spot_intro Mist.kit q19 1 (Real.log q3) 31 rfl rfl
     have q22 := Tropic.spot_intro Mist.kit q19 2 (Tropic.Step.zero Mist.kit) 31 rfl rfl
     have q23 := Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q22 (Mist.Rule.log_inv q3)
     have q24 := Tropic.spot_intro Mist.kit q19 3 (Real.log δ) 31 rfl rfl
     have q25 := Tropic.Lin.radd _ _ _ _ q24 _ _ q20 _ _ (Tropic.spot_intro Mist.kit q19 4 q6 31 rfl rfl) rfl
     have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) _ q25
     have q27 := Tropic.Lin.radd Mist.kit q19 q9 (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.spot_intro Mist.kit q19 5 q9 31 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 31 6)) (Tropic.spot_intro Mist.kit q19 6 q8 31 rfl rfl) q6 (Tropic.Pack.spot
       (Nat.pow 31 4)) (Tropic.spot_intro Mist.kit q19 4 q6 31 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
     have q28 := Tropic.Lin.rzNeg Mist.kit q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))) q27
     have q29 := Tropic.spot_intro Mist.kit q19 7 (Tropic.Op.sub Mist.kit q8 q12) 31 rfl rfl
     have q30 := Tropic.Lin.radd _ _ _ _ q29 _ _ (Tropic.spot_intro Mist.kit q19 8 q12 31 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 6 q8 31 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q12)
     have q31 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzNeg _ _ _ q30)
     have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q19 9 q13 31 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 8 q12 31 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 10 q14 31 rfl rfl) rfl
     have q33 := Tropic.Lin.radd Mist.kit q19 q17 (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.spot_intro Mist.kit q19 11 q17 31 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.spot_intro Mist.kit q19 12 q16 31 rfl rfl) q14
       (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.spot_intro Mist.kit q19 10 q14 31 rfl rfl) (Tropic.Op.subRow Mist.kit q14 q16)
     have q34 := Tropic.Lin.rzNeg Mist.kit q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))) q33
     have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q19 13 q18 31 rfl rfl) _ _ q24 _ _ (Tropic.spot_intro Mist.kit q19 12 q16 31 rfl rfl) (Tropic.Op.subRow Mist.kit q16 (Real.log δ))
     have q36 := Tropic.Lin.rzNeg Mist.kit q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))) q35
     have q37 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q19 14 _ 31 rfl rfl) _ _ q21 _ _ (Tropic.spot_intro Mist.kit q19 9 q13 31 rfl rfl) (Tropic.Op.subRow Mist.kit q13 (Real.log q3))
     have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q32 _ q34) _ (Tropic.Lin.rzPlus _ _ _ q36 _ q37)
     have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q26 _ q31) _ q38
     have q40 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q42 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) δ
     have q44 := fun (q41 : Tropic.Good Mist.kit false false δ) => @Iff.mp (0 < δ) (¬Tropic.Good Mist.kit true true δ) q42 hδ (Tropic.Step.of_zero Mist.kit δ true q41)
     have q46 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) (Tropic.Op.leSub Mist.kit q2 q3) (Slack.le_bound (AV.slack X) w)
     have q47 := Tropic.Step.inv_good Mist.kit q3 q5 rfl true true
     have q49 := @Iff.mp (1 ≤ (AV.slack X).toFun (World.fin e)) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q2)) (Tropic.Op.leSub Mist.kit q10 q2) (Slack.one_le (AV.slack X) (World.fin e))
     have q51 := fun (q45 : Tropic.Good Mist.kit false false q5) => have q48 := (Iff.mp q47 (Tropic.Step.of_zero Mist.kit q5 true q45) :); have q50 := (Mist.Rule.bridge_nn q10 q2 true q49 (Mist.Rule.bridge_nn q2 q3 true q46 q48) :);
       (Tropic.Step.pos_one _ q50 :)
     have q52 := Tropic.Step.prod_nz Mist.kit δ q5 q7 (Tropic.Op.divRow Mist.kit δ q3) q44 q51
     have q53 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit δ q3) q52
     have q54 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (Tropic.spot_intro Mist.kit q19 5 q9 31 rfl rfl) (Tropic.Step.of_zero Mist.kit q9 false q53)
     have q55 := Tropic.Lin.plus Mist.kit q19 true q18 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q22 q40) (Tropic.Pack.spot (Nat.pow 31 5)) q54
     have q56 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q39) _ q55
     let q59 : ℝ := Tropic.Op.sub Mist.kit q15 δ
     have q64 := fun (q62 : ¬Tropic.Good Mist.kit true false δ) => @Iff.mp (0 < δ) (¬Tropic.Good Mist.kit true true δ) q42 hδ (Tropic.Step.sign_cover _ _ q62)
     have q67 := fun (q65 : ¬Tropic.Good Mist.kit true false q2) => have q66 := (Mist.Rule.bridge_nn q10 q2 true q49 (Tropic.Step.sign_cover _ _ q65) :); (Tropic.Step.pos_one _ q66 :)
     have q79 := fun (q77 : Tropic.Good Mist.kit true true q2) => Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q10 q2 true q49 q77)
     have q80 := Tropic.spot_intro Mist.kit q19 14 (Tropic.Op.sub Mist.kit q13 (Real.log q3)) 31 rfl rfl
     have q81 := Tropic.Lin.ofGood _ _ true q18 true _ _ q80 (Mist.Rule.bridge_lr q2 q3 false q46 q79)
     have q84 := @Iff.mp (0 < δ) (¬Tropic.Good Mist.kit true true δ) q42 hδ
     have q86 := fun (q1 : ¬q4 ≤ δ) => have q61 := (fun (q58 : Tropic.Good Mist.kit true true q59) => have q60 := (@Iff.mpr (q4 ≤ δ) (Tropic.Good Mist.kit true true q59) (Tropic.Op.leSub Mist.kit q15 δ) q58 :); (q1 q60 :) :);
       have q70 := (fun (q57 : Tropic.Good Mist.kit true true q11) => have q68 := (Tropic.Step.prod_sign _ _ _ q15 rfl _ _ (Classical.byContradiction q67) q57 :); (Mist.Rule.bridge_pn q15 δ false q61
       (Classical.byContradiction q64) q68 :) :); have q71 := (Mist.Rule.bridge_l q7 q11 false (Tropic.Op.minX Mist.kit q7 q10) q70 :); have q74 := (fun (q72 : Tropic.Good Mist.kit false false q15) => Mist.Rule.bridge_pn q15 δ false q61
       (Classical.byContradiction q64) (Tropic.Step.of_zero Mist.kit q15 true q72) :); have q75 := (Tropic.Step.of_zero Mist.kit q17 false (Mist.Rule.log_mul _ _ _ rfl q74) :); have q76 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _
       (Tropic.spot_intro Mist.kit q19 11 q17 31 rfl rfl) q75 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 11)) q76 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) q81 :); have q83 := (Tropic.Lin.plus _ _ _ _
       (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Lin.ofGood _ _ true q18 false _ _ q29 q71) _ q82 :);
       (Tropic.Lin.finish Mist.kit q19 true q18 true (Tropic.Pack.spot (Nat.pow 31 13)) (@Tropic.spot_intro _ _ 13 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3))
          (Tropic.Pack.spot (Nat.pow 31 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 6)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 31 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 9))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.spot (Nat.pow 31 5))))
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14)))))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q83) 0
          (@Tropic.checked _ q19 _ 31 rfl rfl) (Mist.Rule.bridge_s q15 δ false q61 q84) :)
     exact Classical.byContradiction q86)
  refine carries X w φ (d.mono hF) le (fun _ => cont.fixes) hr small ?_
  intro x y hx hy
  let z : Fin 3 → X := ![x, y, x+y]
  let u i := frame X w (z i)
  let v i := φ ∘ u i
  have hz i : X.Rat (L ⊔ ur e) (z i) := by
    fin_cases i
    · exact hx
    · exact hy
    · exact (d.mono (hF.trans le)).rat_add hx hy
  have rel : Respects F w η (Function.uncurry u) (Function.uncurry v) := by
    intro P hm hb he
    have hh := cont.eval_le (z := Function.uncurry u) (fun d => hF (hm d)) hb
      (fun i => frame_mem X w _ (hz i.1) i.2)
      (fun i => frame_le X w _ i.2)
    rw [he, map_zero, norm_zero] at hh
    exact hh.trans (max_le hη.le (min_le_left ..))
  have hu i : w.sup (u i) = 1 := frame_sup ..
  have hv i : w.sup (v i) = 1 := by
    rw [← hu i]
    exact w.sup_congr fun _ => cont.norm _
  obtain ⟨t, ht, -, a, b, ha, hb, hab⟩ := approx w u v rel hu hv
    ⟨x, y, frame_rep .., frame_rep .., frame_rep ..⟩
  have good i {c} (hc : Represents X c (t i)) : Close X w φ r (z i) c :=
    frame_transfer X w _ hr' cont.one
      (w.sup_lt one_pos fun j => cont.residue (frame_le X w _ j)) hc (ht i)
  exact ⟨a, b, good 0 ha, good 1 hb, good 2 hab⟩

end SAV.Trap
