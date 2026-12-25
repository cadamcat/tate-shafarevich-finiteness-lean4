-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.Line.Standard
public import OAI.NumberTheory.ShaAV.Metric.Size
public import OAI.NumberTheory.ShaAV.Metric.Slack

/-!
# Canonical metrics: definitions and local theorems interface

The evaluation frame is the normalized homogeneous coordinate vector.
A linear form of the coordinates evaluated in that frame is measured
by multiplying its absolute value by `X.weight w x`.

The result `MetricKit` records the existence of canonical metrics at
all worlds, and adelic control versus the naive metrics (in particular
exact agreement at almost all primes). We bundle with these theorems
some local bounds on group operations, ensuring that a single concrete
`X.slack` suffices for several uses.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness

namespace SAV

namespace AV

/-- Local metric properties and bounds with constant `C ≥ 1`. -/
structure MetricLaws (X : AV) (w : World) (C : ℝ) (wt : X → ℝ) : Prop where
  one_le : 1 ≤ C
  pos : ∀ x, 0 < wt x
  zero : wt 0 = 1
  upper : ∀ x, wt x * X.size w x ≤ C
  lower : ∀ x, C⁻¹ ≤ wt x * X.size w x
  normer : ∀ (n : ℤ) x,
    w.v (X.normer n x) * wt x ^ (n.natAbs ^ 2) = wt (n • x)
  para : ∀ x y, w.v (X.para x y) * wt x ^ 2 * wt y ^ 2 = wt (x + y) * wt (x - y)
  const : ∀ [Mist.Ultra w.v], ∀ x y, X.chord w x y < C⁻¹ →
    wt x * X.size w x = wt y * X.size w y

  dup : ∀ i d, w.v ((X.dup i).coeff d) ≤ C
  addPoly : ∀ i j d, w.v ((X.addPoly i j).coeff d) ≤ C
  add : ∀ x y x' y', X.chord w (x + y) (x' + y') ≤ C * max (X.chord w x x') (X.chord w y y')
  nsmul : ∀ [Mist.Ultra w.v], C = 1 → ∀ n : ℕ, w.v n = 1 →
    ∀ x, X.chord w x 0 < 1 → X.chord w (n • x) 0 = X.chord w x 0
  surj : ∀ [Mist.Ultra w.v], C = 1 → ∀ n : ℕ, w.v n = 1 →
    ∀ x, X.chord w x 0 < 1 → ∃ y, X.chord w y 0 < 1 ∧ n • y = x

variable (X : AV)

/-- Choose an adelic slack for local estimates, common to the metric
and the chordal bounds. -/
def slack : Slack :=
  Classical.epsilon (fun c : Slack => ∀ w, ∃ wt, X.MetricLaws w (c w) wt)

/-- Metric weight in the normalized frame. Used for standard algebraic AVs only. -/
def weight (w : World) : X → ℝ :=
  Classical.epsilon (X.MetricLaws w (X.slack w))

/-- Height associated to the canonical metrics. Used for algebraic points
of standard algebraic AVs only. -/
def height (x : X) : ℝ :=
  -asum (fun w => Real.log (X.weight w x))

end AV

/-- Existence of adelic metrics with adelic bounds. -/
class MetricKit : Prop where
  exists_laws (X : AV) [X.Standard] [X.Algebraic] :
    ∃ c : Slack, ∀ w, ∃ wt, X.MetricLaws w (c w) wt


namespace AV

variable [MetricKit] (X : AV) [X.Standard] [X.Algebraic]

lemma metricLaws (w : World) : X.MetricLaws w (X.slack w) (X.weight w) :=
  Classical.epsilon_spec (Classical.epsilon_spec (MetricKit.exists_laws X) w)

lemma weight_pos (w : World) (x : X) : 0 < X.weight w x :=
  (X.metricLaws w).pos x

@[simp] lemma weight_zero (w : World) : X.weight w 0 = 1 :=
  (X.metricLaws w).zero

lemma weight_upper (w : World) (x : X) :
    X.weight w x * X.size w x ≤ X.slack w :=
  (X.metricLaws w).upper x

lemma weight_lower (w : World) (x : X) :
    (X.slack w)⁻¹ ≤ X.weight w x * X.size w x :=
  (X.metricLaws w).lower x

lemma weight_const (w : World) [Mist.Ultra w.v] {x y : X}
    (h : X.chord w x y < (X.slack w)⁻¹) :
    X.weight w x * X.size w x = X.weight w y * X.size w y :=
  (X.metricLaws w).const x y h

lemma weight_normer (w : World) (n : ℤ) (x : X) :
    w.v (X.normer n x) * X.weight w x ^ (n.natAbs ^ 2) = X.weight w (n • x) :=
  (X.metricLaws w).normer n x

lemma weight_para (w : World) (x y : X) :
    w.v (X.para x y) * X.weight w x ^ 2 * X.weight w y ^ 2 =
      X.weight w (x + y) * X.weight w (x - y) :=
  (X.metricLaws w).para x y


lemma weight_normer_nat (w : World) (n : ℕ) (x : X) :
    w.v (X.normer n x) * X.weight w x ^ (n ^ 2) = X.weight w (n • x) := by
  simpa using X.weight_normer w n x

lemma weight_le (w : World) (x : X) : X.weight w x ≤ X.slack w := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := weight X w x
   let q3 := (slack X).toFun w
   let q4 := Real.log q2
   let q5 := Real.log q3
   let q6 : ℝ := Tropic.Op.sub Mist.kit q4 q5
   let q7 := PV.size X.toPV w x
   let q8 := Real.log q7
   let q9 : ℝ := Tropic.Op.add Mist.kit q4 q8
   let q10 : ℝ := Tropic.Op.mul Mist.kit q2 q7
   let q11 := Real.log q10
   let q12 : ℝ := Tropic.Op.sub Mist.kit q9 q11
   let q13 : ℝ := Tropic.Step.one Mist.kit
   let q14 : (Tropic.Basis Mist.kit) := { base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q6) fun h => q5) (Tropic.fork Mist.kit 2 (fun h => q4) (Tropic.fork Mist.kit 3 (fun h => q8)
                                            fun h => q9))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q12) fun h => q11) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit q11 q5) (Tropic.fork Mist.kit 8 (fun h =>
     Tropic.Op.sub Mist.kit (Real.log q13) q8) fun h => Real.log q13))) }
   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 0 q6 21 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 1 q5 21 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 2 q4 21 rfl rfl) (Tropic.Op.subRow Mist.kit q4 q5)
   have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 2 q4 21 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 3 q8 21 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 4 q9 21 rfl rfl) rfl
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ (Tropic.Lin.rzNeg _ _ _ q16)
   have q18 := Tropic.Lin.radd Mist.kit q14 q12 (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro Mist.kit q14 5 q12 21 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.spot_intro Mist.kit q14 6 q11 21 rfl rfl) q9 (Tropic.Pack.spot
     (Nat.pow 21 4)) (Tropic.spot_intro Mist.kit q14 4 q9 21 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q11)
   have q19 := Tropic.spot_intro Mist.kit q14 7 (Tropic.Op.sub Mist.kit q11 q5) 21 rfl rfl
   have q20 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro Mist.kit q14 1 q5 21 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 6 q11 21 rfl rfl) (Tropic.Op.subRow Mist.kit q11 q5)
   have q21 := Tropic.spot_intro Mist.kit q14 9 (Real.log q13) 21 rfl rfl
   have q22 := Tropic.spot_intro Mist.kit q14 8 (Tropic.Op.sub Mist.kit (Real.log q13) q8) 21 rfl rfl
   have q23 := Tropic.Lin.radd _ _ _ _ q22 _ _ (Tropic.spot_intro Mist.kit q14 3 q8 21 rfl rfl) _ _ q21 (Tropic.Op.subRow Mist.kit (Real.log q13) q8)
   have q24 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q23)
   have q25 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q24)
   have q27 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
   have q29 := fun (q26 : Tropic.Good Mist.kit false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q27 (@weight_pos qi1 _ qi2 qi3 w x) (Tropic.Step.of_zero Mist.kit q2 true q26)
   have q31 := @Iff.mp (1 ≤ q7) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q7)) (Tropic.Op.leSub Mist.kit q13 q7) (PV.one_le_size X.toPV w x)
   have q33 := fun (q30 : Tropic.Good Mist.kit false false q7) => have q32 := (Mist.Rule.bridge_nn q13 q7 true q31 (Tropic.Step.of_zero Mist.kit q7 true q30) :); (Tropic.Step.pos_one _ q32 :)
   have q34 := Tropic.Step.prod_nz Mist.kit q2 q7 q10 rfl q29 q33
   have q35 := Tropic.Step.of_zero Mist.kit q12 true (Mist.Rule.log_mul _ _ _ rfl q34)
   have q36 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro Mist.kit q14 5 q12 21 rfl rfl) q35
   have q37 := Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) q36
   have q41 := fun (q39 : ¬Tropic.Good Mist.kit true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q27 (@weight_pos qi1 _ qi2 qi3 w x) (Tropic.Step.sign_cover _ _ q39)
   have q44 := fun (q42 : ¬Tropic.Good Mist.kit true false q7) => have q43 := (Mist.Rule.bridge_nn q13 q7 true q31 (Tropic.Step.sign_cover _ _ q42) :); (Tropic.Step.pos_one _ q43 :)
   have q45 := Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Classical.byContradiction q41) (Classical.byContradiction q44)
   have q47 := fun (q38 : Tropic.Good Mist.kit true true q10) => Tropic.Step.prod_nz Mist.kit q2 q7 q10 rfl q29 q33 (Tropic.Step.sign_zero _ _ q45 q38)
   have q48 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q3)) (Tropic.Op.leSub Mist.kit q10 q3) (@weight_upper qi1 _ qi2 qi3 w x)
   have q49 := Tropic.Lin.ofGood _ _ true q6 true _ _ q19 (Mist.Rule.bridge_lr q10 q3 false q48 q47)
   have q50 := Tropic.Step.of_zero Mist.kit (Real.log q13) false Real.log_one
   have q51 := Mist.Rule.bridge_lr q13 q7 false q31 (Tropic.Step.pos_one Mist.kit)
   have q52 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q21 q50) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Lin.ofGood _ _ true q6 true _ _ q22 q51)
   have q53 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q49 _ q52
   let q55 : ℝ := Tropic.Op.sub Mist.kit q2 q3
   have q59 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q3)) (Tropic.Op.leSub Mist.kit q13 q3) (Slack.one_le (slack X) w)
   have q61 := fun (q58 : Tropic.Good Mist.kit true true q3) => Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q13 q3 true q59 q58)
   have q63 := fun (q1 : ¬q2 ≤ q3) => have q57 := (fun (q54 : Tropic.Good Mist.kit true true q55) => have q56 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q55) (Tropic.Op.leSub Mist.kit q2 q3) q54 :); (q1 q56 :) :);
     (Tropic.Lin.finish Mist.kit q14 true q6 true (Tropic.Pack.spot (Nat.pow 21 0)) (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2))
        (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8)))))) (Tropic.Lin.plus _ _ _ _ _ q37 _ q53) 0
        (@Tropic.checked _ q14 _ 21 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q57 q61) :)
   exact Classical.byContradiction q63)

lemma weight_coord_le (w : World) (x : X) (i : X.ι) :
    X.weight w x * w.v (X.coord x i) ≤ X.slack w := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := weight X w x
   let q3 := DFunLike.coe (World.v w) (X.coord x i)
   let q4 := (slack X).toFun w
   let q5 := Real.log q3
   let q6 : ℝ := Tropic.Op.add Mist.kit (Real.log q2) q5
   let q7 : ℝ := Tropic.Op.mul Mist.kit q2 q3
   let q8 := Real.log q7
   let q9 : ℝ := Tropic.Op.sub Mist.kit q6 q8
   let q10 := Real.log q4
   let q11 : ℝ := Tropic.Op.sub Mist.kit q8 q10
   let q12 := PV.size X.toPV w x
   let q13 := Real.log q12
   let q14 : ℝ := Tropic.Op.add Mist.kit (Real.log q2) q13
   let q15 : ℝ := Tropic.Op.mul Mist.kit q2 q12
   let q16 := Real.log q15
   let q17 : ℝ := Tropic.Op.sub Mist.kit q14 q16
   let q18 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) (Tropic.fork Mist.kit 1 (fun h => q5) fun h => q6)) (Tropic.fork Mist.kit 3 (fun h =>
                                            q9) (Tropic.fork Mist.kit 4 (fun h => q8) fun h => q11))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q10) (Tropic.fork Mist.kit 7 (fun h => q13) fun h => q14))
     (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q17) fun h => q16) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit q16 q10) fun h => Tropic.Op.sub Mist.kit q5 q13))) }
   have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 3 q9 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 4 q8 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 2 q6 27 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
   have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 5 q11 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 6 q10 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 4 q8 27 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q10)
   have q21 := Tropic.Lin.rzNeg Mist.kit q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) q20
   have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ q21
   have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 27 rfl rfl) rfl) _ q22
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 9 q17 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 10 q16 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 8 q14 27 rfl rfl) (Tropic.Op.subRow Mist.kit q14 q16)
   have q25 := Tropic.spot_intro Mist.kit q18 0 (Real.log q2) 27 rfl rfl
   have q26 := Tropic.Lin.radd _ _ _ _ q25 _ _ (Tropic.spot_intro Mist.kit q18 7 q13 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 8 q14 27 rfl rfl) (@Eq.refl ℝ q14)
   have q27 := Tropic.Lin.rzNeg Mist.kit q18 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) q26
   have q28 := Tropic.spot_intro Mist.kit q18 11 (Tropic.Op.sub Mist.kit q16 q10) 27 rfl rfl
   have q29 := Tropic.Lin.radd _ _ _ _ q28 _ _ (Tropic.spot_intro Mist.kit q18 6 q10 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 10 q16 27 rfl rfl) (Tropic.Op.subRow Mist.kit q16 q10)
   have q30 := Tropic.spot_intro Mist.kit q18 12 (Tropic.Op.sub Mist.kit q5 q13) 27 rfl rfl
   have q31 := Tropic.Lin.radd _ _ _ _ q30 _ _ (Tropic.spot_intro Mist.kit q18 7 q13 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 1 q5 27 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q13)
   have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q24) _ (Tropic.Lin.rzPlus _ _ _ q29 _ q31)
   have q33 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q32)
   have q35 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
   have q37 := fun (q34 : Tropic.Good Mist.kit false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q35 (@weight_pos qi1 _ qi2 qi3 w x) (Tropic.Step.of_zero Mist.kit q2 true q34)
   let q40 : ℝ := Tropic.Op.sub Mist.kit q7 q4
   have q46 := fun (q44 : ¬Tropic.Good Mist.kit true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q35 (@weight_pos qi1 _ qi2 qi3 w x) (Tropic.Step.sign_cover _ _ q44)
   have q48 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q12)) (Tropic.Op.leSub Mist.kit q3 q12) (@And.left _ _ (@PV.le_size' _ w x i))
   have q49 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord x i)
   have q51 := fun (q47 : ¬Tropic.Good Mist.kit true false q12) => Mist.Rule.bridge_np q3 q12 true q48 q47 (And.left q49)
   have q52 := Tropic.Step.prod_sign _ _ _ q15 rfl _ _ (Classical.byContradiction q46) (Classical.byContradiction q51)
   have q53 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 q4)) (Tropic.Op.leSub Mist.kit q15 q4) (@weight_upper qi1 _ qi2 qi3 w x)
   have q54 := fun (q43 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q15 q4 true q53 q43 q52
   have q86 := fun (q1 : ¬q2 * q3 ≤ q4) => have q42 := (fun (q39 : Tropic.Good Mist.kit true true q40) => have q41 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q40) (Tropic.Op.leSub Mist.kit q7 q4) q39 :); (q1 q41 :) :); have q57 := (fun
     (q38 : Tropic.Good Mist.kit false false q3) => have q55 := (Tropic.Step.prod_sign _ _ _ q7 rfl _ _ (Classical.byContradiction q46) (Tropic.Step.of_zero Mist.kit q3 true q38) :); (Mist.Rule.bridge_pn q7 q4 false q42
     (Classical.byContradiction q54) q55 :) :); have q58 := (Tropic.Step.prod_nz Mist.kit q2 q3 q7 rfl q37 q57 :); have q59 := (Tropic.Step.of_zero Mist.kit q9 false (Mist.Rule.log_mul _ _ _ rfl q58) :);
     have q60 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro Mist.kit q18 3 q9 27 rfl rfl) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ _ q33 (Tropic.Pack.spot (Nat.pow 27 3)) q60 :); have q66 := (fun
     (q62 : Tropic.Good Mist.kit false false q12) => have q63 := (Mist.Rule.bridge_nn q3 q12 true q48 (Tropic.Step.of_zero Mist.kit q12 true q62) :); have q64 := (Tropic.Step.prod_sign Mist.kit q2 q3 q7 (@Eq.refl ℝ q7) false true
     (Classical.byContradiction q46) q63 :); (Mist.Rule.bridge_pn q7 q4 false q42 (Classical.byContradiction q54) q64 :) :); have q67 := (Tropic.Step.prod_nz Mist.kit q2 q12 q15 rfl q37 q66 :);
     have q68 := (Tropic.Step.of_zero Mist.kit q17 true (Mist.Rule.log_mul _ _ _ rfl q67) :); have q69 := (Tropic.Lin.ofGood Mist.kit q18 true q11 true q17 (Tropic.Pack.spot (Nat.pow 27 9))
     (Tropic.spot_intro Mist.kit q18 9 q17 27 rfl rfl) q68 :); have q72 := (fun (q70 : Tropic.Good Mist.kit true true q15) => Tropic.Step.prod_nz Mist.kit q2 q12 q15 rfl q37 q66 (Tropic.Step.sign_zero _ _ q52 q70) :);
     have q73 := (Tropic.Lin.ofGood _ _ true q11 true _ _ q28 (Mist.Rule.bridge_lr q15 q4 false q53 q72) :); have q77 := (fun (q74 : Tropic.Good Mist.kit true true q3) => have q75 := (Tropic.Step.prod_sign _ _ _ q7 rfl _ _
     (Classical.byContradiction q46) q74 :); (Mist.Rule.bridge_pn q7 q4 false q42 (Classical.byContradiction q54) q75 :) :); have q78 := (Tropic.Lin.ofGood _ _ true q11 true _ _ q30 (Mist.Rule.bridge_lr q3 q12 false q48 q77) :);
     have q79 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q73 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) q78 :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 27 9))) q69 _ q79 :); have q84 := (fun (q81 : Tropic.Good Mist.kit true true q4) => have q82 := (Tropic.Step.sign_zero _ _ q52 (Mist.Rule.bridge_nn q15 q4 true q53 q81) :);
     (Tropic.Step.prod_nz Mist.kit q2 q12 q15 rfl q37 q66 q82 :) :); (Tropic.Lin.finish Mist.kit q18 true q11 true (Tropic.Pack.spot (Nat.pow 27 5)) (@Tropic.spot_intro _ _ 5 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap
                                                                        (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot
                                                                        (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5))
                                                                        (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))))
                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 1)))))))
                                                                        (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                        (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q80) 0 (@Tropic.checked _ q18 _ 27 rfl rfl)
                                                                        (Mist.Rule.bridge_s q7 q4 false q42 q84) :)
   exact Classical.byContradiction q86)

lemma weight_eq {w : World} (hs : X.slack w = 1) (x : X) :
    X.weight w x = (X.size w x)⁻¹ := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := weight X w x
   let q3 := PV.size X.toPV w x
   let q4 := Real.log q2
   let q5 : ℝ := Tropic.Op.inv Mist.kit q3
   let q6 := Real.log q5
   let q7 : ℝ := Tropic.Op.sub Mist.kit q4 q6
   let q8 := (slack X).toFun w
   let q9 := Real.log q8
   let q10 : ℝ := Tropic.Step.one Mist.kit
   let q11 : ℝ := Tropic.Op.inv Mist.kit q8
   let q12 := Real.log q11
   let q13 : ℝ := Tropic.Op.mul Mist.kit q2 q3
   let q14 := Real.log q13
   let q15 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log q3)) q14
   let q16 : (Tropic.Basis Mist.kit) := { base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q6) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h => Tropic.Step.zero Mist.kit))
                                            (Tropic.fork Mist.kit 3 (fun h => q7) (Tropic.fork Mist.kit 4 (fun h => q4) fun h => q9))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q10) (Tropic.fork Mist.kit 7 (fun h =>
     q12) fun h => Tropic.Op.add Mist.kit q4 (Real.log q3))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q15) fun h => q14) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit q12 q14) fun h =>
     Tropic.Op.sub Mist.kit q14 q9))) }
   have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q16 3 q7 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q16 0 q6 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q16 4 q4 25 rfl rfl) (Tropic.Op.subRow Mist.kit q4 q6)
   have q18 := Tropic.spot_intro Mist.kit q16 6 (Real.log q10) 25 rfl rfl
   have q19 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q16 5 q9 25 rfl rfl) _ _ q18 (Mist.Rule.eq_log _ q10 hs)
   have q20 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzNeg _ _ _ q19)
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 25 rfl rfl)
     (@Mist.Rule.log_inv q3))) _ q20
   have q22 := Tropic.spot_intro Mist.kit q16 8 (Tropic.Op.add Mist.kit q4 (Real.log q3)) 25 rfl rfl
   have q23 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log q3)) q14
   have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q16 9 q15 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q16 10 q14 25 rfl rfl) _ _ q22 q23
   have q25 := Tropic.spot_intro Mist.kit q16 11 (Tropic.Op.sub Mist.kit q12 q14) 25 rfl rfl
   have q26 := Tropic.Lin.radd _ _ _ _ q25 _ _ (Tropic.spot_intro Mist.kit q16 10 q14 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q16 7 q12 25 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q14)
   have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ q26
   have q28 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q16 _ (@Tropic.Lin.radd _ q16 q12 _ (@Tropic.spot_intro _ q16 7 q12 25 rfl rfl) q9 _ (Tropic.spot_intro Mist.kit q16 5 q9 25 rfl rfl) _ _ (@Tropic.spot_intro _ q16 2 _ 25 rfl rfl)
     (@Mist.Rule.log_inv q8)) _ (@Tropic.Lin.radd _ q16 q4 _ (Tropic.spot_intro Mist.kit q16 4 q4 25 rfl rfl) _ _ (@Tropic.spot_intro _ q16 1 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q16 8 _ 25 rfl rfl) rfl)) _ q27
   have q29 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q28)
   have q30 := Tropic.Step.of_zero Mist.kit (Real.log q10) true Real.log_one
   have q31 := Tropic.Lin.plus _ _ _ _ _ q29 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q18 q30)
   have q33 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
   have q35 := fun (q32 : Tropic.Good Mist.kit false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q33 (@weight_pos qi1 _ qi2 qi3 w x) (Tropic.Step.of_zero Mist.kit q2 true q32)
   have q37 := Tropic.Step.inv_good Mist.kit q8 q11 rfl true true
   have q40 := fun (q38 : ¬Tropic.Good Mist.kit true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q33 (@weight_pos qi1 _ qi2 qi3 w x) (Tropic.Step.sign_cover _ _ q38)
   have q41 := Tropic.Step.inv_good Mist.kit q3 q5 rfl true true
   have q42 := Tropic.Step.inv_good Mist.kit q3 q5 rfl false false
   have q45 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q13)) (Tropic.Op.leSub Mist.kit q11 q13) (@weight_lower qi1 _ qi2 qi3 w x)
   have q48 := fun (q36 : Tropic.Good Mist.kit false false q3) => have q43 := (Tropic.Step.of_zero Mist.kit q5 true (Iff.mpr q42 q36) :); have q44 := (Tropic.Step.prod_sign _ _ _ q13 rfl _ _ (Classical.byContradiction q40)
     (Iff.mp q41 q43) :); have q46 := (Iff.mp q37 (Mist.Rule.bridge_nn q11 q13 true q45 q44) :); have q47 := (@Iff.mp (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ q10 true hs) q46 :);
     (Tropic.Step.pos_one _ q47 :)
   have q49 := Tropic.Step.prod_nz Mist.kit q2 q3 q13 rfl q35 q48
   have q50 := Tropic.Step.of_zero Mist.kit q15 false (Mist.Rule.log_mul _ _ _ rfl q49)
   have q51 := Tropic.Lin.ofGood _ _ _ q7 _ _ _ (Tropic.spot_intro Mist.kit q16 9 q15 25 rfl rfl) q50
   have q54 := fun (q52 : Tropic.Good Mist.kit true true q11) => Tropic.Step.pos_one _ (@Iff.mp _ _ (Mist.Rule.eq_sign _ q10 true hs) (@Iff.mp _ _ q37 q52))
   have q55 := Tropic.Lin.ofGood _ _ true q7 true _ _ q25 (Mist.Rule.bridge_lr q11 q13 false q45 q54)
   have q56 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9)) q51 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) q55
   let q58 : ℝ := Tropic.Op.sub Mist.kit q2 q5
   have q64 := fun (q60 : Tropic.Good Mist.kit true true q5) => have q61 := (Tropic.Step.prod_sign _ _ _ q13 rfl _ _ (Classical.byContradiction q40) (@Iff.mp _ _ q41 q60) :); have q62 := (Iff.mp q37
     (Mist.Rule.bridge_nn q11 q13 true q45 q61) :); have q63 := (@Iff.mp (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ q10 true hs) q62 :); (Tropic.Step.pos_one _ q63 :)
   have q66 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q16 q4 _ (Tropic.spot_intro Mist.kit q16 4 q4 25 rfl rfl) _ _ (@Tropic.spot_intro _ q16 1 _ 25 rfl rfl) _ _ q22 rfl)
   have q67 := Tropic.spot_intro Mist.kit q16 12 (Tropic.Op.sub Mist.kit q14 q9) 25 rfl rfl
   have q68 := Tropic.Lin.radd _ _ _ _ q67 _ _ (Tropic.spot_intro Mist.kit q16 5 q9 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q16 10 q14 25 rfl rfl) (Tropic.Op.subRow Mist.kit q14 q9)
   have q69 := Tropic.Lin.rzPlus _ _ _ q66 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q68)
   have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q16 _ (@Tropic.Lin.radd _ q16 q6 _ (Tropic.spot_intro Mist.kit q16 0 q6 25 rfl rfl) _ _ (@Tropic.spot_intro _ q16 1 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q16 2 _ 25 rfl rfl)
     (@Mist.Rule.log_inv q3)) _ (@Tropic.Lin.rzPlus _ q16 _ (@Tropic.Lin.rzNeg _ q16 _ q17) _ (Tropic.Lin.rzNeg _ _ _ q19))) _ q69
   have q71 := Tropic.spot_intro Mist.kit q16 2 (Tropic.Step.zero Mist.kit) 25 rfl rfl
   have q72 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q73 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q70) (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q71 q72)
   have q74 := Tropic.Step.of_zero Mist.kit q15 true (Mist.Rule.log_mul _ _ _ rfl q49)
   have q75 := Tropic.Lin.ofGood Mist.kit q16 true q7 true q15 (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.spot_intro Mist.kit q16 9 q15 25 rfl rfl) q74
   have q79 := fun (q76 : Tropic.Good Mist.kit true true q13) => have q77 := (Iff.mp q37 (Mist.Rule.bridge_nn q11 q13 true q45 q76) :); have q78 := (@Iff.mp (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q10)
     (Mist.Rule.eq_sign _ q10 true hs) q77 :); (Tropic.Step.pos_one _ q78 :)
   have q80 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q8)) (Tropic.Op.leSub Mist.kit q13 q8) (@weight_upper qi1 _ qi2 qi3 w x)
   have q81 := Tropic.Lin.ofGood _ _ true q7 true _ _ q67 (Mist.Rule.bridge_lr q13 q8 false q80 q79)
   have q82 := Tropic.Lin.plus Mist.kit q16 true q7 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q75 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12))) q81
   have q83 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q18 q30) _ q82
   have q85 := fun (q65 : ¬Tropic.Good Mist.kit true true q7) => Tropic.Lin.finish Mist.kit q16 true q7 true (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.spot_intro Mist.kit q16 3 q7 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 25 12)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))))) (Tropic.Pack.spot (Nat.pow 25 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 12)))))) (Tropic.Lin.plus _ _ _ _ _ q73 _ q83) 0 (@Tropic.checked _ q16 _ 25 rfl rfl) q65
   have q87 := fun (q59 : ¬Tropic.Good Mist.kit true true q58) => Mist.Rule.bridge_s _ _ false q59 q64 (Classical.byContradiction q85)
   have q93 := fun (q1 : ¬q2 = q3⁻¹) => have q90 := (fun (q57 : Tropic.Good Mist.kit true false q58) => have q88 := (Tropic.Step.sign_zero _ _ q57 (Classical.byContradiction q87) :); have q89 := (@Iff.mpr _
     (Tropic.Good Mist.kit false false q58) (Tropic.Op.eqSub Mist.kit q2 q5) q88 :); (q1 q89 :) :); have q91 := (Mist.Rule.bridge_sr q2 q5 false q90 (@Iff.mp _ _ q33 (@weight_pos qi1 _ qi2 qi3 w x)) :);
     (Tropic.Lin.finish Mist.kit q16 true q7 false (Tropic.Pack.spot (Nat.pow 25 3)) (@Tropic.spot_intro _ _ 3 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
        (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 25 4)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9))
        (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 25 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))
        (Tropic.Lin.plus _ _ _ _ _ q31 _ q56) 0 (@Tropic.checked _ q16 _ 25 rfl rfl) q91 :)
   exact Classical.byContradiction q93)

lemma dup_coeff_le (w : World) (i d) : w.v ((X.dup i).coeff d) ≤ X.slack w :=
  (X.metricLaws w).dup i d

lemma addPoly_coeff_le (w : World) (i j d) : w.v ((X.addPoly i j).coeff d) ≤ X.slack w :=
  (X.metricLaws w).addPoly i j d

lemma chord_add_le (w : World) (x y x' y' : X) :
    X.chord w (x + y) (x' + y') ≤ X.slack w * max (X.chord w x x') (X.chord w y y') :=
  (X.metricLaws w).add x y x' y'

end AV

end SAV
