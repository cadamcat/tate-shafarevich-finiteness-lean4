-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.Metric.Chord
public import OAI.NumberTheory.ShaAV.Metric.API

/-!
# Group operations and chordal distance

We record elementary consequences of `MetricKit`: Lipschitz translations,
which are actually isometries in the good case, where we also have separation
of prime-to-residue-characteristic torsion.

We also introduce `gap`, the supremum of the translated chordal distances:
invariant everywhere and bounded by a constant times the chordal distance.
This can simplify long chains of estimates in the ultrametric case. In
particular, *all* integer multiplications are uniformly Lipschitz there.
-/

public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV.AV

variable (X : AV) (w : World)

section

variable (x y z : X)

/-- Invariant version of the chordal distance. -/
@[expose] def gap : ℝ :=
  ⨆ z, X.chord w (x + z) (y + z)

lemma gap_le {x y : X} {r : ℝ} (h : ∀ z, X.chord w (x + z) (y + z) ≤ r) :
    X.gap w x y ≤ r :=
  ciSup_le h

lemma le_gap : X.chord w (x + z) (y + z) ≤ X.gap w x y :=
  le_ciSup (f := fun z => X.chord w (x + z) (y + z)) (by
    use w.loss 2
    rintro _ ⟨z, rfl⟩
    exact X.chord_le ..) z

lemma chord_le_gap : X.chord w x y ≤ X.gap w x y := by
  simpa using X.le_gap w x y 0

lemma gap_nonneg : 0 ≤ X.gap w x y := by (set_option backward.isDefEq.respectTransparency false in
                                          have q3 := Tropic.Op.leSub Mist.kit (PV.chord X.toPV w x y) (gap X w x y)
                                          have q4 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (PV.chord X.toPV w x y) (gap X w x y))) q3 (chord_le_gap X w x y)
                                          have q6 := fun (q2 : ¬Tropic.Good Mist.kit true false (gap X w x y)) => Mist.Rule.bridge_np (PV.chord X.toPV w x y) (gap X w x y) true q4 q2 (PV.chord_nonneg X.toPV w x y)
                                          have q7 := fun (q1 : ¬0 ≤ gap X w x y) => q1 (Classical.byContradiction q6)
                                          exact Classical.byContradiction q7)

lemma gap_comm : X.gap w x y = X.gap w y x :=
  iSup_congr fun _ => X.chord_comm ..

@[simp] lemma gap_self : X.gap w x x = 0 := by simp [gap]

@[simp] lemma gap_eq_zero : X.gap w x y = 0 ↔ x = y := by
  refine ⟨fun h => ?_, by rintro rfl; exact X.gap_self ..⟩
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := Tropic.Op.leSub Mist.kit (PV.chord X.toPV w x y) (gap X w x y)
   have q3 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (PV.chord X.toPV w x y) (gap X w x y))) q2 (chord_le_gap X w x y)
   have q4 := Mist.Rule.eq_sign _ (Tropic.Step.zero Mist.kit) true h
   have q5 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q6 := @Iff.mpr (Tropic.Good Mist.kit true true (gap X w x y)) (Tropic.Good Mist.kit true true (Tropic.Step.zero Mist.kit)) q4 q5
   have q7 := Mist.Rule.bridge_nn (PV.chord X.toPV w x y) (gap X w x y) true q3 q6
   have q8 := Tropic.Step.sign_zero Mist.kit (PV.chord X.toPV w x y) (PV.chord_nonneg X.toPV w x y) q7
   have q9 := fun (q1 : ¬x = y) => q1 (Iff.mp (@PV.chord_eq_zero X.toPV w x y) q8)
   exact Classical.byContradiction q9)

lemma gap_le_loss : X.gap w x y ≤ w.loss 2 :=
  X.gap_le w fun _ => X.chord_le ..

@[simp] lemma gap_add_right : X.gap w (x + z) (y + z) = X.gap w x y := by
  apply le_antisymm
  · refine X.gap_le w fun u => ?_
    rw [add_assoc, add_assoc]
    exact X.le_gap ..
  · refine X.gap_le w fun u => ?_
    simpa [add_assoc] using X.le_gap w (x+z) (y+z) (-z+u)

@[simp] lemma gap_add_left : X.gap w (x + y) (x + z) = X.gap w y z := by
  rw [add_comm x, add_comm x, gap_add_right]

@[simp] lemma gap_sub_zero : X.gap w (x - y) 0 = X.gap w x y := by
  rw [← X.gap_add_right w _ _ y, sub_add_cancel, zero_add]

lemma gap_eq {x y z t : X} (h : x - y = z - t) : X.gap w x y = X.gap w z t := by
  rw [← gap_sub_zero, h, gap_sub_zero]

@[simp] lemma gap_neg : X.gap w (-x) (-y) = X.gap w x y := by
  rw [gap_comm]
  exact X.gap_eq w (by abel)

@[simp] lemma gap_neg_zero : X.gap w (-x) 0 = X.gap w x 0 := by
  simpa using X.gap_neg w x 0

end

section

variable [Mist.Ultra w.v] (x y z t : X)

lemma gap_triangle :
    X.gap w x z ≤ max (X.gap w x y) (X.gap w y z) :=
  X.gap_le w fun u => (X.chord_triangle_ultra w _ (y+u) _).trans
    (max_le_max (X.le_gap ..) (X.le_gap ..))

lemma gap_add :
    X.gap w (x + y) (z + t) ≤ max (X.gap w x z) (X.gap w y t) := by
  simpa using X.gap_triangle w (x+y) (z+y) (z+t)

lemma gap_sub :
    X.gap w (x - y) (z - t) ≤ max (X.gap w x z) (X.gap w y t) := by
  simpa only [sub_eq_add_neg, gap_neg] using X.gap_add w x (-y) z (-t)

lemma gap_nsmul (n : ℕ) (x y : X) :
    X.gap w (n • x) (n • y) ≤ X.gap w x y := by
  induction n with
  | zero => simpa using X.gap_nonneg w x y
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul]
    exact (X.gap_add ..).trans (max_le ih le_rfl)

lemma gap_zsmul (n : ℤ) (x y : X) :
    X.gap w (n • x) (n • y) ≤ X.gap w x y := by
  cases n with
  | ofNat m => simpa using X.gap_nsmul w m x y
  | negSucc m =>
    rw [negSucc_zsmul, negSucc_zsmul, gap_neg]
    exact X.gap_nsmul ..

end

variable [MetricKit] [X.Standard] [X.Algebraic]

section

variable (x y z t : X)

lemma chord_add_right_le :
    X.chord w (x + z) (y + z) ≤ X.slack w * X.chord w x y := by
  simpa [max_eq_left (X.chord_nonneg w x y)] using X.chord_add_le w x z y z

lemma chord_add_left_le :
    X.chord w (x + y) (x + z) ≤ X.slack w * X.chord w y z := by
  rw [add_comm x, add_comm x]
  exact X.chord_add_right_le ..

lemma gap_le_chord : X.gap w x y ≤ X.slack w * X.chord w x y :=
  X.gap_le w (X.chord_add_right_le w x y)

lemma chord_of_sub_eq {x y z t : X} (h : x - y = z - t) :
    X.chord w x y ≤ X.slack w * X.chord w z t :=
  (X.chord_le_gap ..).trans ((X.gap_eq w h).le.trans (X.gap_le_chord ..))

lemma chord_neg_le :
    X.chord w (-x) (-y) ≤ X.slack w * X.chord w x y := by
  rw [X.chord_comm]; exact X.chord_of_sub_eq w (by abel)

lemma chord_sub_zero_le :
    X.chord w (x - y) 0 ≤ X.slack w * X.chord w x y :=
  X.chord_of_sub_eq w (sub_zero _)

lemma chord_le_sub_zero :
    X.chord w x y ≤ X.slack w * X.chord w (x - y) 0 :=
  X.chord_of_sub_eq w (sub_zero _).symm

lemma chord_sub_le :
    X.chord w (x - y) (z - t) ≤ X.slack w ^ 2 *
      max (X.chord w x z) (X.chord w y t) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  refine (X.chord_add_le ..).trans ?_
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := (slack X).toFun w
   let q3 := PV.chord X.toPV w x z
   let q4 := PV.chord X.toPV w (-y) (-t)
   let q5 := PV.chord X.toPV w y t
   let q6 : ℝ := Tropic.Op.sup Mist.kit q3 q4
   let q7 := Real.log q6
   let q8 : ℝ := Tropic.Op.mul Mist.kit q2 q6
   let q9 := Real.log q8
   let q10 : ℝ := Tropic.Op.pow Mist.kit q2 2
   let q11 : ℝ := Tropic.Op.sup Mist.kit q3 q5
   let q12 : ℝ := Tropic.Op.mul Mist.kit q10 q11
   let q13 := Real.log q12
   let q14 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) q13
   let q15 : ℝ := Tropic.Op.sub Mist.kit q9 q13
   let q16 : ℝ := Tropic.Op.mul Mist.kit q2 q5
   let q17 : (Tropic.Basis Mist.kit) := { base := 41, env := Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit q7 (Real.log q3)) (Tropic.fork Mist.kit 1
                                            (fun h => Real.log q3) fun h => q7)) (Tropic.fork Mist.kit 3 (fun h => Real.log q2) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q2) q7) fun h => Tropic.Op.sub Mist.kit
                                            (Tropic.Op.add Mist.kit (Real.log q2) q7) q9))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q9) (Tropic.fork Mist.kit 7 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit
                                            (Real.log q11) (Real.log q3))) (Tropic.fork Mist.kit 9 (fun h => Real.log q11) (Tropic.fork Mist.kit 10 (fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) fun h => q14))))
                                            (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 12 (fun h => q13) (Tropic.fork Mist.kit 13 (fun h => q15) fun h => Tropic.Op.sub Mist.kit (Real.log
     (Tropic.Step.one Mist.kit)) (Real.log q2))) (Tropic.fork Mist.kit 15 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit q7 (Real.log q4)) fun h => Real.log q4)))
     (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q5)) (Tropic.fork Mist.kit 19 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q5)))
     (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q5)) (Real.log q16)) (Tropic.fork Mist.kit 22 (fun h => Real.log q16) fun h => Tropic.Op.sub Mist.kit (Real.log q4)
     (Real.log q16))))) }
   have q18 := Tropic.spot_intro Mist.kit q17 5 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q7) q9) 41 rfl rfl
   have q19 := Tropic.spot_intro Mist.kit q17 4 (Tropic.Op.add Mist.kit (Real.log q2) q7) 41 rfl rfl
   have q20 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q7) q9
   have q21 := Tropic.Lin.radd _ _ _ _ q18 _ _ (Tropic.spot_intro Mist.kit q17 6 q9 41 rfl rfl) _ _ q19 q20
   have q22 := Tropic.spot_intro Mist.kit q17 7 (Real.log q10) 41 rfl rfl
   have q23 := Tropic.spot_intro Mist.kit q17 3 (Real.log q2) 41 rfl rfl
   have q24 := Tropic.Lin.rscale _ _ _ _ q22 _ _ q23 _ _ (Mist.Rule.log_pow q2 2)
   have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q24
   have q26 := Tropic.spot_intro Mist.kit q17 1 (Real.log q3) 41 rfl rfl
   have q27 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q17 0 _ 41 rfl rfl) _ _ q26 _ _ (Tropic.spot_intro Mist.kit q17 2 q7 41 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log q3))
   have q28 := Tropic.Lin.radd _ _ _ _ q23 _ _ (Tropic.spot_intro Mist.kit q17 2 q7 41 rfl rfl) _ _ q19 rfl
   have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q28) _ q25
   have q30 := Tropic.spot_intro Mist.kit q17 8 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q3)) 41 rfl rfl
   have q31 := Tropic.spot_intro Mist.kit q17 9 (Real.log q11) 41 rfl rfl
   have q32 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q3)
   have q33 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q30 _ _ q26 _ _ q31 q32)
   have q34 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q17 _ _ q22 _ _ q31 _ _ (@Tropic.spot_intro _ q17 10 _ 41 rfl rfl) rfl)
   have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 13 q15 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 12 q13 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 6 q9 41 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q13)
   have q36 := Tropic.spot_intro Mist.kit q17 15 (Real.log (Tropic.Step.one Mist.kit)) 41 rfl rfl
   have q37 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q2)
   have q38 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q17 14 _ 41 rfl rfl) _ _ q23 _ _ q36 q37
   have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q35) _ q38
   have q40 := Tropic.spot_intro Mist.kit q17 10 (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) 41 rfl rfl
   have q41 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log q11)) q13
   have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 11 q14 41 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 12 q13 41 rfl rfl) _ _ q40 q41
   have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q33 _ q34) _ (Tropic.Lin.rzPlus _ _ _ q42 _ q39)
   have q44 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q43)
   have q46 := Tropic.spot_intro Mist.kit q17 19 (Real.log q5) 41 rfl rfl
   have q47 := Tropic.spot_intro Mist.kit q17 18 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q5)) 41 rfl rfl
   have q48 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q5)
   have q49 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q47 _ _ q46 _ _ q31 q48)
   have q50 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ (Tropic.Lin.rzPlus _ _ _ q24 _ q49)
   have q51 := Tropic.spot_intro Mist.kit q17 17 (Real.log q4) 41 rfl rfl
   have q52 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q17 16 _ 41 rfl rfl) _ _ q51 _ _ (Tropic.spot_intro Mist.kit q17 2 q7 41 rfl rfl) (Tropic.Op.subRow Mist.kit q7 (Real.log q4))
   have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q52 _ q28) _ q50
   have q54 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q17 _ _ (@Tropic.spot_intro _ q17 21 _ 41 rfl rfl) _ _ (@Tropic.spot_intro _ q17 22 _ 41 rfl rfl) _ _ (@Tropic.spot_intro _ q17 20 _ 41 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q55 := Tropic.spot_intro Mist.kit q17 23 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q16)) 41 rfl rfl
   have q56 := Tropic.spot_intro Mist.kit q17 22 (Real.log q16) 41 rfl rfl
   have q57 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q16)
   have q58 := Tropic.Lin.rzPlus _ _ _ q54 _ (Tropic.Lin.radd _ _ _ _ q55 _ _ q56 _ _ q51 q57)
   have q59 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q17 _ _ q23 _ _ q46 _ _ (@Tropic.spot_intro _ q17 20 _ 41 rfl rfl) rfl) _ q58
   have q60 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q17 _ q34 _ (@Tropic.Lin.rzPlus _ q17 _ q42 _ (Tropic.Lin.rzNeg _ _ _ q35))) _ q59
   have q61 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q53 _ q60)
   have q62 := Tropic.spot_intro Mist.kit q17 16 (Tropic.Op.sub Mist.kit q7 (Real.log q4)) 41 rfl rfl
   have q69 := Mist.Rule.bridge_nn q11 q5 false (Tropic.Op.maxY Mist.kit q3 q5) (PV.chord_nonneg X.toPV w y t)
   have q70 := Tropic.Step.prod_sign _ _ _ _ rfl false false (Tropic.Step.pow_even Mist.kit q2 q10 1 rfl) q69
   have q77 := Mist.Rule.bridge_nn q6 q4 false (Tropic.Op.maxY Mist.kit q3 q4) (PV.chord_nonneg X.toPV w (-y) (-t))
   have q81 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q16)) (Tropic.Op.leSub Mist.kit q4 q16) (@chord_neg_le _ w qi1 qi2 qi3 y t)
   have q138 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
   have q139 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q2
   have q140 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q2)) q139 (Slack.one_le (slack X) w)
   have q141 := Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) q2 false q140 (Tropic.Step.pos_one Mist.kit)
   have q142 := Tropic.Lin.ofGood _ _ true q15 true _ _ (@Tropic.spot_intro _ q17 14 _ 41 rfl rfl) q141
   have q143 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q36 q138) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14))) q142
   have q149 := fun (q1 : (¬q2 * max q3 q4 ≤ q2 ^ 2 * max q3 q5 :)) => have q68 := (fun (q66 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q12)) => have q67 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
     (Tropic.Op.sub Mist.kit q8 q12)) (Tropic.Op.leSub Mist.kit q8 q12) q66 :); (q1 q67 :) :); have q72 := (fun (q65 : Tropic.Good Mist.kit false false q8) => Mist.Rule.bridge_pn q8 q12 false q68 q70
     (Tropic.Step.of_zero Mist.kit q8 true q65) :); have q73 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) q7) q9) false (Mist.Rule.log_mul _ _ _ rfl q72) :); have q79 := (fun
     (q76 : ¬Tropic.Good Mist.kit true false q2) => have q78 := (Tropic.Step.prod_sign Mist.kit q2 q6 q8 rfl true false (Tropic.Step.sign_cover _ _ q76) q77 :); (Mist.Rule.bridge_pn q8 q12 false q68 q70 q78 :) :); have q91 := (fun
     (q87 : Tropic.Good Mist.kit false false q10) => have q88 := (@Iff.mp (Tropic.Good Mist.kit false false q10) (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q10 1 rfl) q87 :);
     have q89 := (Tropic.Step.prod_left Mist.kit q2 q6 q8 (@Eq.refl ℝ q8) q88 :); (Mist.Rule.bridge_pn q8 q12 false q68 q70 (Tropic.Step.of_zero Mist.kit q8 true q89) :) :); have q101 := (fun (q99 : Tropic.Good Mist.kit false false q2) =>
     have q100 := (Tropic.Step.of_zero Mist.kit q8 true (Tropic.Step.prod_left Mist.kit q2 q6 q8 rfl q99) :); (Mist.Rule.bridge_pn q8 q12 false q68 q70 q100 :) :); have q120 := (fun (q45 : ¬Tropic.Good Mist.kit false false
     (Tropic.Op.sub Mist.kit q6 q3)) => have q63 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q3 q4 q45) :); have q64 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q7 (Real.log q4)) true q63 :);
     have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q62 q64) (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q18 q73) :);
     have q82 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q3 q4 q45) :); have q85 := (fun (q75 : Tropic.Good Mist.kit true true q5) => have q80 := (Tropic.Step.prod_sign _ _ _ q16 rfl _ _
     (Classical.byContradiction q79) q75 :); have q83 := (Mist.Rule.bridge_nn q6 q4 true q82 (Mist.Rule.bridge_nn q4 q16 true q81 q80) :); have q84 := (Tropic.Step.prod_sign Mist.kit q2 q6 q8 (@Eq.refl ℝ q8) false true
     (Classical.byContradiction q79) q83 :); (Mist.Rule.bridge_pn q8 q12 false q68 q70 q84 :) :); have q86 := (Mist.Rule.bridge_l q11 q5 false (Tropic.Op.maxY Mist.kit q3 q5) q85 :); have q94 := (fun
     (q92 : Tropic.Good Mist.kit false false q11) => Mist.Rule.bridge_np q11 q5 false (Tropic.Op.maxY Mist.kit q3 q5) q85 (Tropic.Step.of_zero Mist.kit q11 true q92) :); have q95 := (Tropic.Step.prod_nz Mist.kit q10 q11 q12
     (@Eq.refl ℝ q12) q91 q94 :); have q96 := (Tropic.Step.of_zero Mist.kit q14 true (Mist.Rule.log_mul _ _ _ rfl q95) :); have q97 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro Mist.kit q17 11 q14 41 rfl rfl) q96 :);
     have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 18)) (Tropic.Lin.ofGood _ _ true q15 false _ _ q47 q86) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11))) q97 :); have q106 := (fun
     (q102 : Tropic.Good Mist.kit false false q5) => have q103 := (Tropic.Step.prod_sign _ _ _ q16 rfl _ _ (Classical.byContradiction q79) (Tropic.Step.of_zero Mist.kit q5 true q102) :); have q104 := (Mist.Rule.bridge_nn q6 q4 true q82
     (Mist.Rule.bridge_nn q4 q16 true q81 q103) :); have q105 := (Tropic.Step.prod_sign Mist.kit q2 q6 q8 (@Eq.refl ℝ q8) false true (Classical.byContradiction q79) q104 :); (Mist.Rule.bridge_pn q8 q12 false q68 q70 q105 :) :);
     have q107 := (Tropic.Step.prod_nz Mist.kit q2 q5 q16 rfl q101 q106 :); have q108 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q5)) (Real.log q16)) false
     (Mist.Rule.log_mul _ _ _ rfl q107) :); have q109 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro _ q17 21 _ 41 rfl rfl) q108 :); have q112 := (fun (q110 : Tropic.Good Mist.kit true true q4) =>
     have q111 := (Tropic.Step.prod_sign Mist.kit q2 q6 q8 (@Eq.refl ℝ q8) false true (Classical.byContradiction q79) (Mist.Rule.bridge_nn q6 q4 true q82 q110) :); (Mist.Rule.bridge_pn q8 q12 false q68 q70 q111 :) :);
     have q113 := (Tropic.Lin.ofGood _ _ true q15 true _ _ q55 (Mist.Rule.bridge_lr q4 q16 false q81 q112) :); have q114 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 21)) q109 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 41 23))) q113 :); have q115 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q61 _ q74) _ (Tropic.Lin.plus _ _ _ _ _ q98 _ q114) :); have q118 := (fun (q116 : Tropic.Good Mist.kit true true q12) =>
     Tropic.Step.prod_nz Mist.kit q10 q11 q12 (@Eq.refl ℝ q12) q91 q94 (Tropic.Step.sign_zero _ _ q70 q116) :); (Tropic.Lin.finish Mist.kit q17 true q15 true (Tropic.Pack.spot (Nat.pow 41 13))
     (Tropic.spot_intro Mist.kit q17 13 q15 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Pack.spot
     (Nat.pow 41 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 3)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 18))
     (Tropic.Pack.spot (Nat.pow 41 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot
     (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 41 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 13)) (Tropic.Pack.spot (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.spot (Nat.pow 41 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 41 21)) (Tropic.Pack.spot (Nat.pow 41 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 23)) (Tropic.Pack.spot (Nat.pow 41 22)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16))) (Tropic.Pack.spot (Nat.pow 41 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 41 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 21)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 23)))))) q115 0 (@Tropic.checked _ q17 _ 41 rfl rfl)
     (Mist.Rule.bridge_s q8 q12 false q68 q118) :) :); have q121 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q120) :); have q122 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q7 (Real.log q3)) true q121 :);
     have q123 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro _ q17 0 _ 41 rfl rfl) q122 :); have q124 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0))) q123 (Tropic.Pack.spot (Nat.pow 41 5))
     (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q18 q73) :); have q126 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q120) :); have q128 := (fun (q125 : Tropic.Good Mist.kit true true q3) =>
     have q127 := (Tropic.Step.prod_sign Mist.kit q2 q6 q8 (@Eq.refl ℝ q8) false true (Classical.byContradiction q79) (Mist.Rule.bridge_nn q6 q3 true q126 q125) :); (Mist.Rule.bridge_pn q8 q12 false q68 q70 q127 :) :);
     have q129 := (Mist.Rule.bridge_l q11 q3 false (Tropic.Op.maxX Mist.kit q3 q5) q128 :); have q130 := (Tropic.Lin.ofGood _ _ true q15 false _ _ q30 q129 :); have q133 := (fun (q131 : Tropic.Good Mist.kit false false q11) =>
     Mist.Rule.bridge_np q11 q3 false (Tropic.Op.maxX Mist.kit q3 q5) q128 (Tropic.Step.of_zero Mist.kit q11 true q131) :); have q134 := (Tropic.Step.prod_nz Mist.kit q10 q11 q12 (@Eq.refl ℝ q12) q91 q133 :);
     have q135 := (Tropic.Step.of_zero Mist.kit q14 true (Mist.Rule.log_mul _ _ _ rfl q134) :); have q136 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro Mist.kit q17 11 q14 41 rfl rfl) q135 :);
     have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 41 8)) q130 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11))) q136 :); have q144 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q44 _ q124) _
     (Tropic.Lin.plus _ _ _ _ _ q137 _ q143) :); have q147 := (fun (q145 : Tropic.Good Mist.kit true true q12) => Tropic.Step.prod_nz Mist.kit q10 q11 q12 (@Eq.refl ℝ q12) q91 q133 (Tropic.Step.sign_zero _ _ q70 q145) :);
     (Tropic.Lin.finish Mist.kit q17 true q15 true (Tropic.Pack.spot (Nat.pow 41 13)) (@Tropic.spot_intro _ _ 13 _ 41 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 3)) (Tropic.Pack.spot
        (Nat.pow 41 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 5)) (Tropic.Pack.spot (Nat.pow 41 6))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 41 4))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 3)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.spot (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 41 7)) (Tropic.Pack.spot (Nat.pow 41 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.spot
        (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 13)) (Tropic.Pack.spot (Nat.pow 41 12)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot (Nat.pow 41 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 15))))))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 0))) (Tropic.Pack.spot (Nat.pow 41 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 11))))
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 14)))))) q144 0 (@Tropic.checked _ q17 _ 41 rfl rfl) (Mist.Rule.bridge_s q8 q12 false q68 q147) :)
   exact Classical.byContradiction q149)

end

lemma chord_nsmul_le [Mist.Ultra w.v] (n : ℕ) (x y : X) :
    X.chord w (n • x) (n • y) ≤ X.slack w * X.chord w x y :=
  (X.chord_le_gap ..).trans ((X.gap_nsmul w n x y).trans (X.gap_le_chord ..))

lemma chord_zsmul_le [Mist.Ultra w.v] (n : ℤ) (x y : X) :
    X.chord w (n • x) (n • y) ≤ X.slack w * X.chord w x y :=
  (X.chord_le_gap ..).trans ((X.gap_zsmul w n x y).trans (X.gap_le_chord ..))

section Good

variable {w} (hs : X.slack w = 1)
include hs

lemma gap_eq_chord (x y : X) : X.gap w x y = X.chord w x y := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2 qi3
   let q2 := gap X w x y
   let q3 := PV.chord X.toPV w x y
   let q4 := Real.log q2
   let q5 := Real.log q3
   let q6 := Tropic.Op.sub Mist.kit q4 q5
   let q7 := (slack X).toFun w
   let q8 := Tropic.Op.add Mist.kit (Real.log q7) q5
   let q9 := Tropic.Op.mul Mist.kit q7 q3
   let q10 := Real.log q9
   let q11 := Tropic.Op.sub Mist.kit q8 q10
   let q12 : (Tropic.Basis Mist.kit) := { base := 19, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q6) fun h => q5) (Tropic.fork Mist.kit 2 (fun h => q4) (Tropic.fork Mist.kit 3 (fun h =>
                                            Tropic.Op.sub Mist.kit q5 q4) fun h => Real.log q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => q8) (Tropic.fork Mist.kit 7 (fun h =>
     q11) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => Tropic.Op.sub Mist.kit q4 q10))) }
   have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 0 q6 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 2 q4 19 rfl rfl) (Tropic.Op.subRow Mist.kit q4 q5)
   have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 3 _ 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 2 q4 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 1 q5 19 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q4)
   have q15 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14)
   let q18 := Tropic.Op.sub Mist.kit q2 q3
   have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q12 _ q13) _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.req _ q12 _ _ (@Tropic.spot_intro _ q12 4 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ q12 5 _ 19 rfl rfl)
     (@Mist.Rule.eq_log q7 _ hs)))
   have q21 := Tropic.spot_intro Mist.kit q12 4 (Real.log q7) 19 rfl rfl
   have q22 := Tropic.Lin.radd _ _ _ _ q21 _ _ (Tropic.spot_intro Mist.kit q12 1 q5 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 6 q8 19 rfl rfl) rfl
   have q23 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 7 q11 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 8 q10 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 6 q8 19 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q10)
   have q24 := Tropic.spot_intro Mist.kit q12 9 (Tropic.Op.sub Mist.kit q4 q10) 19 rfl rfl
   have q25 := Tropic.Lin.radd _ _ _ _ q24 _ _ (Tropic.spot_intro Mist.kit q12 8 q10 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q12 2 q4 19 rfl rfl) (Tropic.Op.subRow Mist.kit q4 q10)
   have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q23) _ q25
   have q27 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q26)
   have q28 := Tropic.spot_intro Mist.kit q12 5 (Real.log (Tropic.Step.one Mist.kit)) 19 rfl rfl
   have q29 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
   have q30 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q27) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q28 q29)
   have q32 := Mist.Rule.eq_sign _ (Tropic.Step.one Mist.kit) true hs
   have q34 := fun (q31 : Tropic.Good Mist.kit false false q7) => have q33 := (@Iff.mp (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true (Tropic.Step.one Mist.kit)) q32 (Tropic.Step.of_zero Mist.kit q7 true q31) :);
     (Tropic.Step.pos_one _ q33 :)
   have q38 := fun (q36 : ¬Tropic.Good Mist.kit true false q7) => have q37 := (@Iff.mp (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true (Tropic.Step.one Mist.kit)) q32 (Tropic.Step.sign_cover _ _ q36) :);
     (Tropic.Step.pos_one _ q37 :)
   have q55 := fun (q19 : ¬Tropic.Good Mist.kit true true q18) => have q42 := (fun (q35 : Tropic.Good Mist.kit false false q3) => have q39 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Classical.byContradiction q38)
     (Tropic.Step.of_zero Mist.kit q3 true q35) :); have q40 := (Mist.Rule.bridge_nn q2 q9 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q9) (@gap_le_chord X w qi1 qi2 qi3 x y)) q39 :); (Mist.Rule.bridge_pn q2 q3 false q19
     (PV.chord_nonneg X.toPV w x y) q40 :) :); have q43 := (Tropic.Step.prod_nz Mist.kit q7 q3 q9 rfl q34 q42 :); have q44 := (Tropic.Step.of_zero Mist.kit q11 false (Mist.Rule.log_mul _ _ _ rfl q43) :);
     have q45 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro Mist.kit q12 7 q11 19 rfl rfl) q44 :); have q46 := (Mist.Rule.bridge_pn q2 q3 false q19 (PV.chord_nonneg X.toPV w x y) :); have q47 := (Mist.Rule.bridge_lr q2 q9 false
     (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q9) (@gap_le_chord X w qi1 qi2 qi3 x y)) q46 :); have q48 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 7)) q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))
     (Tropic.Lin.ofGood _ _ true q6 true _ _ q24 q47) :); have q53 := (fun (q49 : Tropic.Good Mist.kit true true q3) => have q50 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Classical.byContradiction q38) q49 :);
     have q51 := (Mist.Rule.bridge_nn q2 q9 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q9) (@gap_le_chord X w qi1 qi2 qi3 x y)) q50 :); (Mist.Rule.bridge_pn q2 q3 false q19 (PV.chord_nonneg X.toPV w x y) q51 :) :);
     (Tropic.Lin.finish Mist.kit q12 true q6 true (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro Mist.kit q12 0 q6 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 19 5)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 4)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 19 9)) (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q48) 0 (@Tropic.checked _ q12 _ 19 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q19 q53) :)
   have q60 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q2)) (Tropic.Op.leSub Mist.kit q3 q2) (chord_le_gap X w x y)
   have q62 := fun (q59 : ¬Tropic.Good Mist.kit true false q2) => Mist.Rule.bridge_np q3 q2 true q60 q59 (PV.chord_nonneg X.toPV w x y)
   have q71 := fun (q1 : ¬q2 = q3) => have q58 := (fun (q17 : Tropic.Good Mist.kit true false q18) => have q56 := (Tropic.Step.sign_zero _ _ q17 (Classical.byContradiction q55) :); have q57 := (@Iff.mpr _
     (Tropic.Good Mist.kit false false q18) (Tropic.Op.eqSub Mist.kit q2 q3) q56 :); (q1 q57 :) :); have q64 := (fun (q16 : Tropic.Good Mist.kit true true q3) => Mist.Rule.bridge_pn q2 q3 true q58 q16 (Classical.byContradiction q62) :);
     have q65 := (Tropic.Lin.ofGood _ _ true q6 true _ _ (@Tropic.spot_intro _ q12 3 _ 19 rfl rfl) (Mist.Rule.bridge_lr q3 q2 false q60 q64) :); have q66 := (Tropic.Lin.plus _ _ _ _ _ q15 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 3))) q65 :); have q69 := (fun (q67 : Tropic.Good Mist.kit true true q2) => Mist.Rule.bridge_pn q2 q3 true q58 (Mist.Rule.bridge_nn q3 q2 true q60 q67) (Classical.byContradiction q62) :);
     (Tropic.Lin.finish Mist.kit q12 true q6 false (Tropic.Pack.spot (Nat.pow 19 0)) (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0))
        (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 19 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) q66 0 (@Tropic.checked _ q12 _ 19 rfl rfl) (Mist.Rule.bridge_sr q2 q3 false q58 q69) :)
   exact Classical.byContradiction q71)

lemma chord_add_right (x y z : X) : X.chord w (x + z) (y + z) = X.chord w x y := by
  simp [← X.gap_eq_chord hs]

lemma chord_add_left (x y z : X) : X.chord w (x + y) (x + z) = X.chord w y z := by
  simp [← X.gap_eq_chord hs]

lemma chord_sub_zero (x y : X) : X.chord w (x - y) 0 = X.chord w x y := by
  simp [← X.gap_eq_chord hs]

lemma chord_neg (x y : X) : X.chord w (-x) (-y) = X.chord w x y := by
  simp [← X.gap_eq_chord hs]

variable [Mist.Ultra w.v] {n : ℕ} (hn : w.v n = 1) {x y : X}
include hn

lemma chord_nsmul_zero (hx : X.chord w x 0 < 1) :
    X.chord w (n • x) 0 = X.chord w x 0 :=
  (X.metricLaws w).nsmul hs n hn x hx

lemma chord_nsmul (hx : X.chord w x y < 1) :
    X.chord w (n • x) (n • y) = X.chord w x y := by
  rw [← X.chord_sub_zero hs, ← smul_sub,
      X.chord_nsmul_zero hs hn (by rwa [X.chord_sub_zero hs]),
      X.chord_sub_zero hs]

lemma eq_of_nsmul_eq (h : n • x = n • y) (hx : X.chord w x y < 1) : x = y :=
  (X.chord_eq_zero w).mp (by rw [← X.chord_nsmul hs hn hx, h, X.chord_self])

/-- Prime-to-residue-characteristic torsion is separated. -/
lemma torsion_sep (hne : x ≠ y) (h : n • x = n • y) : X.chord w x y = 1 :=
  le_antisymm (by (set_option backward.isDefEq.respectTransparency false in
                   rename_i qi1
                   let q2 := PV.chord X.toPV w x y
                   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                   let q4 := Tropic.Step.one Mist.kit
                   have q5 := Mist.Rule.eq_log _ q4 (@World.loss_ultra _ qi1 2)
                   let q6 := Real.log q2
                   let q7 := Tropic.Op.sub Mist.kit q6 (Real.log q4)
                   let q8 := World.loss w 2
                   let q9 := Real.log q8
                   let q10 : (Tropic.Basis Mist.kit) := { base := 11, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q4) (Tropic.fork Mist.kit 2 (fun h => q6) (Tropic.fork Mist.kit 3 (fun h =>
                     Tropic.Op.sub Mist.kit q6 q9) fun h => q9)) }
                   have q11 := Tropic.spot_intro Mist.kit q10 1 (Real.log q4) 11 rfl rfl
                   have q12 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q10 4 q9 11 rfl rfl) _ _ q11 q5
                   have q13 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q10 3 _ 11 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q10 4 q9 11 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q10 2 q6 11 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q9)
                   have q14 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q12)
                   have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q10 0 q7 11 rfl rfl) _ _ q11 _ _ (Tropic.spot_intro Mist.kit q10 2 q6 11 rfl rfl) (Tropic.Op.subRow Mist.kit q6 (Real.log q4))
                   have q16 := Tropic.Lin.rzNeg Mist.kit q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) q15
                   have q17 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q14)
                   have q20 := Mist.Rule.eq_sign _ q4 false (@World.loss_ultra _ qi1 2)
                   have q22 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q8)) (Tropic.Op.leSub Mist.kit q2 q8) (PV.chord_le X.toPV w x y)
                   have q24 := fun (q21 : ¬Tropic.Good Mist.kit true false q8) => Mist.Rule.bridge_np q2 q8 true q22 q21 (PV.chord_nonneg X.toPV w x y)
                   have q25 := @Iff.mp (Tropic.Good Mist.kit true false q8) (Tropic.Good Mist.kit true false q4) q20 (Classical.byContradiction q24)
                   have q27 := Tropic.spot_intro Mist.kit q10 3 (Tropic.Op.sub Mist.kit q6 q9) 11 rfl rfl
                   have q33 := fun (q1 : ¬q2 ≤ 1) => have q19 := (fun (q18 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q2 q4) q18) :);
                     have q26 := (Mist.Rule.bridge_lr q2 q8 false q22 (Mist.Rule.bridge_pn q2 q4 false q19 q25) :); have q28 := (Tropic.Lin.plus _ _ _ _ _ q17 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))
                     (Tropic.Lin.ofGood _ _ true q7 true _ _ q27 q26) :); have q31 := (fun (q29 : Tropic.Good Mist.kit true true q4) => have q30 := (Mist.Rule.bridge_nn q2 q8 true q22 (@Iff.mpr _ _ (@Mist.Rule.eq_sign q8 q4 _
                     (@World.loss_ultra _ qi1 2)) q29) :); (Mist.Rule.bridge_pn q2 q4 false q19 q25 q30 :) :);
                     (Tropic.Lin.finish Mist.kit q10 true q7 true (Tropic.Pack.spot (Nat.pow 11 0)) (@Tropic.spot_intro _ _ 0 _ 11 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.spot (Nat.pow 11 0)) (Tropic.Pack.spot (Nat.pow 11 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 3))
                        (Tropic.Pack.spot (Nat.pow 11 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 11 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 1)))))))
                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 11 3)))) q28 0 (@Tropic.checked _ q10 _ 11 rfl rfl) (Mist.Rule.bridge_s q2 q4 false q19 q31) :)
                   exact Classical.byContradiction q33)) (not_lt.mp fun hx => hne (X.eq_of_nsmul_eq hs hn h hx))

lemma exists_nsmul_eq_of_chord (h : X.chord w x (n • y) < 1) :
    ∃ z, n • z = x ∧ X.chord w z y = X.chord w x (n • y) := by
  rw [← X.chord_sub_zero hs] at h
  obtain ⟨u, hu, he⟩ := (X.metricLaws w).surj hs n hn _ h
  refine ⟨u+y, by rw [smul_add, he, sub_add_cancel], ?_⟩
  rw [← X.chord_sub_zero hs, add_sub_cancel_right,
      ← X.chord_nsmul_zero hs hn hu, he, X.chord_sub_zero hs]

lemma exists_nsmul_eq_near_zero (h : X.chord w x 0 < 1) :
    ∃ y, n • y = x ∧ X.chord w y 0 = X.chord w x 0 := by
  simpa using X.exists_nsmul_eq_of_chord hs hn (x := x) (y := 0) (by simpa)

lemma exists_torsion_near (h : X.chord w (n • x) 0 < 1) :
    ∃ t, n • t = 0 ∧ X.chord w x t = X.chord w (n • x) 0 := by
  rw [X.chord_comm] at h
  obtain ⟨t, ht, hxt⟩ := X.exists_nsmul_eq_of_chord hs hn h
  exact ⟨t, ht, by rw [X.chord_comm, hxt, X.chord_comm]⟩

end Good
end SAV.AV
