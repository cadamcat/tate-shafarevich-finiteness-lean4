-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.EC.World

/-!
# Sup norm at a world

We write `w.sup x` for the maximum of the absolute values `w.v` across a
finite tuple `x`. For the empty tuple, this is zero. No instance is built in
order to vary the world smoothly.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

variable (w : World) {ι : Type*}

/-- Maximum absolute value in a finite tuple (zero if empty). -/
def sup (x : ι → ℂ) : ℝ := ⨆ i, w.v (x i)

lemma sup_of_isEmpty [IsEmpty ι] (x : ι → ℂ) : w.sup x = 0 := by
  simp [sup]

lemma sup_le_of_nonempty [Nonempty ι] {x : ι → ℂ} {r : ℝ} (h : ∀ i, w.v (x i) ≤ r) :
    w.sup x ≤ r := ciSup_le h

lemma sup_le {x : ι → ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, w.v (x i) ≤ r) :
    w.sup x ≤ r := by
  cases isEmpty_or_nonempty ι
  · simpa [sup_of_isEmpty] using hr
  · exact w.sup_le_of_nonempty h

lemma sup_congr {w' : World} {x y : ι → ℂ} (h : ∀ i, w.v (x i) = w'.v (y i)) :
    w.sup x = w'.sup y := by simp only [sup, h]

@[simp] lemma sup_neg (x : ι → ℂ) : w.sup (-x) = w.sup x :=
  w.sup_congr (fun _ => w.v.map_neg _)

lemma sup_sub_comm (x y : ι → ℂ) : w.sup (x - y) = w.sup (y - x) := by
  rw [← neg_sub y, sup_neg]


@[simp] lemma sup_zero : w.sup (0 : ι → ℂ) = 0 := by
  cases isEmpty_or_nonempty ι
  · exact w.sup_of_isEmpty _
  · simp [sup]

variable [Finite ι]

lemma exists_eq_sup [Nonempty ι] (x : ι → ℂ) :
    ∃ i, w.v (x i) = w.sup x :=
  exists_eq_ciSup_of_finite

lemma le_sup (x : ι → ℂ) (i : ι) : w.v (x i) ≤ w.sup x :=
  le_ciSup (Set.finite_range (fun i => w.v (x i))).bddAbove i

lemma sup_lt_of_nonempty [Nonempty ι] {x : ι → ℂ} {r : ℝ} (h : ∀ i, w.v (x i) < r) :
    w.sup x < r := by
  obtain ⟨i, hi⟩ := w.exists_eq_sup x
  exact hi ▸ h i

lemma sup_lt {x : ι → ℂ} {r : ℝ} (hr : 0 < r) (h : ∀ i, w.v (x i) < r) :
    w.sup x < r := by
  cases isEmpty_or_nonempty ι
  · simpa [sup_of_isEmpty] using hr
  · exact w.sup_lt_of_nonempty h

lemma sup_nonneg (x : ι → ℂ) : 0 ≤ w.sup x := by
  rcases isEmpty_or_nonempty ι with h | h
  · simp [sup_of_isEmpty]
  · exact (w.v.nonneg _).trans (w.le_sup x h.some)

@[simp] lemma sup_eq_zero {x : ι → ℂ} : w.sup x = 0 ↔ x = 0 := by
  refine ⟨fun h => funext fun i => ?_, by rintro rfl; exact w.sup_zero⟩
  exact w.v.eq_zero.mp (le_antisymm ((w.le_sup x i).trans h.le) (w.v.nonneg _))



lemma sup_pos {x : ι → ℂ} : 0 < w.sup x ↔ x ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                                                       rename_i qi1
                                                       let q2 := sup w x
                                                       have q3 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
                                                       have q18 := fun (q1 : ¬(0 < q2 ↔ x ≠ 0)) => have q12 := (fun (q6 : ¬x = 0) => have q10 := (fun (q7 : ¬Tropic.Good Mist.kit true true q2) => have q8 := (@Iff.mpr (0 < q2)
                                                         (¬Tropic.Good Mist.kit true true q2) q3 q7 :); have q9 := (Tropic.Op.iffPos _ _ q8 (Iff.mpr (Iff.refl (¬x = 0)) q6) :); (q1 q9 :) :); have q11 := (Tropic.Step.sign_zero Mist.kit q2
                                                         (@sup_nonneg w _ qi1 x) (Classical.byContradiction q10) :); (q6 (Iff.mp (@sup_eq_zero w _ qi1 x) q11) :) :); have q14 := (fun (q5 : ¬x = 0) => Iff.mp (Iff.refl (¬x = 0)) q5
                                                         (Classical.byContradiction q12) :); have q15 := (fun (q4 : ¬0 < q2) => q1 (Tropic.Op.iffNeg _ _ q4 q14) :); have q16 := (Iff.mpr (@sup_eq_zero w _ qi1 x)
                                                         (Classical.byContradiction q12) :); (@Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q3 (Classical.byContradiction q15) (Tropic.Step.of_zero Mist.kit q2 true q16) :)
                                                       exact Classical.byContradiction q18)

@[simp] lemma sup_smul (a : ℂ) (x : ι → ℂ) :
    w.sup (a • x) = w.v a * w.sup x := by
  cases isEmpty_or_nonempty ι
  · simp [sup_of_isEmpty]
  apply le_antisymm
  · refine w.sup_le_of_nonempty fun i => ?_
    change w.v (a * x i) ≤ _
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := DFunLike.coe (v w) (a * x i)
     let q3 := DFunLike.coe (v w) a
     let q4 := sup w x
     let q5 := Real.log q4
     let q6 : ℝ := Tropic.Op.add Mist.kit (Real.log q3) q5
     let q7 : ℝ := Tropic.Op.mul Mist.kit q3 q4
     let q8 := Real.log q7
     let q9 : ℝ := Tropic.Op.sub Mist.kit q6 q8
     let q10 := Real.log q2
     let q11 : ℝ := Tropic.Op.sub Mist.kit q10 q8
     let q12 := DFunLike.coe (v w) (x i)
     let q13 := Real.log q12
     let q14 : ℝ := Tropic.Op.mul Mist.kit q3 q12
     let q15 := Real.log q14
     let q16 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q13) q15
     let q17 : (Tropic.Basis Mist.kit) := { base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => q5) fun h => q6)) (Tropic.fork Mist.kit 3
                                              (fun h => q9) (Tropic.fork Mist.kit 4 (fun h => q8) fun h => q11))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q10) (Tropic.fork Mist.kit 7 (fun h =>
       Tropic.Op.sub Mist.kit q13 q5) fun h => q13)) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) q13) (Tropic.fork Mist.kit 10 (fun h => q16) fun h => q15))) }
     have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 3 q9 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 4 q8 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 2 q6 25 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
     have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 5 q11 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 4 q8 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 6 q10 25 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q8)
     have q20 := Tropic.Lin.rzNeg Mist.kit q17 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))) q19
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 25 rfl rfl) rfl)) _
       (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
     have q22 := Mist.Rule.eq_log _ _ (@Mist.Abs.mul ℂ Complex.instField (v w) a (x i))
     have q23 := Tropic.Lin.req Mist.kit q17 q10 (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.spot_intro Mist.kit q17 6 q10 25 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.spot_intro Mist.kit q17 11 q15 25 rfl rfl) q22
     have q24 := Tropic.Lin.rzNeg Mist.kit q17 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))) q23
     have q25 := Tropic.spot_intro Mist.kit q17 9 (Tropic.Op.add Mist.kit (Real.log q3) q13) 25 rfl rfl
     have q26 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q13) q15
     have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q17 10 q16 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 11 q15 25 rfl rfl) _ _ q25 q26
     have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) _ q24
     have q29 := Tropic.spot_intro Mist.kit q17 7 (Tropic.Op.sub Mist.kit q13 q5) 25 rfl rfl
     have q30 := Tropic.Lin.radd _ _ _ _ q29 _ _ (Tropic.spot_intro Mist.kit q17 1 q5 25 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q17 8 q13 25 rfl rfl) (Tropic.Op.subRow Mist.kit q13 q5)
     have q31 := Tropic.spot_intro Mist.kit q17 0 (Real.log q3) 25 rfl rfl
     have q32 := Tropic.Lin.radd _ _ _ _ q31 _ _ (Tropic.spot_intro Mist.kit q17 8 q13 25 rfl rfl) _ _ q25 rfl
     have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q30 _ q32) _ q28
     have q34 := Tropic.Lin.ofZero _ _ true q11 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q33)
     let q37 : ℝ := Tropic.Op.sub Mist.kit q2 q7
     have q40 := Tropic.Step.prod_sign Mist.kit q3 q4 q7 rfl false false (@And.left _ _ (@Mist.Abs.basic _ _ _ a)) (@sup_nonneg w _ qi1 x)
     have q41 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.mul ℂ Complex.instField (v w) a (x i))
     have q46 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q4)) (Tropic.Op.leSub Mist.kit q12 q4) (@le_sup w _ qi1 x i)
     have q72 := fun (q1 : ¬q2 ≤ q3 * q4) => have q39 := (fun (q36 : Tropic.Good Mist.kit true true q37) => have q38 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q37) (Tropic.Op.leSub Mist.kit q2 q7) q36 :); (q1 q38 :) :);
       have q44 := (fun (q35 : Tropic.Good Mist.kit false false q3) => have q42 := (Tropic.Step.prod_sign _ _ q12 q14 rfl _ false (Tropic.Step.of_zero Mist.kit q3 true q35) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) :); have q43 := (@Iff.mpr
       (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q14) q41 q42 :); (Mist.Rule.bridge_pn q2 q7 false q39 q40 q43 :) :); have q50 := (fun (q45 : Tropic.Good Mist.kit false false q4) =>
       have q47 := (Mist.Rule.bridge_nn q12 q4 true q46 (Tropic.Step.of_zero Mist.kit q4 true q45) :); have q48 := (Tropic.Step.prod_sign Mist.kit q3 q12 q14 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ a)) q47 :);
       have q49 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q14) q41 q48 :); (Mist.Rule.bridge_pn q2 q7 false q39 q40 q49 :) :); have q51 := (Tropic.Step.prod_nz Mist.kit q3 q4 q7 rfl q44 q50 :);
       have q52 := (Tropic.Step.of_zero Mist.kit q9 true (Mist.Rule.log_mul _ _ _ rfl q51) :); have q53 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro Mist.kit q17 3 q9 25 rfl rfl) q52 :);
       have q54 := (Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) q53 :); have q58 := (fun (q55 : Tropic.Good Mist.kit true true q12) => have q56 := (Tropic.Step.prod_sign _ q3 _ q14 rfl false _
       (@And.left _ _ (@Mist.Abs.basic _ _ _ a)) q55 :); have q57 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q14) q41 q56 :); (Mist.Rule.bridge_pn q2 q7 false q39 q40 q57 :) :);
       have q59 := (Tropic.Lin.ofGood _ _ true q11 true _ _ q29 (Mist.Rule.bridge_lr q12 q4 false q46 q58) :); have q63 := (fun (q60 : Tropic.Good Mist.kit false false q12) => have q61 := (Tropic.Step.prod_sign _ q3 _ q14 rfl false _
       (@And.left _ _ (@Mist.Abs.basic _ _ _ a)) (Tropic.Step.of_zero Mist.kit q12 true q60) :); have q62 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q14) q41 q61 :);
       (Mist.Rule.bridge_pn q2 q7 false q39 q40 q62 :) :); have q64 := (Tropic.Step.prod_nz Mist.kit q3 q12 q14 rfl q44 q63 :); have q65 := (Tropic.Step.of_zero Mist.kit q16 false (Mist.Rule.log_mul _ _ _ rfl q64) :);
       have q66 := (Tropic.Lin.ofGood Mist.kit q17 true q11 false q16 (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.spot_intro Mist.kit q17 10 q16 25 rfl rfl) q65 :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 25 7))) q59 (Tropic.Pack.spot (Nat.pow 25 10)) q66 :); have q70 := (fun (q68 : Tropic.Good Mist.kit true true q7) => Tropic.Step.prod_nz Mist.kit q3 q4 q7 rfl q44 q50 (Tropic.Step.sign_zero _ _ q40 q68) :);
       (Tropic.Lin.finish Mist.kit q17 true q11 true (Tropic.Pack.spot (Nat.pow 25 5)) (@Tropic.spot_intro _ _ 5 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3))
          (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 25 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
          (Nat.pow 25 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))) (Tropic.Pack.spot
          (Nat.pow 25 10)))) (Tropic.Lin.plus _ _ _ _ _ q54 _ q67) 0 (@Tropic.checked _ q17 _ 25 rfl rfl) (Mist.Rule.bridge_s q2 q7 false q39 q70) :)
     exact Classical.byContradiction q72)
  · obtain ⟨i, hi⟩ := w.exists_eq_sup x
    rw [← hi, ← map_mul]
    exact w.le_sup (a • x) i

lemma sup_add (x y : ι → ℂ) :
    w.sup (x + y) ≤ w.loss 2 * max (w.sup x) (w.sup y) := by
  refine w.sup_le (by (set_option backward.isDefEq.respectTransparency false in
                       rename_i qi1
                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q3 := loss w 2
                       have q5 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Step.one Mist.kit)
                       have q10 := fun (q8 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q8)
                       let q12 : ℝ := Tropic.Op.sup Mist.kit (sup w x) (sup w y)
                       have q13 := Mist.Rule.bridge_nn q12 (sup w y) false (Tropic.Op.maxY Mist.kit (sup w x) (sup w y)) (@sup_nonneg w _ qi1 y)
                       let q14 : ℝ := Tropic.Op.mul Mist.kit q3 q12
                       have q23 := fun (q1 : ¬0 ≤ q3 * max (sup w x) (sup w y)) => have q16 := (fun (q6 : q3 = 2 ∧ ¬Mist.Ultra (v w)) => have q7 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3
                         (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left q6) :); have q11 := (Mist.Rule.bridge_nn q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q7)
                         (Classical.byContradiction q10) :); have q15 := (Tropic.Step.prod_sign Mist.kit q3 q12 q14 rfl false false q11 q13 :); (q1 q15 :) :); have q17 := (And.left (Tropic.Op.orElim _ _ (loss_cases w 2) q16) :);
                         have q18 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Tropic.Step.one Mist.kit))) q5 q17 :); have q21 := (fun (q4 : Tropic.Good Mist.kit true false
                         (Tropic.Step.one Mist.kit)) => have q19 := (Mist.Rule.bridge_nn q3 (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero _ _ false q18) q4 :);
                         have q20 := (Tropic.Step.prod_sign Mist.kit q3 q12 q14 rfl false false q19 q13 :); (q1 q20 :) :); (Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q21) :)
                       exact Classical.byContradiction q23)) fun i => ?_
  rw [Pi.add_apply]
  exact (w.v_add _ _).trans (mul_le_mul_of_nonneg_left
    (max_le_max (w.le_sup x i) (w.le_sup y i)) (by (set_option backward.isDefEq.respectTransparency false in
                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    let q3 := loss w 2
                                                    have q5 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Step.one Mist.kit)
                                                    have q10 := fun (q8 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q8)
                                                    have q18 := fun (q1 : ¬0 ≤ q3) => have q12 := (fun (q6 : q3 = 2 ∧ ¬Mist.Ultra (v w)) => have q7 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3
                                                      (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left q6) :); have q11 := (Mist.Rule.bridge_nn q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q7)
                                                      (Classical.byContradiction q10) :); (q1 q11 :) :); have q13 := (And.left (Tropic.Op.orElim _ _ (loss_cases w 2) q12) :); have q14 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false
                                                      (Tropic.Op.sub Mist.kit q3 (Tropic.Step.one Mist.kit))) q5 q13 :); have q16 := (fun (q4 : Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) =>
                                                      have q15 := (Mist.Rule.bridge_nn q3 (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero _ _ false q14) q4 :); (q1 q15 :) :); (Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q16) :)
                                                    exact Classical.byContradiction q18)))

lemma sup_sub (x y : ι → ℂ) :
    w.sup (x - y) ≤ w.loss 2 * max (w.sup x) (w.sup y) := by
  simpa only [sub_eq_add_neg, sup_neg] using w.sup_add x (-y)

lemma sup_add_le (x y : ι → ℂ) :
    w.sup (x + y) ≤ w.sup x + w.sup y :=
  w.sup_le (add_nonneg (w.sup_nonneg _) (w.sup_nonneg _)) fun i =>
    (w.v.add_le _ _).trans (add_le_add (w.le_sup x i) (w.le_sup y i))


lemma sup_sub_le (x y : ι → ℂ) :
    w.sup (x - y) ≤ w.sup x + w.sup y := by
  simpa only [sub_eq_add_neg, sup_neg] using w.sup_add_le x (-y)

lemma sup_sum {κ : Type*} (s : Finset κ) (x : κ → ι → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, w.sup (x i) ≤ r) :
    w.sup (∑ i ∈ s, x i) ≤ w.loss s.card * r := by
  refine w.sup_le (mul_nonneg (by cases w <;> simp [loss]) hr) fun i => ?_
  rw [Finset.sum_apply]
  exact w.v_sum _ _ hr fun j hj => (w.le_sup (x j) i).trans (h j hj)

section Ultra

variable [Mist.Ultra w.v]

lemma sup_add_ultra (x y : ι → ℂ) :
    w.sup (x + y) ≤ max (w.sup x) (w.sup y) := by
  simpa only [w.loss_ultra, one_mul] using w.sup_add x y

lemma sup_sub_ultra (x y : ι → ℂ) :
    w.sup (x - y) ≤ max (w.sup x) (w.sup y) := by
  simpa only [w.loss_ultra, one_mul] using w.sup_sub x y

lemma sup_add_ultra' (x y : ι → ℂ) :
    w.sup (x + y) ≤ max (w.sup x) (w.sup y) ∧
    w.sup x ≤ max (w.sup (x + y)) (w.sup y) ∧
    w.sup y ≤ max (w.sup (x + y)) (w.sup x) :=
  ⟨w.sup_add_ultra _ _, by simpa using w.sup_sub_ultra (x+y) y,
    by simpa using w.sup_sub_ultra (x+y) x⟩


lemma sup_sub_ultra' (x y : ι → ℂ) :
    w.sup (x - y) ≤ max (w.sup x) (w.sup y) ∧
    w.sup x ≤ max (w.sup (x - y)) (w.sup y) ∧
    w.sup y ≤ max (w.sup (x - y)) (w.sup x) := by
  simpa only [sub_eq_add_neg, sup_neg] using w.sup_add_ultra' x (-y)

lemma sup_eq_of_sub_lt {x y : ι → ℂ} (h : w.sup (x - y) < w.sup y) :
    w.sup x = w.sup y := by (set_option backward.isDefEq.respectTransparency false in
                             rename_i qi1 qi2
                             let q2 := sup w x
                             let q3 := sup w y
                             let q4 := sup w (x - y)
                             have q5 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q4)
                             let q6 : ℝ := Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)
                             let q7 : ℝ := Tropic.Op.sup Mist.kit q4 q2
                             let q8 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
                             let q9 : ℝ := Tropic.Op.sup Mist.kit q4 q3
                             let q10 : (Tropic.Basis Mist.kit) := { base := 17, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q6) (Tropic.fork Mist.kit 1 (fun h => Real.log q4) fun h =>
                                                                      Real.log q3)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q4)) (Tropic.fork Mist.kit 4 (fun h => Real.log q7) fun h =>
                                                                      Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q7)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q8) (Tropic.fork Mist.kit 7 (fun h => Real.log q2)
                               fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q3))) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Real.log q9) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9))
                               (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q2)))) }
                             have q11 := Tropic.spot_intro Mist.kit q10 1 (Real.log q4) 17 rfl rfl
                             have q12 := Tropic.spot_intro Mist.kit q10 2 (Real.log q3) 17 rfl rfl
                             have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q10 0 q6 17 rfl rfl) _ _ q11 _ _ q12 q5
                             have q14 := Tropic.spot_intro Mist.kit q10 3 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q4)) 17 rfl rfl
                             have q15 := Tropic.spot_intro Mist.kit q10 4 (Real.log q7) 17 rfl rfl
                             have q16 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q4)
                             have q17 := Tropic.spot_intro Mist.kit q10 5 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q7)) 17 rfl rfl
                             have q18 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q7)
                             have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q11 _ _ q15 q16) _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q15 _ _ q12 q18)
                             have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ q19
                             have q22 := Tropic.spot_intro Mist.kit q10 7 (Real.log q2) 17 rfl rfl
                             have q23 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
                             have q24 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q10 6 q8 17 rfl rfl) _ _ q12 _ _ q22 q23
                             have q25 := Tropic.spot_intro Mist.kit q10 12 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q2)) 17 rfl rfl
                             have q26 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q2)
                             have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q25 _ _ q22 _ _ q15 q26) _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q15 _ _ q12 q18)
                             have q28 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q27)
                             have q31 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q7)) (Tropic.Op.leSub Mist.kit q3 q7) (@And.right _ _ (@And.right _ _ (@sup_sub_ultra' w ι qi1 qi2 x y)))
                             have q34 := fun (q32 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q4)) => have q33 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q4))
                               (Tropic.Op.leSub Mist.kit q3 q4) q32 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q4 q3) h q33 :)
                             have q35 := Mist.Rule.bridge_pn q3 q4 false q34 (@sup_nonneg w _ qi1 (x - y))
                             have q36 := Tropic.Lin.ofGood _ _ true q8 true _ _ q17 (Mist.Rule.bridge_lr q3 q7 false q31 q35)
                             let q39 : ℝ := Tropic.Op.sub Mist.kit q2 q3
                             have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q10 _ q24) _ (Tropic.Lin.rzNeg _ _ _ q13)
                             have q43 := Tropic.spot_intro Mist.kit q10 11 (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)) 17 rfl rfl
                             have q44 := Tropic.spot_intro Mist.kit q10 9 (Real.log q9) 17 rfl rfl
                             have q45 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log q4)
                             have q46 := Tropic.spot_intro Mist.kit q10 10 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)) 17 rfl rfl
                             have q47 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q9)
                             have q48 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q43 _ _ q11 _ _ q44 q45) _ (Tropic.Lin.radd _ _ _ _ q46 _ _ q44 _ _ q22 q47)
                             have q49 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q48)
                             have q52 := fun (q50 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit q3 q4)) => Iff.mp (Tropic.Op.ltNot Mist.kit q4 q3) h (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit q3 q4)
                               (@Tropic.Step.sign_cover _ _ q50))
                             have q55 := Tropic.spot_intro Mist.kit q10 8 (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q3)) 17 rfl rfl
                             have q56 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log q3)
                             have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q55 _ _ q12 _ _ q44 q56) _ (Tropic.Lin.radd _ _ _ _ q46 _ _ q44 _ _ q22 q47)
                             have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ q57
                             have q59 := Mist.Rule.bridge_np q9 q3 false (Tropic.Op.maxY Mist.kit q4 q3) q35
                             have q62 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q9)) (Tropic.Op.leSub Mist.kit q2 q9) (@And.left _ _ (@And.right _ _ (@sup_sub_ultra' w ι qi1 qi2 x y)))
                             have q93 := Tropic.Lin.ofGood _ _ true q6 true _ _ q17 (Mist.Rule.bridge_lr q3 q7 false q31 q35)
                             have q102 := fun (q1 : ¬q2 = q3) => have q90 := (fun (q21 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q7 q4)) => have q29 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q4 q2 q21) :);
                               have q30 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q2)) true q29 :); have q37 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12)))
                               (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q25 q30) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q36 :); have q64 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q4 q2 q21) :); have q67 := (fun
                               (q63 : Tropic.Good Mist.kit true true q2) => have q65 := (Mist.Rule.bridge_nn q3 q7 true q31 (Mist.Rule.bridge_nn q7 q2 true q64 q63) :); (Mist.Rule.bridge_pn q3 q4 false q34 (@sup_nonneg w _ qi1
                               (x - y)) q65 :) :); have q68 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q46 (Mist.Rule.bridge_lr q2 q9 false q62 q67) :); have q83 := (fun (q41 : ¬Tropic.Good Mist.kit true true q8) => have q72 := (fun
                               (q54 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q9 q4)) => have q60 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q4 q3 q54) :);
                               have q61 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q55 (Mist.Rule.bridge_lr q9 q3 false q60 q59) :); have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q61
                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))) q68 :); have q70 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q58) _ q69 :); (Tropic.Lin.finish Mist.kit q10 true q8 true
                               (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro Mist.kit q10 6 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6))
                               (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot
                               (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap
                               (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))))) q70 0
                               (@Tropic.checked _ q10 _ 17 rfl rfl) q41 :) :); have q73 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q72) :); have q75 := (fun (q53 : Tropic.Good Mist.kit true true q4) =>
                               Mist.Rule.bridge_np q9 q3 false (Tropic.Op.maxY Mist.kit q4 q3) q35 (Mist.Rule.bridge_nn q9 q4 true q73 q53) :); have q76 := (Mist.Rule.bridge_l q3 q4 false (Classical.byContradiction q52) q75 :);
                               have q77 := (Tropic.Lin.ofGood _ _ true q8 false _ _ (Tropic.spot_intro Mist.kit q10 0 q6 17 rfl rfl) q76 :); have q78 := (Tropic.Lin.plus _ _ _ _ _ q49 (Tropic.Pack.spot (Nat.pow 17 0)) q77 :);
                               have q79 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q72) :); have q80 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q4)) true q79 :);
                               have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q43 q80) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))) q68 :);
                               (Tropic.Lin.finish Mist.kit q10 true q8 true (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro Mist.kit q10 6 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Pack.swap
                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 11)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))))) (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                               (Nat.pow 17 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 10))))) (Tropic.Lin.plus _ _ _ _ _ q78 _ q81) 0 (@Tropic.checked _ q10 _ 17 rfl rfl) q41 :) :); have q85 := (fun
                               (q40 : ¬Tropic.Good Mist.kit true true q39) => Mist.Rule.bridge_s q2 q3 false q40 q35 (Classical.byContradiction q83) :); have q88 := (fun (q38 : Tropic.Good Mist.kit true false q39) =>
                               have q86 := (Tropic.Step.sign_zero _ _ q38 (Classical.byContradiction q85) :); have q87 := (@Iff.mpr _ (Tropic.Good Mist.kit false false q39) (Tropic.Op.eqSub Mist.kit q2 q3) q86 :); (q1 q87 :) :);
                               (Tropic.Lin.finish Mist.kit q10 true q8 false (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro Mist.kit q10 6 q8 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                               (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                               (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot
                               (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5)))))
                               (Tropic.Lin.plus _ _ _ _ _ q28 _ q37) 0 (@Tropic.checked _ q10 _ 17 rfl rfl) (Mist.Rule.bridge_sr q2 q3 false q88 q67) :) :); have q91 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q90) :);
                               have q92 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q4)) true q91 :); have q94 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))
                               (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q14 q92) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))) q93 :); have q95 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q20) _ q94 :);
                               have q97 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q90) :); have q100 := (fun (q96 : Tropic.Good Mist.kit true true q4) => have q98 := (Mist.Rule.bridge_nn q3 q7 true q31
                               (Mist.Rule.bridge_nn q7 q4 true q97 q96) :); (Mist.Rule.bridge_pn q3 q4 false q34 (@sup_nonneg w _ qi1 (x - y)) q98 :) :);
                               (Tropic.Lin.finish Mist.kit q10 true q6 true (Tropic.Pack.spot (Nat.pow 17 0)) (@Tropic.spot_intro _ _ 0 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                  (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 5)) (Tropic.Pack.spot
                                  (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) q95 0
                                  (@Tropic.checked _ q10 _ 17 rfl rfl) (Mist.Rule.bridge_s q3 q4 false q34 q100) :)
                             exact Classical.byContradiction q102)

end Ultra

omit [Finite ι]

section Arch

lemma sup_eq_norm_map [Fintype ι] (g : ℂ ≃+* ℂ) (x : ι → ℂ) :
    (inf g).sup x = ‖fun i => g (x i)‖ := by
  apply le_antisymm
  · exact (inf g).sup_le (norm_nonneg _) fun i => norm_le_pi_norm (fun i => g (x i)) i
  · exact (pi_norm_le_iff_of_nonneg ((inf g).sup_nonneg _)).mpr fun i => (inf g).le_sup x i

lemma sup_one_eq_norm [Fintype ι] (x : ι → ℂ) :
    (inf 1).sup x = ‖x‖ :=
  sup_eq_norm_map 1 x

end Arch

end OAI.NumberTheory.RankCircuits.EC.World
