-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Bridge.Pole
public import OAI.NumberTheory.ShaAV.MX.Eval.Pole

/-!
# Normalized pole hyperplane

Postprocess root-of-unity avoidance. Keeping the evaluation at zero
exactly one costs one dependent coordinate; after coloring the
points by projected coordinates, avoidance again amounts to evaluating
a univariate polynomial at a root of unity.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC

variable {X : AV} {K L : Amb}

private def line (j : X.ι) (s : X.ι → ℂ) : X.ι → ℂ :=
  s + Pi.single j (1 - s ⬝ᵥ X.coord 0)

private lemma line_pole {j : X.ι} (hj : X.coord 0 j = 1) (hx : X.Rat K 0)
    (s : X.ι → ℂ) (hj' : s j = 0)
    (hs : ∀ i, s i ∈ K) (hb : ∀ (w : World) i, w.v (s i) ≤ 1) :
    MX.Pole X K (line j s) where
  mem i := by
    rw [line, Pi.add_apply, Pi.single_apply]
    refine K.add_mem (hs _) ?_
    split
    · exact K.sub_mem K.one_mem (K.sum_mem (fun i _ => K.mul_mem (hs i) (hx i)))
    · exact K.zero_mem
  zero := by rw [line, add_dotProduct, single_dotProduct, hj, mul_one]; ring
  bound w i := by
    have card : 1 ≤ (Fintype.card X.ι : ℝ) := by
      have : Nonempty X.ι := ⟨j⟩
      exact_mod_cast Fintype.card_pos (α := X.ι)
    have hd : w.v (s ⬝ᵥ X.coord 0) ≤ w.loss (Fintype.card X.ι) * X.size w 0 := by
      rw [← Finset.card_univ]
      refine w.v_sum _ _ (X.size_pos _ _).le ?_
      intro k _
      rw [map_mul]
      exact (mul_le_of_le_one_left (w.v.nonneg _) (hb w k)).trans (X.le_size ..)
    rw [line, Pi.add_apply, Pi.single_apply]
    split
    · next he =>
        rw [he, hj', zero_add]
        refine (w.v_sub _ _).trans ?_
        rw [show w.loss (2 * ↑(Fintype.card X.ι)) =
          w.loss 2 * w.loss (Fintype.card X.ι) by cases w <;> simp, mul_assoc]
        exact mul_le_mul_of_nonneg_left (max_le (by (set_option backward.isDefEq.respectTransparency false in
                                                     let q2 := DFunLike.coe (World.v w) 1
                                                     let q3 : ℝ := Nat.cast (Fintype.card X.ι)
                                                     let q4 := World.loss w q3
                                                     let q5 := PV.size X.toPV w 0
                                                     let q6 : ℝ := Tropic.Op.mul Mist.kit q4 q5
                                                     let q7 := Real.log q6
                                                     let q8 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7
                                                     let q9 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) q7
                                                     let q10 : ℝ := Tropic.Step.one Mist.kit
                                                     let q11 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) (Tropic.fork Mist.kit 1 (fun h =>
                                                                                              Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))) (Tropic.fork Mist.kit 3 (fun h => q8) (Tropic.fork Mist.kit 4 (fun h =>
                                                                                              q7) fun h => q9))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit
                                                       (Real.log q10) (Real.log q3)) fun h => Real.log q3)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Real.log q10) fun h => Tropic.Op.sub Mist.kit (Real.log q4)
                                                       (Real.log q3)) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q10)))) }
                                                     have q12 := Tropic.spot_intro Mist.kit q11 2 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) 27 rfl rfl
                                                     have q13 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7
                                                     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q11 3 q8 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q11 4 q7 27 rfl rfl) _ _ q12 q13
                                                     have q15 := Tropic.spot_intro Mist.kit q11 6 (Real.log q2) 27 rfl rfl
                                                     have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q11 5 q9 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q11 4 q7 27 rfl rfl) _ _ q15 (Tropic.Op.subRow Mist.kit
                                                       (Real.log q2) q7)
                                                     have q17 := Tropic.Lin.rzPlus _ _ _ q14 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                     have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) _ _
                                                       (@Tropic.spot_intro _ _ 2 _ 27 rfl rfl) rfl)) _ q17
                                                     have q19 := Tropic.spot_intro Mist.kit q11 9 (Real.log q10) 27 rfl rfl
                                                     have q20 := Mist.Rule.eq_log _ q10 (@Mist.Abs.one ℂ Complex.instField (World.v w))
                                                     have q21 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q15 _ _ q19 q20)
                                                     have q22 := Tropic.spot_intro Mist.kit q11 8 (Real.log q3) 27 rfl rfl
                                                     have q23 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log q3)
                                                     have q24 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q11 7 _ 27 rfl rfl) _ _ q22 _ _ q19 q23
                                                     have q25 := Tropic.spot_intro Mist.kit q11 10 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q3)) 27 rfl rfl
                                                     have q26 := Tropic.spot_intro Mist.kit q11 0 (Real.log q4) 27 rfl rfl
                                                     have q27 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q3)
                                                     have q28 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q25 _ _ q22 _ _ q26 q27)
                                                     have q29 := Tropic.spot_intro Mist.kit q11 1 (Real.log q5) 27 rfl rfl
                                                     have q30 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log q5)
                                                     have q31 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q11 11 _ 27 rfl rfl) _ _ q29 _ _ q19 q30
                                                     have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q24 _ q21) _ (Tropic.Lin.rzPlus _ _ _ q28 _ q31)
                                                     have q33 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q32)
                                                     have q36 := Tropic.spot_intro Mist.kit q11 12 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q10)) 27 rfl rfl
                                                     have q37 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q10)
                                                     have q38 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q36 _ _ q19 _ _ q26 q37)
                                                     have q39 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q31)
                                                     have q40 := Tropic.Lin.ofZero _ _ true q9 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q39)
                                                     have q46 := @Iff.mp (1 ≤ q5) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q5)) (Tropic.Op.leSub Mist.kit q10 q5) (PV.one_le_size X.toPV w 0)
                                                     have q48 := fun (q45 : Tropic.Good Mist.kit false false q5) => have q47 := (Mist.Rule.bridge_nn q10 q5 true q46 (Tropic.Step.of_zero Mist.kit q5 true q45) :);
                                                       (Tropic.Step.pos_one _ q47 :)
                                                     have q53 := Tropic.Step.of_zero Mist.kit (Real.log q10) false Real.log_one
                                                     have q55 := Mist.Rule.bridge_lr q10 q5 false q46 (Tropic.Step.pos_one Mist.kit)
                                                     have q56 := Tropic.Lin.ofGood _ _ true q9 true _ _ (@Tropic.spot_intro _ q11 11 _ 27 rfl rfl) q55
                                                     have q66 := fun (q64 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.bridge_np q10 q5 true q46 q64 (@Iff.mp _ _ (@Mist.Rule.eq_sign q2 q10 _ (@Mist.Abs.one ℂ Complex.instField
                                                       (World.v w))) (@And.left _ _ (@Mist.Abs.basic _ _ _ _)))
                                                     have q74 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q3)) (Tropic.Op.leSub Mist.kit q10 q3) card
                                                     have q76 := fun (q73 : Tropic.Good Mist.kit true true q3) => Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q10 q3 true q74 q73)
                                                     have q85 := Mist.Rule.bridge_lr q10 q3 false q74 (Tropic.Step.pos_one Mist.kit)
                                                     have q86 := Tropic.Lin.ofGood _ _ true q9 true _ _ (@Tropic.spot_intro _ q11 7 _ 27 rfl rfl) q85
                                                     have q95 := fun (q1 : ¬q2 ≤ q4 * q5) => have q61 := (fun (q59 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) => have q60 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                                                       (Tropic.Op.sub Mist.kit q2 q6)) (Tropic.Op.leSub Mist.kit q2 q6) q59 :); (q1 q60 :) :); have q71 := (fun (q35 : ¬(q4 = q3 ∧ ¬Mist.Ultra (World.v w))) => have q42 := (@Iff.mp (q4 = 1)
                                                       (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q4 q10)) (Tropic.Op.eqSub Mist.kit q4 q10) (@And.left _ _ (@Tropic.Op.orElim _ _ (@World.loss_cases w q3) q35)) :);
                                                       have q44 := (fun (q41 : Tropic.Good Mist.kit false false q4) => Mist.Rule.bridge_np q4 q10 false (Tropic.Step.of_zero _ _ false q42) (Tropic.Step.pos_one Mist.kit)
                                                       (Tropic.Step.of_zero Mist.kit q4 true q41) :); have q49 := (Tropic.Step.prod_nz Mist.kit q4 q5 q6 rfl q44 q48 :); have q50 := (Tropic.Step.of_zero Mist.kit q8 true
                                                       (Mist.Rule.log_mul _ _ _ rfl q49) :); have q51 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q11 3 q8 27 rfl rfl) q50 :); have q52 := (Tropic.Lin.plus _ _ _ _ _ q40
                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q51 :); have q54 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q10)) false
                                                       (Mist.Rule.bridge_eq _ _ q42) :); have q57 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q36 q54) (Tropic.Pack.swap (Tropic.Pack.spot
                                                       (Nat.pow 27 11))) q56 :); have q58 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q19 q53) _ q57 :);
                                                       have q63 := (Mist.Rule.bridge_nn q4 q10 false (Tropic.Step.of_zero _ _ false q42) (@Iff.mp _ _ (@Mist.Rule.eq_sign q2 q10 _ (@Mist.Abs.one ℂ Complex.instField (World.v w)))
                                                       (@And.left _ _ (@Mist.Abs.basic _ _ _ _))) :); have q67 := (Tropic.Step.prod_sign Mist.kit q4 q5 q6 (@Eq.refl ℝ q6) false false q63 (Classical.byContradiction q66) :); have q69 := (fun
                                                       (q62 : Tropic.Good Mist.kit true true q6) => Tropic.Step.prod_nz Mist.kit q4 q5 q6 rfl q44 q48 (Tropic.Step.sign_zero _ _ q67 q62) :); (Tropic.Lin.finish Mist.kit q11 true q9 true
                                                       (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro Mist.kit q11 5 q9 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2)))) (Tropic.Pack.swap
                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6))))))) (Tropic.Pack.plus
                                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                       (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))
                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))))
                                                       (Tropic.Lin.plus _ _ _ _ _ q52 _ q58) 0 (@Tropic.checked _ q11 _ 27 rfl rfl) (Mist.Rule.bridge_s q2 q6 false q61 q69) :) :); have q72 := (@Iff.mp _ (Tropic.Good Mist.kit false false
                                                       (Tropic.Op.sub Mist.kit q4 q3)) (Tropic.Op.eqSub Mist.kit q4 q3) (And.left (Classical.byContradiction q71)) :); have q78 := (fun (q34 : Tropic.Good Mist.kit false false q4) =>
                                                       Mist.Rule.bridge_np q4 q3 false (Tropic.Step.of_zero _ _ false q72) q76 (Tropic.Step.of_zero Mist.kit q4 true q34) :); have q79 := (Tropic.Step.prod_nz Mist.kit q4 q5 q6 rfl q78 q48 :);
                                                       have q80 := (Tropic.Step.of_zero Mist.kit q8 true (Mist.Rule.log_mul _ _ _ rfl q79) :); have q81 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _
                                                       (Tropic.spot_intro Mist.kit q11 3 q8 27 rfl rfl) q80 :); have q82 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) q81 (Tropic.Pack.spot (Nat.pow 27 9))
                                                       (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q19 q53) :); have q83 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q3)) false (Mist.Rule.bridge_eq _ _ q72) :);
                                                       have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q25 q83) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) q56 :);
                                                       have q87 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) q86 _ q84 :); have q88 := (Tropic.Lin.plus _ _ _ _ _
                                                       (Tropic.Lin.plus _ _ _ _ _ q33 _ q82) _ q87 :); have q90 := (Mist.Rule.bridge_nn q4 q3 false (Tropic.Step.of_zero _ _ false q72) (Mist.nnonneg (Fintype.card X.ι)) :);
                                                       have q91 := (Tropic.Step.prod_sign Mist.kit q4 q5 q6 (@Eq.refl ℝ q6) false false q90 (Classical.byContradiction q66) :); have q93 := (fun (q89 : Tropic.Good Mist.kit true true q6) =>
                                                       Tropic.Step.prod_nz Mist.kit q4 q5 q6 rfl q78 q48 (Tropic.Step.sign_zero _ _ q91 q89) :);
                                                       (Tropic.Lin.finish Mist.kit q11 true q9 true (Tropic.Pack.spot (Nat.pow 27 5)) (@Tropic.spot_intro _ _ 5 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                          (Nat.pow 27 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap
                                                          (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9)))))) (Tropic.Pack.plus
                                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 0)))))
                                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))))) (Tropic.Pack.plus
                                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.spot (Nat.pow 27 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))) (Tropic.Pack.plus
                                                          (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11)))))) q88 0 (@Tropic.checked _ q11 _ 27 rfl rfl) (Mist.Rule.bridge_s q2 q6 false q61 q93) :)
                                                     exact Classical.byContradiction q95)) hd) (by (set_option backward.isDefEq.respectTransparency false in
                                                                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                                    let q3 := World.loss w 2
                                                                                                    have q5 := Tropic.Op.eqSub Mist.kit q3 (Tropic.Step.one Mist.kit)
                                                                                                    have q10 := fun (q8 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q8)
                                                                                                    have q18 := fun (q1 : ¬0 ≤ q3) => have q12 := (fun (q6 : q3 = 2 ∧ ¬Mist.Ultra (World.v w)) => have q7 := (@Iff.mp (q3 = 2)
                                                                                                      (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2))
                                                                                                      (And.left q6) :); have q11 := (Mist.Rule.bridge_nn q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q7)
                                                                                                      (Classical.byContradiction q10) :); (q1 q11 :) :); have q13 := (And.left (Tropic.Op.orElim _ _ (World.loss_cases w 2) q12) :);
                                                                                                      have q14 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Tropic.Step.one Mist.kit))) q5 q13 :);
                                                                                                      have q16 := (fun (q4 : Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => have q15 := (Mist.Rule.bridge_nn q3
                                                                                                      (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero _ _ false q14) q4 :); (q1 q15 :) :);
                                                                                                      (Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q16) :)
                                                                                                    exact Classical.byContradiction q18))
    · rw [add_zero]
      exact (hb w i).trans (by cases w <;> (first
                                            | (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let q3 : ℝ := Nat.cast (Fintype.card X.ι)
                                               let q4 := World.loss (World.inf qi1) (2 * q3)
                                               let q5 := PV.size X.toPV (World.inf qi1) 0
                                               let q6 := q4 * q5
                                               let q7 := Real.log q4
                                               let q8 := Real.log q5
                                               let q9 : ℝ := Tropic.Op.add Mist.kit q7 q8
                                               let q10 : ℝ := Tropic.Op.mul Mist.kit q4 q5
                                               let q11 := Real.log q10
                                               let q12 : ℝ := Tropic.Op.sub Mist.kit q9 q11
                                               let q13 : ℝ := Tropic.Step.one Mist.kit
                                               let q14 : ℝ := Tropic.Op.sub Mist.kit (Real.log q13) q11
                                               let q15 := Real.log q3
                                               let q16 : ℝ := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q13)
                                               let q17 : ℝ := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q13)
                                               let q18 : ℝ := Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q3
                                               let q19 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Mist.Rule.nat 2)) q15) (Real.log q18)
                                               let q20 : (Tropic.Basis Mist.kit) := { base := 9612692967, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => q8)
                                                                                        (Tropic.fork Mist.kit 2 (fun h => q9) (Tropic.fork Mist.kit 3 (fun h => q12) fun h => q11))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                        q14) fun h => Real.log q13) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q13) q15) (Tropic.fork Mist.kit 8 (fun h => q15) fun h =>
                                                                                        Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2)))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log
                                                 (Mist.Rule.nat 2)) fun h => Mist.Rule.scale 69314 q13) (Tropic.fork Mist.kit 12 (fun h => q13) (Tropic.fork Mist.kit 13 (fun h => q16) fun h => Mist.Rule.scale 69315 q13)))
                                                 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => q17) fun h => Tropic.Op.add Mist.kit (Real.log (Mist.Rule.nat 2)) q15) (Tropic.fork Mist.kit 17 (fun h => q19)
                                                 (Tropic.fork Mist.kit 18 (fun h => Real.log q18) fun h => Tropic.Op.sub Mist.kit (Real.log q13) q8)))) }
                                               have q21 := Tropic.spot_intro Mist.kit q20 0 q7 9612692967 rfl rfl
                                               have q22 := Tropic.spot_intro Mist.kit q20 1 q8 9612692967 rfl rfl
                                               have q23 := Tropic.spot_intro Mist.kit q20 2 q9 9612692967 rfl rfl
                                               have q24 := Tropic.Lin.radd _ _ _ _ q21 _ _ q22 _ _ q23 (@Eq.refl ℝ q9)
                                               have q25 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) 100000
                                               have q26 := Tropic.spot_intro Mist.kit q20 5 q14 9612692967 rfl rfl
                                               have q27 := Tropic.spot_intro Mist.kit q20 4 q11 9612692967 rfl rfl
                                               have q28 := Tropic.spot_intro Mist.kit q20 6 (Real.log q13) 9612692967 rfl rfl
                                               have q29 := Tropic.Lin.radd Mist.kit q20 q14 (Tropic.Pack.spot (Nat.pow 9612692967 5)) q26 q11 (Tropic.Pack.spot (Nat.pow 9612692967 4)) q27 (Real.log q13) (Tropic.Pack.spot
                                                 (Nat.pow 9612692967 6)) q28 (Tropic.Op.subRow Mist.kit (Real.log q13) q11)
                                               have q30 := Tropic.Lin.rzNeg Mist.kit q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612692967 5)) (Tropic.Pack.spot (Nat.pow 9612692967 4))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 9612692967 6)))) q29
                                               have q31 := Tropic.spot_intro Mist.kit q20 3 q12 9612692967 rfl rfl
                                               have q32 := Tropic.Lin.radd Mist.kit q20 q12 (Tropic.Pack.spot (Nat.pow 9612692967 3)) q31 q11 (Tropic.Pack.spot (Nat.pow 9612692967 4)) q27 q9 (Tropic.Pack.spot (Nat.pow 9612692967 2)) q23
                                                 (Tropic.Op.subRow Mist.kit q9 q11)
                                               have q33 := Tropic.Lin.rzTimes Mist.kit q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612692967 3)) (Tropic.Pack.spot (Nat.pow 9612692967 4))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 9612692967 2)))) q32 100000
                                               have q34 := Tropic.Lin.rzPlus _ _ _ q33 _ (Tropic.Lin.rzTimes _ _ _ q30 100000)
                                               have q35 := Tropic.spot_intro Mist.kit q20 9 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 9612692967 rfl rfl
                                               have q36 := Tropic.spot_intro Mist.kit q20 10 (Real.log (Mist.Rule.nat 2)) 9612692967 rfl rfl
                                               have q37 := Mist.Rule.scale_row (Real.log (Mist.Rule.nat 2)) 100000
                                               have q38 := Tropic.Lin.rscale Mist.kit q20 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Tropic.Pack.spot (Nat.pow 9612692967 9)) q35 (Real.log (Mist.Rule.nat 2)) (Tropic.Pack.spot
                                                 (Nat.pow 9612692967 10)) q36 1 100000 q37
                                               have q39 := Tropic.Lin.rzNeg Mist.kit q20 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612692967 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                 (Nat.pow 9612692967 10)) 100000))) q38
                                               have q40 := Tropic.spot_intro Mist.kit q20 11 (Mist.Rule.scale 69314 q13) 9612692967 rfl rfl
                                               have q41 := Tropic.spot_intro Mist.kit q20 12 q13 9612692967 rfl rfl
                                               have q42 := Tropic.Lin.rscale Mist.kit q20 (Mist.Rule.scale 69314 q13) (Tropic.Pack.spot (Nat.pow 9612692967 11)) q40 q13 (Tropic.Pack.spot (Nat.pow 9612692967 12)) q41 1 69314
                                                 (Mist.Rule.scale_row q13 69314)
                                               have q43 := Tropic.Lin.rzTimes Mist.kit q20 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612692967 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                 (Nat.pow 9612692967 12)) 69314))) q42 69315
                                               have q44 := Tropic.spot_intro Mist.kit q20 8 q15 9612692967 rfl rfl
                                               have q45 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q20 7 _ 9612692967 rfl rfl) _ _ q44 _ _ q28 (Tropic.Op.subRow Mist.kit (Real.log q13) q15)
                                               have q46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q45 100000) _ (Tropic.Lin.rzPlus _ _ _ q39 _ q43)
                                               have q47 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q25 _ q34) _ q46
                                               have q48 := Tropic.spot_intro Mist.kit q20 13 q16 9612692967 rfl rfl
                                               have q49 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q13)
                                               have q50 := Tropic.Lin.rzNeg Mist.kit q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612692967 13)) (Tropic.Pack.spot (Nat.pow 9612692967 11))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 9612692967 9)))) (Tropic.Lin.radd _ _ _ _ q48 _ _ q40 _ _ q35 q49)
                                               have q51 := Tropic.spot_intro Mist.kit q20 14 (Mist.Rule.scale 69315 q13) 9612692967 rfl rfl
                                               have q52 := Tropic.Lin.rscale _ _ _ _ q51 _ _ q41 _ _ (Mist.Rule.scale_row q13 69315)
                                               have q53 := Tropic.Lin.rzNeg Mist.kit q20 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612692967 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                 (Nat.pow 9612692967 12)) 69315))) q52
                                               have q54 := Tropic.spot_intro Mist.kit q20 15 q17 9612692967 rfl rfl
                                               have q55 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q13)
                                               have q56 := Tropic.Lin.rzTimes Mist.kit q20 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612692967 15)) (Tropic.Pack.spot (Nat.pow 9612692967 14))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 9612692967 9)))) (Tropic.Lin.radd _ _ _ _ q54 _ _ q51 _ _ q35 q55) 69314
                                               have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q53 69314) _ q56
                                               have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q50 69315) _ q57
                                               have q59 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q20 _ (@Tropic.Lin.radd _ q20 _ _ q36 q15 _ q44 _ _ (@Tropic.spot_intro _ q20 16 _ 9612692967 rfl rfl) rfl)) 100000
                                               have q60 := Tropic.Lin.rzPlus _ _ _ q59 _ (@Tropic.Lin.rzTimes _ q20 _ (@Tropic.Lin.radd _ q20 q19 _ (@Tropic.spot_intro _ q20 17 q19 9612692967 rfl rfl) _ _
                                                 (@Tropic.spot_intro _ q20 18 _ 9612692967 rfl rfl) _ _ (@Tropic.spot_intro _ q20 16 _ 9612692967 rfl rfl) (@Tropic.Op.subRow _ _ _)) 100000)
                                               have q61 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.req _ q20 q7 _ q21 _ _ (@Tropic.spot_intro _ q20 18 _ 9612692967 rfl rfl) (@Mist.Rule.eq_log q4 q18 (@World.loss_inf qi1 _))) 100000
                                               have q62 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q20 19 _ 9612692967 rfl rfl) _ _ q22 _ _ q28 (Tropic.Op.subRow Mist.kit (Real.log q13) q8)
                                               have q63 := Tropic.Lin.rzPlus _ _ _ q61 _ (Tropic.Lin.rzTimes _ _ _ q62 100000)
                                               have q64 := Tropic.Lin.rzPlus _ _ _ q58 _ (Tropic.Lin.rzPlus _ _ _ q60 _ q63)
                                               have q65 := Tropic.Lin.ofZero _ _ true q14 _ (Tropic.Lin.rzPlus _ _ _ q47 _ q64)
                                               have q69 := fun (q67 : Tropic.Good Mist.kit false false (Mist.Rule.nat 2)) => have q68 := (Tropic.Step.of_zero Mist.kit (Real.log (Mist.Rule.nat 2)) true (Mist.Rule.log_z _ q67) :);
                                                 (Mist.Rule.log_pos_nat _ q68 :)
                                               have q71 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q3)) (Tropic.Op.leSub Mist.kit q13 q3) card
                                               have q73 := fun (q70 : Tropic.Good Mist.kit false false q3) => have q72 := (Mist.Rule.bridge_nn q13 q3 true q71 (Tropic.Step.of_zero Mist.kit q3 true q70) :); (Tropic.Step.pos_one _ q72 :)
                                               have q76 := fun (q74 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q74)
                                               have q77 := Tropic.Step.prod_sign Mist.kit (Mist.Rule.nat 2) q3 q18 (@Eq.refl ℝ q18) false false (Classical.byContradiction q76) (Mist.nnonneg (Fintype.card X.ι))
                                               have q78 := Mist.Rule.eq_sign _ q18 true (World.loss_inf qi1 (2 * q3))
                                               have q81 := fun (q66 : Tropic.Good Mist.kit false false q4) => have q79 := (@Iff.mp (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q18) q78
                                                 (Tropic.Step.of_zero Mist.kit q4 true q66) :); (Tropic.Step.prod_nz Mist.kit (Mist.Rule.nat 2) q3 q18 (@Eq.refl ℝ q18) q69 q73 (Tropic.Step.sign_zero _ _ q77 q79) :)
                                               have q83 := @Iff.mp (1 ≤ q5) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q5)) (Tropic.Op.leSub Mist.kit q13 q5) (PV.one_le_size X.toPV (World.inf qi1) 0)
                                               have q85 := fun (q82 : Tropic.Good Mist.kit false false q5) => have q84 := (Mist.Rule.bridge_nn q13 q5 true q83 (Tropic.Step.of_zero Mist.kit q5 true q82) :); (Tropic.Step.pos_one _ q84 :)
                                               have q86 := Tropic.Step.prod_nz Mist.kit q4 q5 q10 rfl q81 q85
                                               have q87 := Tropic.Step.of_zero Mist.kit q12 true (Mist.Rule.log_mul _ _ _ rfl q86)
                                               have q88 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612692967 3))) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q31 q87) 100000
                                               have q89 := Tropic.Step.of_zero Mist.kit (Real.log q13) false Real.log_one
                                               have q90 := Tropic.Lin.times Mist.kit q20 true q14 (Tropic.Pack.spot (Nat.pow 9612692967 6)) (Tropic.Lin.ofGood _ _ _ q14 _ _ _ q28 q89) 100000
                                               have q91 := Mist.Rule.bridge_lr q13 q3 false q71 (Tropic.Step.pos_one Mist.kit)
                                               have q92 := Tropic.spot_intro Mist.kit q20 7 (Tropic.Op.sub Mist.kit (Real.log q13) q15) 9612692967 rfl rfl
                                               have q93 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612692967 7))) (Tropic.Lin.ofGood _ _ true q14 true _ _ q92 q91) 100000
                                               have q94 := Tropic.Lin.plus Mist.kit q20 true q14 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612692967 6)) 100000) q90 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 9612692967 7))) 100000) q93
                                               have q95 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q65 _ q88) _ q94
                                               have q98 := fun (q96 : ¬Tropic.Good Mist.kit true false q16) => Mist.Rule.log_two_lower (Tropic.Step.sign_cover _ _ q96)
                                               have q99 := Tropic.Lin.ofGood Mist.kit q20 true q14 false q16 (Tropic.Pack.spot (Nat.pow 9612692967 13)) q48 (Classical.byContradiction q98)
                                               have q100 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9612692967 13)) q99 69315
                                               have q101 := Tropic.Step.sign_cover Mist.kit q17 Mist.Rule.log_two_upper
                                               have q102 := Tropic.Lin.ofGood Mist.kit q20 true q14 true q17 (Tropic.Pack.spot (Nat.pow 9612692967 15)) q54 q101
                                               have q103 := Tropic.Lin.times Mist.kit q20 true q14 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612692967 15))) q102 69314
                                               have q104 := Tropic.Lin.plus Mist.kit q20 true q14 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612692967 13)) 69315) q100 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 9612692967 15))) 69314) q103
                                               have q105 := Tropic.spot_intro Mist.kit q20 17 q19 9612692967 rfl rfl
                                               have q106 := Tropic.Step.prod_nz Mist.kit (Mist.Rule.nat 2) q3 q18 rfl q69 q73
                                               have q107 := @Tropic.Step.of_zero.{0} Mist.kit q19 true (Mist.Rule.log_mul _ _ _ (@Eq.refl ℝ q18) q106)
                                               have q108 := Tropic.Lin.ofGood Mist.kit q20 true q14 true q19 (Tropic.Pack.spot (Nat.pow 9612692967 17)) q105 q107
                                               have q109 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612692967 17))) q108 100000
                                               have q110 := Mist.Rule.bridge_lr q13 q5 false q83 (Tropic.Step.pos_one Mist.kit)
                                               have q111 := Tropic.spot_intro Mist.kit q20 19 (Tropic.Op.sub Mist.kit (Real.log q13) q8) 9612692967 rfl rfl
                                               have q112 := Tropic.Lin.ofGood _ _ true q14 true _ _ q111 q110
                                               have q113 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612692967 19))) q112 100000
                                               have q114 := Tropic.Lin.plus Mist.kit q20 true q14 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612692967 17))) 100000) q109 (Tropic.Pack.times (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 9612692967 19))) 100000) q113
                                               have q115 := Tropic.Lin.plus _ _ _ _ _ q95 _ (Tropic.Lin.plus _ _ _ _ _ q104 _ q114)
                                               let q117 : ℝ := Tropic.Op.sub Mist.kit q13 q10
                                               have q123 := fun (q121 : ¬Tropic.Good Mist.kit true false q5) => have q122 := (Mist.Rule.bridge_nn q13 q5 true q83 (Tropic.Step.sign_cover _ _ q121) :); (Tropic.Step.pos_one _ q122 :)
                                               have q124 := Mist.Rule.eq_sign _ q18 false (World.loss_inf qi1 (2 * q3))
                                               have q125 := @Iff.mpr (Tropic.Good Mist.kit true false q4) (Tropic.Good Mist.kit true false q18) q124 q77
                                               have q126 := Tropic.Step.prod_sign _ _ _ q10 (@Eq.refl ℝ q10) _ _ q125 (Classical.byContradiction q123)
                                               have q128 := fun (q120 : Tropic.Good Mist.kit true true q10) => Tropic.Step.prod_nz Mist.kit q4 q5 q10 rfl q81 q85 (Tropic.Step.sign_zero _ _ q126 q120)
                                               have q130 := fun (q1 : ¬1 ≤ q6) => have q119 := (fun (q116 : Tropic.Good Mist.kit true true q117) => have q118 := (@Iff.mpr (1 ≤ q6) (Tropic.Good Mist.kit true true q117)
                                                 (Tropic.Op.leSub Mist.kit q13 q10) q116 :); (q1 q118 :) :);
                                                 (Tropic.Lin.finish Mist.kit q20 true q14 true (Tropic.Pack.spot (Nat.pow 9612692967 5)) (@Tropic.spot_intro _ _ 5 _ 9612692967 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612692967 0)) (Tropic.Pack.spot
                                                    (Nat.pow 9612692967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612692967 2))))) 100000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 9612692967 3)) (Tropic.Pack.spot (Nat.pow 9612692967 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612692967 2)))) 100000) (Tropic.Pack.times (Tropic.Pack.swap
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612692967 5)) (Tropic.Pack.spot (Nat.pow 9612692967 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 9612692967 6))))) 100000))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612692967 7)) (Tropic.Pack.spot
                                                    (Nat.pow 9612692967 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612692967 6)))) 100000) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                    (Nat.pow 9612692967 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612692967 10)) 100000)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                                    (Tropic.Pack.spot (Nat.pow 9612692967 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612692967 12)) 69314))) 69315)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612692967 13)) (Tropic.Pack.spot (Nat.pow 9612692967 11))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 9612692967 9))))) 69315) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                    (Nat.pow 9612692967 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612692967 12)) 69315)))) 69314) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 9612692967 15)) (Tropic.Pack.spot (Nat.pow 9612692967 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612692967 9)))) 69314))) (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612692967 10)) (Tropic.Pack.spot (Nat.pow 9612692967 8)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612692967 16))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9612692967 17)) (Tropic.Pack.spot
                                                    (Nat.pow 9612692967 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612692967 16)))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 9612692967 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612692967 18)))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 9612692967 19)) (Tropic.Pack.spot (Nat.pow 9612692967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612692967 6)))) 100000))))) (Tropic.Pack.times (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 9612692967 3))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612692967 6)) 100000) (Tropic.Pack.times (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 9612692967 7))) 100000))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9612692967 13)) 69315) (Tropic.Pack.times
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612692967 15))) 69314)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612692967 17))) 100000)
                                                    (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9612692967 19))) 100000)))) q115 99999 (@Tropic.checked _ q20 _ 9612692967 rfl rfl)
                                                    (Mist.Rule.bridge_s q13 q10 false q119 q128) :)
                                               exact Classical.byContradiction q130)
                                            | (set_option backward.isDefEq.respectTransparency false in
                                               rename_i qi1 qi2
                                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                               let q3 := World.loss (World.fin qi2) (2 * Nat.cast (Fintype.card X.ι))
                                               let q4 := PV.size X.toPV (World.fin qi2) 0
                                               let q5 := q3 * q4
                                               let q6 := Real.log q3
                                               let q7 := Real.log q4
                                               let q8 : ℝ := Tropic.Op.add Mist.kit q6 q7
                                               let q9 : ℝ := Tropic.Op.mul Mist.kit q3 q4
                                               let q10 := Real.log q9
                                               let q11 : ℝ := Tropic.Op.sub Mist.kit q8 q10
                                               let q12 : ℝ := Tropic.Step.one Mist.kit
                                               let q13 : ℝ := Tropic.Op.sub Mist.kit (Real.log q12) q10
                                               let q14 : (Tropic.Basis Mist.kit) := { base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q6) fun h => q7) (Tropic.fork Mist.kit 2 (fun h => q8)
                                                                                        fun h => q11)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q10) fun h => q13) (Tropic.fork Mist.kit 6 (fun h => Real.log q12) fun h =>
                                                 Tropic.Op.sub Mist.kit (Real.log q12) q7)) }
                                               have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 0 q6 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 1 q7 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 2 q8 19 rfl rfl)
                                                 (@Eq.refl ℝ q8)
                                               have q16 := Tropic.Lin.radd Mist.kit q14 q11 (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.spot_intro Mist.kit q14 3 q11 19 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 19 4))
                                                 (Tropic.spot_intro Mist.kit q14 4 q10 19 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 19 2)) (Tropic.spot_intro Mist.kit q14 2 q8 19 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q10)
                                               have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                                               have q18 := Tropic.spot_intro Mist.kit q14 6 (Real.log q12) 19 rfl rfl
                                               have q19 := @World.loss_ultra _ (@World.instUltraComplexVFin qi1 qi2) (2 * Nat.cast (Fintype.card X.ι))
                                               have q20 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q14 0 q6 19 rfl rfl) _ _ q18 (Mist.Rule.eq_log _ q12 q19)
                                               have q21 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q14 7 _ 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 1 q7 19 rfl rfl) _ _ q18 (Tropic.Op.subRow Mist.kit (Real.log q12) q7)
                                               have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 5 q13 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 4 q10 19 rfl rfl) _ _ q18 (Tropic.Op.subRow Mist.kit
                                                 (Real.log q12) q10)
                                               have q23 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                 (Nat.pow 19 6)))) q22
                                               have q24 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q21)
                                               have q25 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q24)
                                               have q28 := fun (q26 : Tropic.Good Mist.kit false false q3) => have q27 := (@Iff.mp (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q12) (Mist.Rule.eq_sign _ q12 true q19)
                                                 (Tropic.Step.of_zero Mist.kit q3 true q26) :); (Tropic.Step.pos_one _ q27 :)
                                               have q30 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q4)) (Tropic.Op.leSub Mist.kit q12 q4) (PV.one_le_size X.toPV (World.fin qi2) 0)
                                               have q32 := fun (q29 : Tropic.Good Mist.kit false false q4) => have q31 := (Mist.Rule.bridge_nn q12 q4 true q30 (Tropic.Step.of_zero Mist.kit q4 true q29) :); (Tropic.Step.pos_one _ q31 :)
                                               have q33 := Tropic.Step.prod_nz Mist.kit q3 q4 q9 rfl q28 q32
                                               have q34 := Tropic.Step.of_zero Mist.kit q11 true (Mist.Rule.log_mul _ _ _ rfl q33)
                                               have q35 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro Mist.kit q14 3 q11 19 rfl rfl) q34
                                               have q36 := Tropic.Lin.plus _ _ _ _ _ q25 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3))) q35
                                               have q37 := Tropic.Step.of_zero Mist.kit (Real.log q12) false Real.log_one
                                               have q38 := Tropic.Lin.ofGood Mist.kit q14 true q13 false (Real.log q12) (Tropic.Pack.spot (Nat.pow 19 6)) q18 q37
                                               have q39 := Mist.Rule.bridge_lr q12 q4 false q30 (Tropic.Step.pos_one Mist.kit)
                                               have q40 := Tropic.spot_intro Mist.kit q14 7 (Tropic.Op.sub Mist.kit (Real.log q12) q7) 19 rfl rfl
                                               have q41 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 6)) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Lin.ofGood _ _ true q13 true _ _ q40 q39)
                                               let q43 : ℝ := Tropic.Op.sub Mist.kit q12 q9
                                               have q49 := fun (q47 : ¬Tropic.Good Mist.kit true false q3) => have q48 := (@Iff.mp (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q12) (Mist.Rule.eq_sign _ q12 true q19)
                                                 (Tropic.Step.sign_cover _ _ q47) :); (Tropic.Step.pos_one _ q48 :)
                                               have q52 := fun (q50 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q12 q4 true q30 q50 (@Iff.mp _ _ (@Mist.Rule.eq_sign q3 q12 _ q19) (Classical.byContradiction q49))
                                               have q53 := Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Classical.byContradiction q49) (Classical.byContradiction q52)
                                               have q55 := fun (q46 : Tropic.Good Mist.kit true true q9) => Tropic.Step.prod_nz Mist.kit q3 q4 q9 rfl q28 q32 (Tropic.Step.sign_zero _ _ q53 q46)
                                               have q57 := fun (q1 : ¬1 ≤ q5) => have q45 := (fun (q42 : Tropic.Good Mist.kit true true q43) => have q44 := (@Iff.mpr (1 ≤ q5) (Tropic.Good Mist.kit true true q43)
                                                 (Tropic.Op.leSub Mist.kit q12 q9) q42 :); (q1 q44 :) :); (Tropic.Lin.finish Mist.kit q14 true q13 true (Tropic.Pack.spot (Nat.pow 19 5)) (@Tropic.spot_intro _ _ 5 _ 19 rfl rfl)
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))))
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap
                                                                                                             (Tropic.Pack.spot (Nat.pow 19 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                             (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6))))) (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 6)))) (Tropic.Pack.plus
                                                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                             (Nat.pow 19 6))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6))
                                                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q41) 0 (@Tropic.checked _ q14 _ 19 rfl rfl)
                                                                                                             (Mist.Rule.bridge_s q12 q9 false q45 q55) :)
                                               exact Classical.byContradiction q57)))

private def colors (j : X.ι) (x : X) : Option X.ι → ℂ
  | none => X.coord x j
  | some i => X.coord x i - X.coord 0 i * X.coord x j

private lemma palette {j : X.ι} {x : X} (hz : X.Rat K 0) (hx : X.Rat K x) :
    ∀ i, colors j x i ∈ K
  | none => hx j
  | some i => K.sub_mem (hx i) (K.mul_mem (hz i) (hx j))

private def degree (X : AV) : Option X.ι → ℕ
  | none => 0
  | some i => (Fintype.equivFin _ i).val + 1

private def coeff (j : X.ι) (ζ : ℂ) (i : X.ι) : ℂ :=
  if i = j then 0 else ζ ^ degree X (some i)

private lemma eval_line {j : X.ι} (hj : X.coord 0 j = 1) (x : X) (ζ : ℂ) :
    line j (coeff j ζ) ⬝ᵥ X.coord x = ∑ i, ζ ^ degree X i * colors j x i := by
  rw [line, add_dotProduct, single_dotProduct, Fintype.sum_option,
    degree, pow_zero, one_mul, colors, sub_mul, one_mul,
    ← add_sub_assoc, add_sub_right_comm, add_comm]
  congr 1
  unfold dotProduct
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc, ← mul_sub, colors, coeff]
  split
  · next h => simp [h, hj]
  · rfl

private lemma size_le {j : X.ι} {x : X}
    {w : World} [Mist.Ultra w.v] {r : ℝ}
    (hz : X.size w 0 ≤ 1) (h : ∀ i, w.v (colors j x i) ≤ r) :
    X.size w x ≤ r := by
  have : Nonempty X.ι := ⟨j⟩
  refine w.sup_le_of_nonempty fun i => ?_
  have : X.coord x i = colors j x (some i) + X.coord 0 i * colors j x none :=
    (sub_add_cancel ..).symm
  rw [this]
  refine (w.v_add _ _).trans ?_
  rw [w.loss_ultra, one_mul, map_mul]
  exact max_le (h _) ((mul_le_of_le_one_left (w.v.nonneg _)
    ((X.le_size ..).trans hz)).trans (h none))

lemma plane [NumberField L] [IsGalois ℚ L] (d : X.Defined L)
    (T : Finset Nat.Primes) (Z : Set X) (hf : Z.Finite) (hr : ∀ x ∈ Z, X.Rat L x) (n : ℕ) :
    ∃ (K : Amb) (_ : NumberField K) (_ : IsGalois ℚ K) (b : X.ι → ℂ),
      L ≤ K ∧ MX.Pole X K b ∧ (∀ q ∈ T, Spec.Calm L K q) ∧
      ∀ q, q ∈ T ∨ ¬Unram K q → ∀ e : Pad q,
        LargeResidue K e n ∧
        (X.size (.fin e) 0 ≤ 1 → ∀ x ∈ Z,
          X.size (.fin e) x ≤ (World.fin e).v (b ⬝ᵥ X.coord x)) := by
  obtain ⟨j, hj, _⟩ := X.normalized 0
  have inj : Function.Injective (degree X) := by
    rintro (_ | i) (_ | k) h <;> simp [degree] at *
    exact (Fintype.equivFin _).injective (Fin.ext h)
  obtain ⟨K, _, _, ζ, le, mem, ⟨m, hm, eq⟩, calm, hv⟩ :=
    pole T _ (hf.image (colors j))
      (by rintro _ ⟨x, hx, rfl⟩; exact palette d.rat_zero (hr _ hx)) _ inj n
  refine ⟨K, inferInstance, inferInstance, line j (coeff j ζ), le, ?_, calm, ?_⟩
  · refine line_pole hj (d.rat_zero.mono le) _ (by simp [coeff]) ?_ ?_
    · intro i
      unfold coeff
      split
      · exact K.zero_mem
      · exact pow_mem mem _
    · intro w i
      have : w.v ζ ≤ 1 := by
        apply le_of_pow_le_pow_left₀ hm.ne' zero_le_one
        rw [← map_pow, eq, map_one, one_pow]
      unfold coeff
      split
      · simp
      · rw [map_pow]
        exact pow_le_one₀ (w.v.nonneg _) this
  · intro q hq e
    obtain ⟨hl, ha⟩ := hv q hq e
    refine ⟨hl, fun hz x hx => size_le (j := j) hz fun i => ?_⟩
    rw [eval_line hj]
    exact ha _ ⟨x, hx, rfl⟩ i

end SAV.Bridge
