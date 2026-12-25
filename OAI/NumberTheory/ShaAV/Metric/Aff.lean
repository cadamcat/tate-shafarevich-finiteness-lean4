-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.Metric.Chord
public import OAI.NumberTheory.ShaAV.PV.Forms

/-!
# Comparing chordal and affine distances

At a nonarchimedean world, on an affine patch where the chosen coordinate
is maximal, chordal distance equals the sup norm distance. Elsewhere we
give comparisons costing factors in the coordinate ratios.
-/

public section
noncomputable section

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV.PV

variable (X : PV) (w : World)

lemma aff_eq_inv_smul (x : X) (i : X.ι) :
    X.aff x i = (X.coord x i)⁻¹ • X.coord x :=
  funext fun _ => div_eq_inv_mul ..

lemma v_aff (x : X) (i j : X.ι) :
    w.v (X.aff x i j) = w.v (X.coord x j) / w.v (X.coord x i) :=
  map_div₀ ..

lemma sup_aff (x : X) (i : X.ι) :
    w.sup (X.aff x i) = X.size w x / w.v (X.coord x i) := by
  rw [aff_eq_inv_smul, w.sup_smul, map_inv₀, X.sup_coord, div_eq_inv_mul]

lemma peak_iff_sup_aff (x : X) (i : X.ι) :
    X.Peak w x i ↔ w.sup (X.aff x i) = 1 := by
  unfold Peak; (set_option backward.isDefEq.respectTransparency false in
                let q2 := DFunLike.coe (World.v w) (X.coord x i)
                let q3 := size X w x
                let q4 := World.sup w (aff X x i)
                have q5 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
                let q6 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
                let q7 : ℝ := Tropic.Step.one Mist.kit
                let q8 : ℝ := Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q7)
                let q9 : ℝ := Tropic.Op.inv Mist.kit q2
                let q10 : ℝ := Tropic.Op.div Mist.kit q3 q2
                let q11 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q9)) (Real.log q10)
                let q12 : (Tropic.Basis Mist.kit) := { base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q6) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                                         (Tropic.fork Mist.kit 3 (fun h => q8) fun h => Real.log q7))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Real.log q4) (Tropic.fork Mist.kit 6 (fun h => Real.log q9)
                  fun h => Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q9)) (Tropic.fork Mist.kit 9 (fun h => q11) fun h => Real.log q10))) }
                have q13 := Tropic.spot_intro Mist.kit q12 1 (Real.log q3) 23 rfl rfl
                have q14 := Tropic.spot_intro Mist.kit q12 2 (Real.log q2) 23 rfl rfl
                have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 0 q6 23 rfl rfl) _ _ q13 _ _ q14 q5
                have q16 := Tropic.spot_intro Mist.kit q12 4 (Real.log q7) 23 rfl rfl
                have q17 := Tropic.spot_intro Mist.kit q12 5 (Real.log q4) 23 rfl rfl
                have q18 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q7)
                have q19 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q12 3 q8 23 rfl rfl) _ _ q16 _ _ q17 q18
                have q20 := Tropic.Lin.rzPlus _ _ _ q19 _ (@Tropic.Lin.radd _ q12 _ _ (@Tropic.spot_intro _ q12 6 _ 23 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro _ q12 7 _ 23 rfl rfl) (@Mist.Rule.log_inv q2))
                have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q12 q11 _ (@Tropic.spot_intro _ q12 9 q11 23 rfl rfl) _ _ (@Tropic.spot_intro _ q12 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ q12 8 _ 23 rfl rfl)
                  (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.req _ q12 _ _ q17 _ _ (@Tropic.spot_intro _ q12 10 _ 23 rfl rfl) (@Mist.Rule.eq_log q4 q10 (@sup_aff X w x i)))
                have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.radd _ q12 _ _ q13 _ _ (@Tropic.spot_intro _ q12 6 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ q12 8 _ 23 rfl rfl) rfl)) _ q21
                have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q15 _ q20) _ q22
                have q24 := Tropic.spot_intro Mist.kit q12 7 (Tropic.Step.zero Mist.kit) 23 rfl rfl
                have q25 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                have q26 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q23) (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q24 q25)
                have q29 := Tropic.Step.of_zero Mist.kit (Real.log q7) true Real.log_one
                let q30 : ℝ := Tropic.Op.sub Mist.kit q4 q7
                have q35 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q3)) (Tropic.Op.leSub Mist.kit q7 q3) (one_le_size X w x)
                have q37 := fun (q34 : Tropic.Good Mist.kit false false q3) => have q36 := (Mist.Rule.bridge_nn q7 q3 true q35 (Tropic.Step.of_zero Mist.kit q3 true q34) :); (Tropic.Step.pos_one _ q36 :)
                let q40 : ℝ := Tropic.Op.sub Mist.kit q2 q3
                have q41 := @Iff.mp _ (Tropic.Good Mist.kit true true q40) (Tropic.Op.leSub Mist.kit q2 q3) (@And.left _ _ (@le_size' X w x i))
                have q42 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord x i)
                have q44 := fun (q39 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q2 q3 true q41 q39 (And.left q42)
                have q45 := Tropic.Step.inv_good Mist.kit q2 q9 rfl true true
                have q46 := Tropic.Step.inv_good Mist.kit q2 q9 rfl false false
                have q57 := Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ q12 _ q6 _ q23) (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q24 q25)
                have q76 := fun (q74 : Tropic.Good Mist.kit true true q3) => Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q7 q3 true q35 q74)
                have q88 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q12 _ q19) _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.radd _ q12 _ _ (@Tropic.spot_intro _ q12 6 _ 23 rfl rfl) _ _ q14 _ _ q24 (@Mist.Rule.log_inv q2)))
                have q89 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q12 _ q15) _ q88
                have q90 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.radd _ q12 q11 _ (Tropic.spot_intro Mist.kit q12 9 q11 23 rfl rfl) _ _ (@Tropic.spot_intro _ q12 10 _ 23 rfl rfl) _ _
                  (@Tropic.spot_intro _ q12 8 _ 23 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.req _ q12 _ _ q17 _ _ (@Tropic.spot_intro _ q12 10 _ 23 rfl rfl) (@Mist.Rule.eq_log q4 q10
                  (sup_aff X w x i))))
                have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q12 _ _ q13 _ _ (@Tropic.spot_intro _ q12 6 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ q12 8 _ 23 rfl rfl) rfl) _ q90
                have q92 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q89 _ q91)
                have q93 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                have q94 := Tropic.Lin.plus _ _ _ _ _ q92 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q24 q93)
                have q97 := Tropic.Step.of_zero Mist.kit (Real.log q7) false Real.log_one
                have q131 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (aff X x i)
                have q132 := @Iff.mp (Tropic.Good Mist.kit true false q4) (Tropic.Good Mist.kit true false q10) (Mist.Rule.eq_sign _ _ false (sup_aff X w x i)) q131
                have q137 := fun (q1 : ¬(q2 = q3 ↔ q4 = 1)) => have q68 := (fun (q28 : q4 = 1) => have q31 := (@Iff.mp (q4 = 1) (Tropic.Good Mist.kit false false q30) (Tropic.Op.eqSub Mist.kit q4 q7) q28 :);
                  have q32 := (Tropic.Step.of_zero Mist.kit q8 true (Mist.Rule.bridge_eq _ _ q31) :); have q33 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro Mist.kit q12 3 q8 23 rfl rfl) q32 :); have q51 := (fun
                  (q38 : Tropic.Good Mist.kit false false q9) => have q47 := (Tropic.Step.of_zero Mist.kit q2 true (Iff.mp q46 q38) :); have q48 := (Tropic.Step.prod_sign _ _ _ q10 (Tropic.Op.divRow Mist.kit q3 q2) _ _
                  (Classical.byContradiction q44) (Iff.mpr q45 q47) :); have q49 := (@Iff.mpr (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true (sup_aff X w x i)) q48 :);
                  (Mist.Rule.bridge_np q4 q7 false (Tropic.Step.of_zero Mist.kit q30 false q31) (Tropic.Step.pos_one Mist.kit) q49 :) :); have q52 := (Tropic.Step.prod_nz Mist.kit q3 q9 q10 (Tropic.Op.divRow Mist.kit q3 q2) q37 q51 :);
                  have q53 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q3 q2) q52 :); have q54 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro Mist.kit q12 9 q11 23 rfl rfl) (Tropic.Step.of_zero Mist.kit q11 true q53) :);
                  have q55 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) q33 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q54 :); have q56 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                  (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q16 q29) _ q55 :); have q60 := (@Iff.mpr (q4 = 1) (Tropic.Good Mist.kit false false q30) (Tropic.Op.eqSub Mist.kit q4 q7) q31 :); have q61 := (fun
                  (q58 : Tropic.Good Mist.kit true false q40) => have q59 := (@Iff.mpr _ (Tropic.Good Mist.kit false false q40) (Tropic.Op.eqSub Mist.kit q2 q3) (Tropic.Step.sign_zero _ _ q58 q41) :); (q1
                  (Tropic.Op.iffPos _ _ q59 q60) :) :); have q66 := (fun (q62 : Tropic.Good Mist.kit true true q2) => have q63 := (Tropic.Step.prod_sign _ _ _ q10 (Tropic.Op.divRow Mist.kit q3 q2) _ _ (Classical.byContradiction q44)
                  (@Iff.mpr _ _ q45 q62) :); have q64 := (@Iff.mpr (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true (sup_aff X w x i)) q63 :); (Mist.Rule.bridge_np q4 q7 false
                  (Tropic.Step.of_zero Mist.kit q30 false q31) (Tropic.Step.pos_one Mist.kit) q64 :) :); (Tropic.Lin.finish Mist.kit q12 true q6 false (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.spot_intro Mist.kit q12 0 q6 23 rfl rfl)
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
                  (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.spot
                  (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))
                  (Tropic.Lin.plus _ _ _ _ _ q57 _ q56) 0 (@Tropic.checked _ q12 _ 23 rfl rfl) (Mist.Rule.bridge_sr q2 q3 false q61 q66) :) :); have q69 := (fun (q27 : ¬q2 = q3) => q1 (Tropic.Op.iffNeg _ _ q27 q68) :);
                  have q70 := (@Iff.mp _ (Tropic.Good Mist.kit false false q40) (Tropic.Op.eqSub Mist.kit q2 q3) (Classical.byContradiction q69) :); have q71 := (Tropic.Step.of_zero Mist.kit q6 true (Mist.Rule.bridge_eq _ _ q70) :);
                  have q72 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro Mist.kit q12 0 q6 23 rfl rfl) q71 :); have q79 := (fun (q73 : Tropic.Good Mist.kit false false q9) => have q77 := (Iff.mp q45
                  (Tropic.Step.of_zero Mist.kit q9 true q73) :); (Mist.Rule.bridge_np q2 q3 false (Tropic.Step.of_zero Mist.kit q40 false q70) q76 q77 :) :); have q80 := (Tropic.Step.prod_nz Mist.kit q3 q9 q10
                  (Tropic.Op.divRow Mist.kit q3 q2) q37 q79 :); have q81 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q3 q2) q80 :); have q82 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro Mist.kit q12 9 q11 23 rfl rfl)
                  (Tropic.Step.of_zero Mist.kit q11 true q81) :); have q83 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q16 q29) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 23 9))) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) q72 _ q83 :); have q95 := (Tropic.Step.of_zero Mist.kit q6 false (Mist.Rule.bridge_eq _ _ q70) :);
                  have q96 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro Mist.kit q12 0 q6 23 rfl rfl) q95 :); have q98 := (Tropic.Lin.ofGood _ _ _ q8 _ _ _ (Tropic.spot_intro Mist.kit q12 9 q11 23 rfl rfl)
                  (Tropic.Step.of_zero Mist.kit q11 false q81) :); have q99 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q16 q97) (Tropic.Pack.spot (Nat.pow 23 9)) q98 :);
                  have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 0)) q96 _ q99 :); have q102 := (fun (q87 : ¬Tropic.Good Mist.kit true true q8) => Tropic.Lin.finish Mist.kit q12 true q8 true (Tropic.Pack.spot
                  (Nat.pow 23 3)) (Tropic.spot_intro Mist.kit q12 3 q8 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3))
                  (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 2)))
                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))))
                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.spot
                  (Nat.pow 23 0)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 9))))) (Tropic.Lin.plus _ _ _ _ _ q94 _ q100) 0 (@Tropic.checked _ q12 _ 23 rfl rfl) q87 :); have q104 := (fun
                  (q86 : ¬Tropic.Good Mist.kit true true q30) => Mist.Rule.bridge_s _ _ false q86 (Tropic.Step.pos_one Mist.kit) (Classical.byContradiction q102) :); have q129 := (fun (q85 : Tropic.Good Mist.kit true false q30) =>
                  have q105 := (Tropic.Step.sign_zero _ _ q85 (Classical.byContradiction q104) :); have q106 := (Tropic.Step.of_zero Mist.kit q8 true (Mist.Rule.bridge_eq _ _ q105) :); have q107 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _
                  (Tropic.spot_intro Mist.kit q12 3 q8 23 rfl rfl) q106 :); have q113 := (fun (q108 : Tropic.Good Mist.kit false false q9) => have q109 := (Tropic.Step.of_zero Mist.kit q2 true (@Iff.mp _ _ q46 q108) :);
                  have q110 := (Tropic.Step.prod_sign _ _ _ q10 (Tropic.Op.divRow Mist.kit q3 q2) _ _ (Classical.byContradiction q44) (Iff.mpr q45 q109) :); have q111 := (@Iff.mpr (Tropic.Good Mist.kit true true q4)
                  (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true (sup_aff X w x i)) q110 :); (Mist.Rule.bridge_np q4 q7 false (Tropic.Step.of_zero Mist.kit q30 false q105) (Tropic.Step.pos_one Mist.kit) q111 :) :);
                  have q114 := (Tropic.Step.prod_nz Mist.kit q3 q9 q10 (Tropic.Op.divRow Mist.kit q3 q2) q37 q113 :); have q115 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q3 q2) q114 :);
                  have q116 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro Mist.kit q12 9 q11 23 rfl rfl) (Tropic.Step.of_zero Mist.kit q11 true q115) :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 23 3))) q107 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q116 :); have q118 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))
                  (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q16 q29) _ q117 :); have q121 := (@Iff.mpr (q4 = 1) (Tropic.Good Mist.kit false false q30) (Tropic.Op.eqSub Mist.kit q4 q7) q105 :); have q122 := (fun
                  (q119 : Tropic.Good Mist.kit true false q40) => have q120 := (@Iff.mpr _ (Tropic.Good Mist.kit false false q40) (Tropic.Op.eqSub Mist.kit q2 q3) (Tropic.Step.sign_zero _ _ q119 q41) :); (q1
                  (Tropic.Op.iffPos _ _ q120 q121) :) :); have q127 := (fun (q123 : Tropic.Good Mist.kit true true q2) => have q124 := (Tropic.Step.prod_sign _ _ _ q10 (Tropic.Op.divRow Mist.kit q3 q2) _ _ (Classical.byContradiction q44)
                  (@Iff.mpr _ _ q45 q123) :); have q125 := (@Iff.mpr (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true (sup_aff X w x i)) q124 :); (Mist.Rule.bridge_np q4 q7 false
                  (Tropic.Step.of_zero Mist.kit q30 false q105) (Tropic.Step.pos_one Mist.kit) q125 :) :); (Tropic.Lin.finish Mist.kit q12 true q6 false (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.spot_intro Mist.kit q12 0 q6 23 rfl rfl)
                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                  (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus
                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                  (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
                  (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.spot
                  (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))))))
                  (Tropic.Lin.plus _ _ _ _ _ q57 _ q118) 0 (@Tropic.checked _ q12 _ 23 rfl rfl) (Mist.Rule.bridge_sr q2 q3 false q122 q127) :) :); have q135 := (fun (q130 : Tropic.Good Mist.kit true true q4) => have q133 := (@Iff.mp
                  (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q10) (Mist.Rule.eq_sign _ _ true (sup_aff X w x i)) q130 :); (Tropic.Step.prod_nz Mist.kit q3 q9 q10 (Tropic.Op.divRow Mist.kit q3 q2) q37 q79
                  (Tropic.Step.sign_zero _ _ q132 q133) :) :); (Tropic.Lin.finish Mist.kit q12 true q8 false (Tropic.Pack.spot (Nat.pow 23 3)) (@Tropic.spot_intro _ _ 3 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 23 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 23 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.spot
                                                                  (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9))
                                                                  (Tropic.Pack.spot (Nat.pow 23 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 23 10))))))) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.plus
                                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q84) 0
                                                                  (@Tropic.checked _ q12 _ 23 rfl rfl) (Mist.Rule.bridge_sr q4 q7 false q129 q135) :)
                exact Classical.byContradiction q137)

lemma wedge_aff (x y : X) (i j : X.ι) :
    w.wedge (X.aff x i) (X.aff y j) =
      X.chord w x y * w.sup (X.aff x i) * w.sup (X.aff y j) := by
  rw [aff_eq_inv_smul, aff_eq_inv_smul, wedge_rep]

variable {x y : X} {i : X.ι}

lemma one_le_sup_aff (hx : X.coord x i ≠ 0) : 1 ≤ w.sup (X.aff x i) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := World.sup w (aff X x i)
   let q3 := DFunLike.coe (World.v w) (X.coord x i)
   let q4 : ℝ := Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q2)
   let q5 := size X w x
   let q6 : ℝ := Tropic.Op.div Mist.kit q5 q3
   have q7 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Step.one Mist.kit))
                                              (Tropic.fork Mist.kit 3 (fun h => Real.log (Tropic.Op.inv Mist.kit q3)) fun h => Real.log q3))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Step.zero Mist.kit)
     (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q3)))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5)
     (Real.log (Tropic.Op.inv Mist.kit q3))) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q5)))) }) 3 (Real.log (Tropic.Op.inv Mist.kit q3)) 23 rfl rfl
   have q8 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Step.one Mist.kit))
                                              (Tropic.fork Mist.kit 3 (fun h => Real.log (Tropic.Op.inv Mist.kit q3)) fun h => Real.log q3))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Step.zero Mist.kit)
     (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q3)))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5)
     (Real.log (Tropic.Op.inv Mist.kit q3))) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q5)))) }) 4 (Real.log q3) 23 rfl rfl
   have q9 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Step.one Mist.kit))
                                              (Tropic.fork Mist.kit 3 (fun h => Real.log (Tropic.Op.inv Mist.kit q3)) fun h => Real.log q3))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Step.zero Mist.kit)
     (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q3)))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5)
     (Real.log (Tropic.Op.inv Mist.kit q3))) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q5)))) }) 5 (Tropic.Step.zero Mist.kit) 23 rfl rfl
   have q10 := Tropic.Lin.radd _ _ _ _ q7 _ _ q8 _ _ q9 (Mist.Rule.log_inv q3)
   have q11 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 23 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro _ _ 7 _ 23 rfl rfl) rfl)
   have q12 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q2)
   have q13 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h => Real.log
                                               (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 3 (fun h => Real.log (Tropic.Op.inv Mist.kit q3)) fun h => Real.log q3))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
     Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q3)))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q3))) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q5)))) }) 0 q4 23 rfl rfl
   have q14 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h => Real.log
                                               (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 3 (fun h => Real.log (Tropic.Op.inv Mist.kit q3)) fun h => Real.log q3))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
     Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q3)))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q3))) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q5)))) }) 1 (Real.log q2) 23 rfl rfl
   have q15 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h => Real.log
                                               (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 3 (fun h => Real.log (Tropic.Op.inv Mist.kit q3)) fun h => Real.log q3))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
     Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q3)))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q3))) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q5)))) }) 2 (Real.log
     (Tropic.Step.one Mist.kit)) 23 rfl rfl
   have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q12)
   have q17 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzPlus _ _ _ q10 _ q11)
   have q18 := Tropic.Lin.req _ _ _ _ q14 _ _ (@Tropic.spot_intro _ _ 9 _ 23 rfl rfl) (Mist.Rule.eq_log _ _ (sup_aff X w x i))
   have q19 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q5)
   have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 10 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 23 rfl rfl) _ _ q8 q19
   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 8 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 9 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 7 _ 23 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
     (Tropic.Lin.rzPlus _ _ _ q18 _ q20)
   have q22 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q21)
   have q23 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q24 := Tropic.Lin.plus _ _ _ _ _ q22 (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q9 q23)
   have q26 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q5)) (Tropic.Op.leSub Mist.kit q3 q5) (@And.left _ _ (@le_size' X w x i))
   have q28 := Tropic.Step.inv_good Mist.kit q3 (Tropic.Op.inv Mist.kit q3) rfl true true
   have q29 := Tropic.Step.inv_good Mist.kit q3 (Tropic.Op.inv Mist.kit q3) rfl true false
   have q30 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord x i)
   have q32 := Tropic.Step.inv_good Mist.kit q3 (Tropic.Op.inv Mist.kit q3) rfl false false
   have q34 := fun (q25 : Tropic.Good Mist.kit false false q5) => have q27 := (Mist.Rule.bridge_nn q3 q5 true q26 (Tropic.Step.of_zero Mist.kit q5 true q25) :); have q31 := (Tropic.Step.sign_zero _ _ (Iff.mpr q29 (And.left q30))
     (Iff.mpr q28 q27) :); have q33 := (Iff.mp (@And.right _ _ (@Mist.Abs.basic _ _ _ _)) (Iff.mp q32 q31) :); (Iff.mp (Iff.refl (¬X.coord x i = 0)) hx q33 :)
   have q37 := fun (q35 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit q3)) => Iff.mp (Iff.refl (¬X.coord x i = 0)) hx (@Iff.mp _ _ (@And.right _ _ q30) (@Iff.mp _ _ q32 q35))
   have q38 := Tropic.Step.prod_nz Mist.kit q5 (Tropic.Op.inv Mist.kit q3) q6 (Tropic.Op.divRow Mist.kit q5 q3) q34 q37
   have q39 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q5 q3) q38
   have q40 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q3))) (Real.log q6)) true q39
   have q41 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h => Real.log
                                               (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 3 (fun h => Real.log (Tropic.Op.inv Mist.kit q3)) fun h => Real.log q3))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
     Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q3)))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q3))) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q5)))) }) 8 (Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q3))) (Real.log q6)) 23 rfl rfl
   have q44 := fun (q42 : Tropic.Good Mist.kit true true q3) => have q43 := (Iff.mp (@And.right _ _ q30) (@Iff.mp _ _ q32 (@Tropic.Step.sign_zero _ _ (Iff.mpr q29 (And.left q30)) (@Iff.mpr _ _ q28 q42))) :);
     (Iff.mp (Iff.refl (¬X.coord x i = 0)) hx q43 :)
   have q45 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h => Real.log
                                               (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 3 (fun h => Real.log (Tropic.Op.inv Mist.kit q3)) fun h => Real.log q3))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
     Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q3)))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q3))) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q5)))) }) 10 (Tropic.Op.sub Mist.kit
     (Real.log q3) (Real.log q5)) 23 rfl rfl
   have q46 := Tropic.Lin.ofGood _ _ true q4 true _ _ q45 (Mist.Rule.bridge_lr q3 q5 false q26 q44)
   have q47 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q41 q40) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 10))) q46
   have q48 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
   have q49 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q15 q48) _ q47
   have q51 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q2
   have q57 := fun (q55 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.bridge_np q3 q5 true q26 q55 (And.left q30)
   have q58 := Tropic.Step.prod_sign _ _ _ q6 (Tropic.Op.divRow Mist.kit q5 q3) _ _ (Classical.byContradiction q57) (Iff.mpr q29 (And.left q30))
   have q61 := fun (q54 : Tropic.Good Mist.kit true true q2) => have q59 := (@Iff.mp (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ _ true (sup_aff X w x i)) q54 :);
     (Tropic.Step.prod_nz Mist.kit q5 (Tropic.Op.inv Mist.kit q3) q6 (Tropic.Op.divRow Mist.kit q5 q3) q34 q37 (Tropic.Step.sign_zero _ _ q58 q59) :)
   have q64 := fun (q1 : ¬1 ≤ q2) => have q53 := (fun (q50 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q2)) => have q52 := (@Iff.mpr (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit
     (Tropic.Step.one Mist.kit) q2)) q51 q50 :); (q1 q52 :) :); have q62 := (Mist.Rule.bridge_s (Tropic.Step.one Mist.kit) q2 false q53 q61 :);
     (Tropic.Lin.finish Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log q2) (Tropic.fork Mist.kit 2 (fun h => Real.log (Tropic.Step.one Mist.kit))
                                      (Tropic.fork Mist.kit 3 (fun h => Real.log (Tropic.Op.inv Mist.kit q3)) fun h => Real.log q3))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Tropic.Step.zero Mist.kit)
        (Tropic.fork Mist.kit 6 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q3)))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5)
        (Real.log (Tropic.Op.inv Mist.kit q3))) (Real.log q6)) (Tropic.fork Mist.kit 9 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q5)))) }) true q4 true (Tropic.Pack.spot (Nat.pow 23 0))
        (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
        (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 4))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 23 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7))))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot (Nat.pow 23 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 10)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))))))
        (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 23 10)))))) (Tropic.Lin.plus _ _ _ _ _ q24 _ q49) 0 (@Tropic.checked _ _ _ 23 rfl rfl) q62 :)
   exact Classical.byContradiction q64)

lemma aff_sub_le (hx : X.coord x i ≠ 0) (hy : X.coord y i ≠ 0) :
    w.sup (X.aff x i - X.aff y i) ≤
      X.chord w x y * w.sup (X.aff x i) * w.sup (X.aff y i) := by
  rw [← wedge_aff]
  exact w.sub_le_wedge (i := i) (div_self hx) (div_self hy)

lemma aff_sub_le_of_bounds {B : ℝ} (hx : X.coord x i ≠ 0) (hy : X.coord y i ≠ 0)
    (hxB : w.sup (X.aff x i) ≤ B) (hyB : w.sup (X.aff y i) ≤ B) :
    w.sup (X.aff x i - X.aff y i) ≤ B ^ 2 * X.chord w x y := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := World.sup w (aff X x i - aff X y i)
   let q3 := chord X w x y
   let q4 : ℝ := Tropic.Op.mul Mist.kit (Tropic.Op.pow Mist.kit B 2) q3
   let q5 := Real.log q4
   let q6 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) q5
   let q7 := World.sup w (aff X x i)
   let q8 : ℝ := Tropic.Op.mul Mist.kit q3 q7
   let q9 := Real.log q8
   let q10 := World.sup w (aff X y i)
   let q11 : ℝ := Tropic.Op.mul Mist.kit q8 q10
   have q12 := Tropic.spot_intro Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2)) fun h => Real.log B)
                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q2) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit q9 (Real.log q10))))
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) 0 (Real.log (Tropic.Op.pow Mist.kit B 2)) 41 rfl rfl
   have q13 := Tropic.spot_intro Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2)) fun h => Real.log B)
                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q2) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit q9 (Real.log q10))))
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) 1 (Real.log B) 41 rfl rfl
   have q14 := Tropic.Lin.rscale _ _ _ _ q12 _ _ q13 _ _ (Mist.Rule.log_pow B 2)
   have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ q12 _ _ (@Tropic.spot_intro _ _ 2 _ 41 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 41 rfl rfl) rfl)
   have q16 := Tropic.spot_intro Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2)) fun h => Real.log B)
                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q2) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit q9 (Real.log q10))))
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) 6 q6 41 rfl rfl
   have q17 := Tropic.spot_intro Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2)) fun h => Real.log B)
                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q2) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit q9 (Real.log q10))))
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) 5 q5 41 rfl rfl
   have q18 := Tropic.spot_intro Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2)) fun h => Real.log B)
                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q2) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit q9 (Real.log q10))))
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) 7 (Real.log q2) 41 rfl rfl
   have q19 := Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 (Tropic.Op.subRow Mist.kit (Real.log q2) q5)
   have q20 := Tropic.spot_intro Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2)) fun h => Real.log B)
                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q2) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit q9 (Real.log q10))))
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) 2 (Real.log q3) 41 rfl rfl
   have q21 := Tropic.spot_intro Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2)) fun h => Real.log B)
                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q2) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit q9 (Real.log q10))))
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) 8 (Real.log q7) 41 rfl rfl
   have q22 := Tropic.spot_intro Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2)) fun h => Real.log B)
                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q2) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit q9 (Real.log q10))))
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) 9 (Tropic.Op.add Mist.kit (Real.log q3)
     (Real.log q7)) 41 rfl rfl
   have q23 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7))
   have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q19) _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q22 q23)
   have q25 := Tropic.spot_intro Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2)) fun h => Real.log B)
                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q2) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit q9 (Real.log q10))))
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) 4 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) 41 rfl rfl
   have q26 := Tropic.spot_intro Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2)) fun h => Real.log B)
                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q2) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit q9 (Real.log q10))))
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) 3 (Tropic.Op.add Mist.kit (Real.log
     (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) 41 rfl rfl
   have q27 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5
   have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q25 _ _ q17 _ _ q26 q27) _ q24
   have q29 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15) _ q28
   have q30 := Tropic.spot_intro Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2)) fun h => Real.log B)
                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q2) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit q9 (Real.log q10))))
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) 11 q9 41 rfl rfl
   have q31 := Tropic.spot_intro Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2)) fun h => Real.log B)
                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q2) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit q9 (Real.log q10))))
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) 12 (Real.log q10) 41 rfl rfl
   have q32 := Tropic.spot_intro Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2)) fun h => Real.log B)
                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q2) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit q9 (Real.log q10))))
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) 13 (Tropic.Op.add Mist.kit q9
     (Real.log q10)) 41 rfl rfl
   have q33 := @Eq.refl ℝ (Tropic.Op.add Mist.kit q9 (Real.log q10))
   have q34 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 14 _ 41 rfl rfl) _ _ (@Tropic.spot_intro _ _ 15 _ 41 rfl rfl) _ _ q32 (@Tropic.Op.subRow _ _ _))
   have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q30 _ _ q31 _ _ q32 q33) _ q34
   have q36 := Tropic.spot_intro Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2)) fun h => Real.log B)
                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q2) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit q9 (Real.log q10))))
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) 10 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q3) (Real.log q7)) q9) 41 rfl rfl
   have q37 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9
   have q38 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q36 _ _ q30 _ _ q22 q37)
   have q39 := Tropic.spot_intro Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2)) fun h => Real.log B)
                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q2) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit q9 (Real.log q10))))
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) 16 (Tropic.Op.sub Mist.kit (Real.log q2)
     (Real.log q11)) 41 rfl rfl
   have q40 := Tropic.spot_intro Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2)) fun h => Real.log B)
                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                               Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h =>
                                               Real.log q2) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit q9 (Real.log q10))))
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) 15 (Real.log q11) 41 rfl rfl
   have q41 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q11)
   have q42 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log B)
   have q43 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 17 _ 41 rfl rfl) _ _ q13 _ _ q21 q42
   have q44 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log B)
   have q45 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 18 _ 41 rfl rfl) _ _ q13 _ _ q31 q44
   have q46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q39 _ _ q40 _ _ q18 q41) _ (Tropic.Lin.rzPlus _ _ _ q43 _ q45)
   have q47 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q38 _ q35) _ q46
   have q48 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q29 _ q47)
   have q53 := Tropic.Step.pow_even Mist.kit B (Tropic.Op.pow Mist.kit B 2) 1 rfl
   have q54 := Tropic.Step.prod_sign _ _ _ _ rfl false false q53 (chord_nonneg X w x y)
   let q55 := DFunLike.coe (World.v w) (X.coord x i)
   have q57 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q55 (size X w x))) (Tropic.Op.leSub Mist.kit q55 (size X w x)) (@And.left _ _ (@le_size' X w x i))
   have q58 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord x i)
   have q60 := fun (q56 : ¬Tropic.Good Mist.kit true false (size X w x)) => Mist.Rule.bridge_np q55 (size X w x) true q57 q56 (And.left q58)
   let q61 : ℝ := Tropic.Op.div Mist.kit (size X w x) q55
   have q62 := Tropic.Step.inv_good Mist.kit q55 (Tropic.Op.inv Mist.kit q55) rfl true false
   have q63 := Tropic.Step.prod_sign _ _ _ q61 (Tropic.Op.divRow Mist.kit (size X w x) q55) _ _ (Classical.byContradiction q60) (Iff.mpr q62 (And.left q58))
   have q64 := @Iff.mpr (Tropic.Good Mist.kit true false q7) (Tropic.Good Mist.kit true false q61) (Mist.Rule.eq_sign _ _ false (sup_aff X w x i)) q63
   have q65 := Tropic.Step.prod_sign Mist.kit q3 q7 q8 (@Eq.refl ℝ q8) false false (chord_nonneg X w x y) q64
   have q66 := Tropic.Step.pow_zero_link Mist.kit B (Tropic.Op.pow Mist.kit B 2) 1 rfl
   have q68 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 B)) (Tropic.Op.leSub Mist.kit q10 B) hyB
   have q71 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q11)) (Tropic.Op.leSub Mist.kit q2 q11) (aff_sub_le _ w hx hy)
   let q76 := DFunLike.coe (World.v w) (X.coord y i)
   have q78 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q76 (size X w y))) (Tropic.Op.leSub Mist.kit q76 (size X w y)) (@And.left _ _ (@le_size' X w y i))
   have q79 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord y i)
   have q81 := fun (q77 : ¬Tropic.Good Mist.kit true false (size X w y)) => Mist.Rule.bridge_np q76 (size X w y) true q78 q77 (And.left q79)
   let q82 : ℝ := Tropic.Op.div Mist.kit (size X w y) q76
   have q83 := Tropic.Step.inv_good Mist.kit q76 (Tropic.Op.inv Mist.kit q76) rfl true false
   have q84 := Tropic.Step.prod_sign _ _ _ q82 (Tropic.Op.divRow Mist.kit (size X w y) q76) _ _ (Classical.byContradiction q81) (Iff.mpr q83 (And.left q79))
   have q85 := @Iff.mpr (Tropic.Good Mist.kit true false q10) (Tropic.Good Mist.kit true false q82) (Mist.Rule.eq_sign _ _ false (sup_aff X w y i)) q84
   have q103 := Tropic.spot_intro Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2)) fun h => Real.log B)
                                                (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h =>
                                                Real.log q2) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit q9 (Real.log q10))))
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) 14 (Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) 41 rfl rfl
   have q111 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 B)) (Tropic.Op.leSub Mist.kit q7 B) hxB
   have q112 := Tropic.spot_intro Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2)) fun h => Real.log B)
                                                (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h =>
                                                Real.log q2) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit q9 (Real.log q10))))
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) 17 (Tropic.Op.sub Mist.kit (Real.log q7)
     (Real.log B)) 41 rfl rfl
   have q118 := Tropic.spot_intro Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2)) fun h => Real.log B)
                                                (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                                Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h =>
                                                Real.log q2) fun h => Real.log q7)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h => Tropic.Op.add Mist.kit q9 (Real.log q10))))
     (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11)) fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit
     (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) 18 (Tropic.Op.sub Mist.kit (Real.log q10)
     (Real.log B)) 41 rfl rfl
   have q126 := fun (q1 : (¬q2 ≤ B ^ 2 * q3 :)) => have q52 := (fun (q50 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4)) => have q51 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4))
     (Tropic.Op.leSub Mist.kit q2 q4) q50 :); (q1 q51 :) :); have q73 := (fun (q49 : Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit B 2)) => have q67 := (@Iff.mp (Tropic.Good Mist.kit false false (Tropic.Op.pow Mist.kit B 2))
     (Tropic.Good Mist.kit false false B) q66 q49 :); have q69 := (Mist.Rule.bridge_nn q10 B true q68 (Tropic.Step.of_zero Mist.kit B true q67) :); have q70 := (Tropic.Step.prod_sign _ _ _ _ rfl false true q65 q69 :);
     (Mist.Rule.bridge_pn q2 q4 false q52 q54 (Mist.Rule.bridge_nn q2 q11 true q71 q70) :) :); have q87 := (fun (q74 : Tropic.Good Mist.kit false false q3) => have q75 := (Tropic.Step.prod_sign _ _ _ q8 rfl _ _
     (Tropic.Step.of_zero Mist.kit q3 true q74) q64 :); have q86 := (Mist.Rule.bridge_nn q2 q11 true q71 (Tropic.Step.prod_sign _ _ _ _ rfl true _ q75 q85) :); (Mist.Rule.bridge_pn q2 q4 false q52 q54 q86 :) :);
     have q88 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q73 q87) :); have q89 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2))
     (Real.log q3)) q5) true q88 :); have q93 := (fun (q90 : Tropic.Good Mist.kit false false q7) => have q91 := (Tropic.Step.prod_sign Mist.kit q3 q7 q8 (@Eq.refl ℝ q8) false true (chord_nonneg X w x y)
     (Tropic.Step.of_zero Mist.kit q7 true q90) :); have q92 := (Mist.Rule.bridge_nn q2 q11 true q71 (Tropic.Step.prod_sign _ _ _ _ rfl true _ q91 q85) :); (Mist.Rule.bridge_pn q2 q4 false q52 q54 q92 :) :);
     have q94 := (Tropic.Step.prod_nz Mist.kit q3 q7 q8 rfl q87 q93 :); have q95 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) false (Mist.Rule.log_mul _ _ _ rfl q94) :);
     have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q25 q89) (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q36 q95) :); have q100 := (fun
     (q97 : Tropic.Good Mist.kit false false q10) => have q98 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q65 (Tropic.Step.of_zero Mist.kit q10 true q97) :); (Mist.Rule.bridge_pn q2 q4 false q52 q54
     (Mist.Rule.bridge_nn q2 q11 true q71 q98) :) :); have q101 := (Tropic.Step.prod_nz Mist.kit q8 q10 q11 (@Eq.refl ℝ q11) q94 q100 :); have q102 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9
     (Real.log q10)) (Real.log q11)) false (Mist.Rule.log_mul _ _ _ rfl q101) :); have q104 := (Mist.Rule.bridge_lr q2 q11 false q71 (Mist.Rule.bridge_pn q2 q4 false q52 q54) :); have q105 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 41 14)) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q103 q102) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16))) (Tropic.Lin.ofGood _ _ true q6 true _ _ q39 q104) :); have q110 := (fun (q106 : Tropic.Good Mist.kit true true q7) =>
     have q107 := (Tropic.Step.prod_sign Mist.kit q3 q7 q8 (@Eq.refl ℝ q8) false true (chord_nonneg X w x y) q106 :); have q108 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q107 q85 :); (Mist.Rule.bridge_pn q2 q4 false q52 q54
     (Mist.Rule.bridge_nn q2 q11 true q71 q108) :) :); have q113 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q112 (Mist.Rule.bridge_lr q7 B false q111 q110) :); have q117 := (fun (q114 : Tropic.Good Mist.kit true true q10) =>
     have q115 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q65 q114 :); (Mist.Rule.bridge_pn q2 q4 false q52 q54 (Mist.Rule.bridge_nn q2 q11 true q71 q115) :) :); have q119 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q118
     (Mist.Rule.bridge_lr q10 B false q68 q117) :); have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17))) q113 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18))) q119 :);
     have q121 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q48 _ q96) _ (Tropic.Lin.plus _ _ _ _ _ q105 _ q120) :); have q124 := (fun (q122 : Tropic.Good Mist.kit true true q4) => Tropic.Step.prod_nz _ _ _ _ rfl q73 q87
     (Tropic.Step.sign_zero _ _ q54 q122) :); (Tropic.Lin.finish Mist.kit ({ base := 41, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit B 2))
                                                                               fun h => Real.log B) (Tropic.fork Mist.kit 2 (fun h => Real.log q3) fun h => Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2)) (Real.log q3)))
                                                                               (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log (Tropic.Op.pow Mist.kit B 2))
                                                                               (Real.log q3)) q5) fun h => q5) (Tropic.fork Mist.kit 6 (fun h => q6) (Tropic.fork Mist.kit 7 (fun h => Real.log q2) fun h => Real.log q7))))
                                                                               (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) fun h =>
                                                 Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9) (Tropic.fork Mist.kit 11 (fun h => q9) (Tropic.fork Mist.kit 12 (fun h => Real.log q10) fun h =>
                                                 Tropic.Op.add Mist.kit q9 (Real.log q10)))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 (Real.log q10)) (Real.log q11))
                                                 fun h => Real.log q11) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q11)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Real.log q7)
                                                 (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log B))))) }) true q6 true (Tropic.Pack.spot (Nat.pow 41 6)) (@Tropic.spot_intro _ _ 6 _ 41 rfl rfl) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 41 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                 (Tropic.Pack.spot (Nat.pow 41 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 0)) (Tropic.Pack.spot (Nat.pow 41 2))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 41 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 4)) (Tropic.Pack.spot (Nat.pow 41 5))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 41 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 6)) (Tropic.Pack.spot (Nat.pow 41 5)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 2)) (Tropic.Pack.spot (Nat.pow 41 8))) (Tropic.Pack.swap
                                                 (Tropic.Pack.spot (Nat.pow 41 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 10)) (Tropic.Pack.spot
                                                 (Nat.pow 41 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 11)) (Tropic.Pack.spot
                                                 (Nat.pow 41 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.spot
                                                 (Nat.pow 41 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 16)) (Tropic.Pack.spot
                                                 (Nat.pow 41 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 17)) (Tropic.Pack.spot
                                                 (Nat.pow 41 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 8)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 18)) (Tropic.Pack.spot (Nat.pow 41 1)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 12)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 4))) (Tropic.Pack.spot (Nat.pow 41 10)))) (Tropic.Pack.plus
                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 41 14)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 16)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 17)))
                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 41 18)))))) q121 0 (@Tropic.checked _ _ _ 41 rfl rfl) (Mist.Rule.bridge_s q2 q4 false q52 q124) :)
   exact Classical.byContradiction q126)

lemma chord_le_aff' (x y : X) (i j : X.ι) :
    X.chord w x y * w.sup (X.aff x i) ≤ w.loss 2 * w.sup (X.aff x i - X.aff y j) := by
  rw [aff_eq_inv_smul, aff_eq_inv_smul]
  exact X.chord_le_sub ..

lemma chord_le_aff (hx : X.coord x i ≠ 0) (y : X) :
    X.chord w x y ≤ w.loss 2 * w.sup (X.aff x i - X.aff y i) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := chord X w x y
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := World.loss w 2
   let q5 := World.sup w (aff X x i - aff X y i)
   let q6 : ℝ := Tropic.Op.mul Mist.kit q4 q5
   let q7 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)
   let q8 := World.sup w (aff X x i)
   let q9 : ℝ := Tropic.Op.mul Mist.kit q2 q8
   have q10 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q6) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                               (Tropic.fork Mist.kit 3 (fun h => Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q6)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log (Tropic.Step.one Mist.kit)) (Real.log q8)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 0 q7 21 rfl rfl
   have q11 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q6) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                               (Tropic.fork Mist.kit 3 (fun h => Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q6)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log (Tropic.Step.one Mist.kit)) (Real.log q8)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 1 (Real.log q6) 21 rfl rfl
   have q12 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q6) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                               (Tropic.fork Mist.kit 3 (fun h => Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q6)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log (Tropic.Step.one Mist.kit)) (Real.log q8)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 2 (Real.log q2) 21 rfl rfl
   have q13 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q6)
   have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q13)
   have q15 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ q12 _ _ (@Tropic.spot_intro _ _ 3 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 4 _ 21 rfl rfl) rfl)
   have q16 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q6) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                               (Tropic.fork Mist.kit 3 (fun h => Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q6)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log (Tropic.Step.one Mist.kit)) (Real.log q8)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 5 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)) (Real.log q9)) 21 rfl rfl
   have q17 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q6) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                               (Tropic.fork Mist.kit 3 (fun h => Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q6)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log (Tropic.Step.one Mist.kit)) (Real.log q8)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 6 (Real.log q9) 21 rfl rfl
   have q18 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q6) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                               (Tropic.fork Mist.kit 3 (fun h => Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q6)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log (Tropic.Step.one Mist.kit)) (Real.log q8)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 4 (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)) 21 rfl rfl
   have q19 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)) (Real.log q9)
   have q20 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q6) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                               (Tropic.fork Mist.kit 3 (fun h => Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q6)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log (Tropic.Step.one Mist.kit)) (Real.log q8)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 7 (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q6)) 21 rfl rfl
   have q21 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log q6)
   have q22 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q8)
   have q23 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q6) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                               (Tropic.fork Mist.kit 3 (fun h => Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q6)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log (Tropic.Step.one Mist.kit)) (Real.log q8)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 8 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q8)) 21 rfl rfl
   have q24 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q6) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                               (Tropic.fork Mist.kit 3 (fun h => Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q6)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log (Tropic.Step.one Mist.kit)) (Real.log q8)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 3 (Real.log q8) 21 rfl rfl
   have q25 := Tropic.spot_intro Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q6) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                               (Tropic.fork Mist.kit 3 (fun h => Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q6)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit
     (Real.log (Tropic.Step.one Mist.kit)) (Real.log q8)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 9 (Real.log (Tropic.Step.one Mist.kit)) 21 rfl rfl
   have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q11 _ _ q17 q21) _ (Tropic.Lin.radd _ _ _ _ q23 _ _ q24 _ _ q25 q22)
   have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ q18 q19) _ q26
   have q28 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q14 _ q15) _ q27
   have q34 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q4)) (Tropic.Op.leSub Mist.kit q2 q4) (chord_le X w x y)
   have q36 := fun (q33 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q2 q4 true q34 q33 (chord_nonneg X w x y)
   have q37 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (aff X x i - aff X y i)
   have q38 := Tropic.Step.prod_sign Mist.kit q4 q5 q6 (@Eq.refl ℝ q6) false false (Classical.byContradiction q36) q37
   have q42 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q8
   have q43 := @Iff.mp (1 ≤ q8) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q8)) q42 (one_le_sup_aff _ w hx)
   have q45 := fun (q41 : Tropic.Good Mist.kit false false q8) => have q44 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q8 true q43 (Tropic.Step.of_zero Mist.kit q8 true q41) :); (Tropic.Step.pos_one _ q44 :)
   let q50 := DFunLike.coe (World.v w) (X.coord x i)
   have q52 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q50 (size X w x))) (Tropic.Op.leSub Mist.kit q50 (size X w x)) (@And.left _ _ (@le_size' X w x i))
   have q53 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord x i)
   have q55 := fun (q51 : ¬Tropic.Good Mist.kit true false (size X w x)) => Mist.Rule.bridge_np q50 (size X w x) true q52 q51 (And.left q53)
   let q56 : ℝ := Tropic.Op.div Mist.kit (size X w x) q50
   have q57 := Tropic.Step.inv_good Mist.kit q50 (Tropic.Op.inv Mist.kit q50) rfl true false
   have q58 := Tropic.Step.prod_sign _ _ _ q56 (Tropic.Op.divRow Mist.kit (size X w x) q50) _ _ (Classical.byContradiction q55) (Iff.mpr q57 (And.left q53))
   have q59 := @Iff.mpr (Tropic.Good Mist.kit true false q8) (Tropic.Good Mist.kit true false q56) (Mist.Rule.eq_sign _ _ false (sup_aff X w x i)) q58
   have q60 := Tropic.Step.prod_sign Mist.kit q2 q8 q9 (@Eq.refl ℝ q9) false false (chord_nonneg X w x y) q59
   have q63 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q6)) (Tropic.Op.leSub Mist.kit q9 q6) (chord_le_aff' X w x y i i)
   have q65 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
   have q66 := Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) q8 false q43 (Tropic.Step.pos_one Mist.kit)
   have q67 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q25 q65) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) (Tropic.Lin.ofGood _ _ true q7 true _ _ q23 q66)
   have q74 := fun (q1 : ¬q2 ≤ q4 * q5) => have q32 := (fun (q30 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) => have q31 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6))
     (Tropic.Op.leSub Mist.kit q2 q6) q30 :); (q1 q31 :) :); have q40 := (fun (q29 : Tropic.Good Mist.kit false false q2) => Mist.Rule.bridge_pn q2 q6 false q32 q38 (Tropic.Step.of_zero Mist.kit q2 true q29) :);
     have q46 := (Tropic.Step.prod_nz Mist.kit q2 q8 q9 rfl q40 q45 :); have q47 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)) (Real.log q9)) true
     (Mist.Rule.log_mul _ _ _ rfl q46) :); have q48 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q28) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q16 q47) :); have q62 := (fun
     (q49 : Tropic.Good Mist.kit true true q9) => Tropic.Step.prod_nz Mist.kit q2 q8 q9 rfl q40 q45 (Tropic.Step.sign_zero _ _ q60 q49) :); have q64 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q20
     (Mist.Rule.bridge_lr q9 q6 false q63 q62) :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) q64 _ q67 :); have q72 := (fun (q69 : Tropic.Good Mist.kit true true q6) =>
     have q70 := (Tropic.Step.sign_zero _ _ q60 (Mist.Rule.bridge_nn q9 q6 true q63 q69) :); (Tropic.Step.prod_nz Mist.kit q2 q8 q9 rfl q40 q45 q70 :) :);
     (Tropic.Lin.finish Mist.kit ({ base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q6) (Tropic.fork Mist.kit 2 (fun h => Real.log q2) (Tropic.fork Mist.kit 3
                                      (fun h => Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q8)))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
        (Real.log q2) (Real.log q8)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q6)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Real.log
        (Tropic.Step.one Mist.kit)) (Real.log q8)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) true q7 true (Tropic.Pack.spot (Nat.pow 21 0)) (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 2)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))))))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))
        (Tropic.Lin.plus _ _ _ _ _ q48 _ q68) 0 (@Tropic.checked _ _ _ 21 rfl rfl) (Mist.Rule.bridge_s q2 q6 false q32 q72) :)
   exact Classical.byContradiction q74)

lemma aff_bound_of_chord {B : ℝ} (hx : X.coord x i ≠ 0) (hxB : w.sup (X.aff x i) ≤ B)
    (h : X.chord w x y < (w.loss 2 * B)⁻¹) :
    X.coord y i ≠ 0 ∧ w.sup (X.aff y i) ≤ w.loss 2 * B := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := World.sup w (aff X y i)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := World.loss w 2
   let q5 : ℝ := Tropic.Op.mul Mist.kit q4 B
   let q6 := size X w x
   let q7 : ℝ := Tropic.Op.inv Mist.kit q6
   let q8 := DFunLike.coe (World.v w) (X.coord x i)
   let q9 : ℝ := Tropic.Op.div Mist.kit q8 q6
   let q10 := chord X w x y
   let q11 := DFunLike.coe (World.v w) (X.coord y i)
   let q12 := size X w y
   let q13 : ℝ := Tropic.Op.div Mist.kit q11 q12
   let q14 : ℝ := Tropic.Op.sup Mist.kit q10 q13
   let q15 := Real.log q14
   let q16 : ℝ := Tropic.Op.mul Mist.kit q4 q14
   let q17 : ℝ := Tropic.Op.inv Mist.kit q5
   let q18 : ℝ := Tropic.Op.sub Mist.kit (Real.log q17) (Real.log q10)
   let q19 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q5)
   let q20 : ℝ := Tropic.Op.inv Mist.kit q12
   let q21 : ℝ := Tropic.Op.div Mist.kit q12 q11
   let q22 : (Tropic.Basis Mist.kit) := { base := 75, env := Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log B)
                                            (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log B)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log B))
                                            (Real.log q5)) fun h => Real.log q5))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q7) fun h => Real.log q6) (Tropic.fork Mist.kit 7 (fun h => Tropic.Step.zero Mist.kit)
                                            (Tropic.fork Mist.kit 8 (fun h => Real.log q8) fun h => Tropic.Op.add Mist.kit (Real.log q8) (Real.log q7))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q7)) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit q15 (Real.log q10))
                                            (Tropic.fork Mist.kit 13 (fun h => Real.log q10) fun h => q15))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.add Mist.kit (Real.log q4) q15) fun h =>
                                            Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) q15) (Real.log q16)) (Tropic.fork Mist.kit 17 (fun h => Real.log q16) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit
                                            (Real.log q9) (Real.log q16)) fun h => Tropic.Op.sub Mist.kit (Real.log (World.sup w (aff X x i))) (Real.log B)))))) (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 21
     (Tropic.fork Mist.kit 20 (fun h => Real.log (World.sup w (aff X x i))) fun h => Real.log q17) (Tropic.fork Mist.kit 22 (fun h => q18) (Tropic.fork Mist.kit 23 (fun h => Real.log (Tropic.Op.inv Mist.kit q8)) fun h =>
     Tropic.Op.add Mist.kit (Real.log q6) (Real.log (Tropic.Op.inv Mist.kit q8))))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log
     (Tropic.Op.inv Mist.kit q8))) (Real.log (Tropic.Op.div Mist.kit q6 q8))) fun h => Real.log (Tropic.Op.div Mist.kit q6 q8)) (Tropic.fork Mist.kit 27 (fun h => q19) (Tropic.fork Mist.kit 28 (fun h => Real.log q2) fun h =>
     Real.log q20)))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Real.log q12) fun h => Real.log q11) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q20))
     (Tropic.fork Mist.kit 33 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q20)) (Real.log q13)) fun h => Real.log q13))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h =>
     Tropic.Op.sub Mist.kit q15 (Real.log q13)) fun h => Real.log (Tropic.Op.inv Mist.kit q11)) (Tropic.fork Mist.kit 37 (fun h => Tropic.Op.add Mist.kit (Real.log q12) (Real.log (Tropic.Op.inv Mist.kit q11))) (Tropic.fork Mist.kit 38
     (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log (Tropic.Op.inv Mist.kit q11))) (Real.log q21)) fun h => Real.log q21))))) }
   have q23 := Tropic.spot_intro Mist.kit q22 0 (Real.log q4) 75 rfl rfl
   have q24 := Tropic.spot_intro Mist.kit q22 1 (Real.log B) 75 rfl rfl
   have q25 := Tropic.spot_intro Mist.kit q22 2 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log B)) 75 rfl rfl
   have q26 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q4) (Real.log B))
   have q27 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q23 _ _ q24 _ _ q25 q26)
   have q28 := Tropic.spot_intro Mist.kit q22 4 (Real.log q5) 75 rfl rfl
   have q29 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q22 3 _ 75 rfl rfl) _ _ q28 _ _ q25 (@Tropic.Op.subRow _ _ _)
   have q30 := Tropic.spot_intro Mist.kit q22 5 (Real.log q7) 75 rfl rfl
   have q31 := Tropic.spot_intro Mist.kit q22 6 (Real.log q6) 75 rfl rfl
   have q32 := Tropic.spot_intro Mist.kit q22 7 (Tropic.Step.zero Mist.kit) 75 rfl rfl
   have q33 := Tropic.Lin.radd _ _ _ _ q30 _ _ q31 _ _ q32 (Mist.Rule.log_inv q6)
   have q34 := Tropic.Lin.rzPlus _ _ _ q33 _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.radd _ q22 _ _ (@Tropic.spot_intro _ q22 8 _ 75 rfl rfl) _ _ q30 _ _ (@Tropic.spot_intro _ q22 9 _ 75 rfl rfl) rfl))
   have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29) _ q34
   have q36 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q22 _ _ q23 q15 _ (@Tropic.spot_intro _ q22 14 q15 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 15 _ 75 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.radd _ q22 _ _
     (@Tropic.spot_intro _ q22 16 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 17 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 15 _ 75 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q37 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q22 10 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 11 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 9 _ 75 rfl rfl) (@Tropic.Op.subRow _ _ _)
   have q38 := Tropic.spot_intro Mist.kit q22 13 (Real.log q10) 75 rfl rfl
   have q39 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q22 12 _ 75 rfl rfl) _ _ q38 _ _ (Tropic.spot_intro Mist.kit q22 14 q15 75 rfl rfl) (Tropic.Op.subRow Mist.kit q15 (Real.log q10))
   have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q37 _ q39) _ q36
   have q41 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q22 _ _ (@Tropic.spot_intro _ q22 21 _ 75 rfl rfl) _ _ q28 _ _ q32 (@Mist.Rule.log_inv q5))
   have q42 := Tropic.spot_intro Mist.kit q22 21 (Real.log q17) 75 rfl rfl
   have q43 := Tropic.Op.subRow Mist.kit (Real.log q17) (Real.log q10)
   have q44 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q22 22 q18 75 rfl rfl) _ _ q38 _ _ q42 q43
   have q45 := Tropic.Lin.rzPlus _ _ _ q41 _ (Tropic.Lin.rzNeg _ _ _ q44)
   have q46 := Tropic.spot_intro Mist.kit q22 18 (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log q16)) 75 rfl rfl
   have q47 := Tropic.spot_intro Mist.kit q22 17 (Real.log q16) 75 rfl rfl
   have q48 := Tropic.spot_intro Mist.kit q22 11 (Real.log q9) 75 rfl rfl
   have q49 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log q16)
   have q50 := Tropic.spot_intro Mist.kit q22 20 (Real.log (World.sup w (aff X x i))) 75 rfl rfl
   have q51 := Tropic.Op.subRow Mist.kit (Real.log (World.sup w (aff X x i))) (Real.log B)
   have q52 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q22 19 _ 75 rfl rfl) _ _ q24 _ _ q50 q51
   have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q46 _ _ q47 _ _ q48 q49) _ q52
   have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q22 _ _ (@Tropic.spot_intro _ q22 23 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 8 _ 75 rfl rfl) _ _ q32 (@Mist.Rule.log_inv q8)) _ (@Tropic.Lin.rzNeg _ q22 _
     (@Tropic.Lin.radd _ q22 _ _ q31 _ _ (@Tropic.spot_intro _ q22 23 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 24 _ 75 rfl rfl) rfl))
   have q55 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q22 _ _ (@Tropic.spot_intro _ q22 25 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 26 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 24 _ 75 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
     (@Tropic.Lin.req _ q22 _ _ q50 _ _ (@Tropic.spot_intro _ q22 26 _ 75 rfl rfl) (@Mist.Rule.eq_log _ _ (@sup_aff X w x i)))
   have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q53 _ q45) _ (Tropic.Lin.rzPlus _ _ _ q54 _ q55)
   have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q35 _ q40) _ q56
   have q58 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q59 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q57) (Tropic.Pack.spot (Nat.pow 75 7)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q32 q58)
   have q63 := fun (q61 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q17 q10)) => have q62 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q17 q10)) (Tropic.Op.leSub Mist.kit q17 q10) q61 :);
     (Iff.mp (Tropic.Op.ltNot Mist.kit q10 q17) h q62 :)
   have q64 := Tropic.Step.inv_good Mist.kit q5 q17 (@Eq.refl ℝ q17) true true
   have q67 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q4)) (Tropic.Op.leSub Mist.kit q10 q4) (chord_le X w x y)
   have q69 := fun (q66 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q10 q4 true q67 q66 (chord_nonneg X w x y)
   have q72 := fun (q65 : ¬Tropic.Good Mist.kit true false B) => have q70 := (Tropic.Step.prod_sign _ _ B q5 rfl _ true (Classical.byContradiction q69) (Tropic.Step.sign_cover _ _ q65) :);
     (Mist.Rule.bridge_pn q17 q10 false q63 (chord_nonneg X w x y) (Iff.mpr q64 q70) :)
   have q75 := fun (q60 : Tropic.Good Mist.kit false false q4) => have q73 := (Tropic.Step.prod_sign _ _ _ q5 rfl _ _ (Tropic.Step.of_zero Mist.kit q4 true q60) (Classical.byContradiction q72) :);
     (Mist.Rule.bridge_pn q17 q10 false q63 (chord_nonneg X w x y) (Iff.mpr q64 q73) :)
   have q79 := fun (q76 : Tropic.Good Mist.kit false false B) => have q77 := (Tropic.Step.prod_sign _ _ _ q5 rfl _ _ (Classical.byContradiction q69) (Tropic.Step.of_zero Mist.kit B true q76) :);
     (Mist.Rule.bridge_pn q17 q10 false q63 (chord_nonneg X w x y) (Iff.mpr q64 q77) :)
   have q80 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit q4 B q5 rfl q75 q79)
   have q81 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log B)) (Real.log q5)) true q80
   have q82 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro _ q22 3 _ 75 rfl rfl) q81
   have q85 := fun (q83 : Tropic.Good Mist.kit false false q8) => Iff.mp (Iff.refl (¬X.coord x i = 0)) hx (@Iff.mp _ _ (@And.right _ _ (@Mist.Abs.basic _ _ _ _)) q83)
   have q87 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q6)) (Tropic.Op.leSub Mist.kit q8 q6) (@And.left _ _ (@le_size' X w x i))
   have q88 := Tropic.Step.inv_good Mist.kit q6 q7 rfl true true
   have q90 := Tropic.Step.inv_good Mist.kit q8 (Tropic.Op.inv Mist.kit q8) rfl true true
   have q92 := Tropic.Step.inv_good Mist.kit q8 (Tropic.Op.inv Mist.kit q8) rfl true false
   have q93 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord x i)
   have q95 := Tropic.Step.inv_good Mist.kit q8 (Tropic.Op.inv Mist.kit q8) rfl false false
   have q97 := fun (q86 : Tropic.Good Mist.kit false false q7) => have q89 := (Iff.mp q88 (Tropic.Step.of_zero Mist.kit q7 true q86) :); have q91 := (Iff.mpr q90 (Mist.Rule.bridge_nn q8 q6 true q87 q89) :);
     have q94 := (Tropic.Step.sign_zero _ _ (Iff.mpr q92 (And.left q93)) q91 :); have q96 := (Iff.mp (@And.right _ _ (@Mist.Abs.basic _ _ _ _)) (Iff.mp q95 q94) :); (Iff.mp (Iff.refl (¬X.coord x i = 0)) hx q96 :)
   have q98 := Tropic.Step.prod_nz Mist.kit q8 q7 q9 (Tropic.Op.divRow Mist.kit q8 q6) q85 q97
   have q99 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q8 q6) q98
   have q100 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) (Real.log q7)) (Real.log q9)) true q99
   have q101 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro _ q22 10 _ 75 rfl rfl) q100
   have q102 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 3))) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 10))) q101
   have q104 := Tropic.spot_intro Mist.kit q22 28 (Real.log q2) 75 rfl rfl
   have q105 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q5)
   have q106 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q22 27 q19 75 rfl rfl) _ _ q28 _ _ q104 q105
   have q107 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q106) _ q34
   have q108 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q27 _ q29) _ q107
   have q109 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.radd _ q22 _ _ (@Tropic.spot_intro _ q22 29 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 30 _ 75 rfl rfl) _ _ q32 (@Mist.Rule.log_inv q12))) _
     (@Tropic.Lin.radd _ q22 _ _ (@Tropic.spot_intro _ q22 31 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 29 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 32 _ 75 rfl rfl) rfl)
   have q110 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q22 _ _ (@Tropic.spot_intro _ q22 33 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 34 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 32 _ 75 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q111 := Tropic.spot_intro Mist.kit q22 35 (Tropic.Op.sub Mist.kit q15 (Real.log q13)) 75 rfl rfl
   have q112 := Tropic.spot_intro Mist.kit q22 34 (Real.log q13) 75 rfl rfl
   have q113 := Tropic.Lin.radd _ _ _ _ q111 _ _ q112 _ _ (Tropic.spot_intro Mist.kit q22 14 q15 75 rfl rfl) (Tropic.Op.subRow Mist.kit q15 (Real.log q13))
   have q114 := Tropic.Lin.radd _ _ _ _ q23 _ _ (Tropic.spot_intro Mist.kit q22 14 q15 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 15 _ 75 rfl rfl) rfl
   have q115 := Tropic.Lin.rzPlus _ _ _ q110 _ (Tropic.Lin.rzPlus _ _ _ q113 _ q114)
   have q116 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q37 _ q109) _ q115
   have q117 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.radd _ q22 _ _ (@Tropic.spot_intro _ q22 16 _ 75 rfl rfl) _ _ q47 _ _ (@Tropic.spot_intro _ q22 15 _ 75 rfl rfl) (@Tropic.Op.subRow _ _ _))) _
     (Tropic.Lin.radd _ _ _ _ q46 _ _ q47 _ _ q48 q49)
   have q118 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.radd _ q22 _ _ (@Tropic.spot_intro _ q22 36 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 31 _ 75 rfl rfl) _ _ q32 (@Mist.Rule.log_inv q11))) _
     (@Tropic.Lin.radd _ q22 _ _ (@Tropic.spot_intro _ q22 30 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 36 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 37 _ 75 rfl rfl) rfl)
   have q119 := Tropic.Lin.rzPlus _ _ _ q117 _ (Tropic.Lin.rzPlus _ _ _ q52 _ q118)
   have q120 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q22 _ _ q104 _ _ (@Tropic.spot_intro _ q22 39 _ 75 rfl rfl) (@Mist.Rule.eq_log q2 q21 (@sup_aff X w y i)))
   have q121 := Tropic.Lin.rzPlus _ _ _ q120 _ (@Tropic.Lin.radd _ q22 _ _ (@Tropic.spot_intro _ q22 23 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 8 _ 75 rfl rfl) _ _ q32 (@Mist.Rule.log_inv q8))
   have q122 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.radd _ q22 _ _ (@Tropic.spot_intro _ q22 38 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 39 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 37 _ 75 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q121
   have q123 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q22 _ (@Tropic.Lin.radd _ q22 _ _ q31 _ _ (@Tropic.spot_intro _ q22 23 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q22 24 _ 75 rfl rfl) rfl)) _ q55
   have q124 := Tropic.Lin.rzPlus _ _ _ q119 _ (Tropic.Lin.rzPlus _ _ _ q122 _ q123)
   have q125 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q108 _ q116) _ q124
   have q126 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q19 _ q125) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 3))) (@Tropic.Lin.ofGood _ q22 _ q19 _ _ _ (@Tropic.spot_intro _ q22 3 _ 75 rfl rfl) q81)
   have q128 := Tropic.Step.inv_good Mist.kit q6 q7 rfl true false
   have q131 := fun (q129 : ¬Tropic.Good Mist.kit true false q6) => Mist.Rule.bridge_np q8 q6 true q87 q129 (And.left q93)
   have q132 := Tropic.Step.prod_sign Mist.kit q8 q7 q9 (Tropic.Op.divRow Mist.kit q8 q6) false false (And.left q93) (Iff.mpr q128 (Classical.byContradiction q131))
   have q133 := Tropic.Step.inv_good Mist.kit q11 (Tropic.Op.inv Mist.kit q11) rfl true true
   have q134 := Tropic.Step.inv_good Mist.kit q11 (Tropic.Op.inv Mist.kit q11) rfl false false
   have q136 := Tropic.Step.inv_good Mist.kit q12 q20 rfl true false
   have q138 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q12)) (Tropic.Op.leSub Mist.kit q11 q12) (@And.left _ _ (@le_size' X w y i))
   have q139 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord y i)
   have q141 := fun (q137 : ¬Tropic.Good Mist.kit true false q12) => Mist.Rule.bridge_np q11 q12 true q138 q137 (And.left q139)
   have q145 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q16)) (Tropic.Op.leSub Mist.kit q9 q16) (coord_le_chord X w x y i)
   have q150 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q12
   have q151 := @Iff.mp (1 ≤ q12) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q12)) q150 (one_le_size X w y)
   have q152 := Tropic.Step.inv_good Mist.kit q12 q20 rfl true true
   have q155 := fun (q149 : Tropic.Good Mist.kit false false q20) => have q153 := (Iff.mp q152 (Tropic.Step.of_zero Mist.kit q20 true q149) :); have q154 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) q12 true q151 q153 :);
     (Tropic.Step.pos_one _ q154 :)
   have q168 := fun (q164 : Tropic.Good Mist.kit false false q14) => have q165 := (Tropic.Step.prod_sign _ _ _ q16 rfl _ _ (Classical.byContradiction q69) (Tropic.Step.of_zero Mist.kit q14 true q164) :);
     have q166 := (Tropic.Step.sign_zero _ _ q132 (Mist.Rule.bridge_nn q9 q16 true q145 q165) :); (Tropic.Step.prod_nz Mist.kit q8 q7 q9 (Tropic.Op.divRow Mist.kit q8 q6) q85 q97 q166 :)
   have q169 := Tropic.Step.prod_nz Mist.kit q4 q14 q16 rfl q75 q168
   have q170 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) q15) (Real.log q16)) false (Mist.Rule.log_mul _ _ _ rfl q169)
   have q171 := Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro _ q22 16 _ 75 rfl rfl) q170
   have q174 := fun (q172 : Tropic.Good Mist.kit true true q9) => Tropic.Step.prod_nz Mist.kit q8 q7 q9 (Tropic.Op.divRow Mist.kit q8 q6) q85 q97 (Tropic.Step.sign_zero _ _ q132 q172)
   have q175 := Tropic.Lin.ofGood _ _ true q19 true _ _ q46 (Mist.Rule.bridge_lr q9 q16 false q145 q174)
   have q176 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 16)) q171 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 18))) q175
   have q179 := Tropic.Step.inv_good Mist.kit q6 q7 rfl false false
   have q184 := fun (q178 : Tropic.Good Mist.kit false false q6) => have q180 := (Tropic.Step.of_zero Mist.kit q7 true (Iff.mpr q179 q178) :); have q181 := (Mist.Rule.bridge_nn q8 q6 true q87 (Iff.mp q88 q180) :);
     have q182 := (Tropic.Step.sign_zero _ _ (Iff.mpr q92 (And.left q93)) (Iff.mpr q90 q181) :); (Iff.mp (Iff.refl (¬X.coord x i = 0)) hx (Iff.mp (@And.right _ _ q93) (Iff.mp q95 q182)) :)
   have q187 := fun (q185 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit q8)) => Iff.mp (Iff.refl (¬X.coord x i = 0)) hx (@Iff.mp _ _ (@And.right _ _ q93) (@Iff.mp _ _ q95 q185))
   have q188 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (aff X x i)
   have q189 := @Iff.mp (Tropic.Good Mist.kit true false (World.sup w (aff X x i))) (Tropic.Good Mist.kit true false (Tropic.Op.div Mist.kit q6 q8)) (Mist.Rule.eq_sign _ _ false (sup_aff X w x i)) q188
   have q192 := fun (q177 : Tropic.Good Mist.kit true true (World.sup w (aff X x i))) => have q190 := (@Iff.mp (Tropic.Good Mist.kit true true (World.sup w (aff X x i))) (Tropic.Good Mist.kit true true (Tropic.Op.div Mist.kit q6 q8))
     (Mist.Rule.eq_sign _ _ true (sup_aff X w x i)) q177 :); (Tropic.Step.prod_nz Mist.kit q6 (Tropic.Op.inv Mist.kit q8) (Tropic.Op.div Mist.kit q6 q8) (Tropic.Op.divRow Mist.kit q6 q8) q184 q187 (Tropic.Step.sign_zero _ _ q189 q190) :)
   have q193 := Tropic.Op.leSub Mist.kit (World.sup w (aff X x i)) B
   have q194 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (World.sup w (aff X x i)) B)) q193 hxB
   have q195 := Mist.Rule.bridge_lr (World.sup w (aff X x i)) B false q194 q192
   have q196 := Tropic.Lin.ofGood _ _ true q19 true _ _ (@Tropic.spot_intro _ q22 19 _ 75 rfl rfl) q195
   have q209 := Tropic.Step.prod_sign _ _ _ q5 rfl _ _ (Classical.byContradiction q69) (Classical.byContradiction q72)
   have q215 := Tropic.spot_intro Mist.kit q22 25 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log (Tropic.Op.inv Mist.kit q8))) (Real.log (Tropic.Op.div Mist.kit q6 q8))) 75 rfl rfl
   have q216 := Tropic.Step.prod_nz Mist.kit q6 (Tropic.Op.inv Mist.kit q8) (Tropic.Op.div Mist.kit q6 q8) (Tropic.Op.divRow Mist.kit q6 q8) q184 q187
   have q217 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q6 q8) q216
   have q218 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log (Tropic.Op.inv Mist.kit q8))) (Real.log (Tropic.Op.div Mist.kit q6 q8))) true q217
   have q224 := fun (q222 : Tropic.Good Mist.kit true true q5) => Mist.Rule.bridge_pn q17 q10 false q63 (chord_nonneg X w x y) (@Iff.mpr _ _ q64 q222)
   have q231 := Tropic.Lin.ofGood _ _ true q18 true _ _ (@Tropic.spot_intro _ q22 19 _ 75 rfl rfl) q195
   have q232 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 19))) q231 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 25))) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q215 q218)
   have q233 := Tropic.Lin.ofGood _ _ true q18 true _ _ q46 (Mist.Rule.bridge_lr q9 q16 false q145 q174)
   have q234 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 18))) q233 _ q232
   have q243 := fun (q1 : ¬(X.coord y i ≠ 0 ∧ q2 ≤ q4 * B)) => have q226 := (fun (q103 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q14 q10)) => have q143 := (Tropic.Step.of_zero _ _ true
     (Tropic.Op.maxComp Mist.kit q10 q13 q103) :); have q148 := (fun (q127 : Tropic.Good Mist.kit false false q11) => have q135 := (Iff.mp q133 (Tropic.Step.of_zero _ _ true (Iff.mpr q134 q127)) :);
     have q142 := (Tropic.Step.prod_sign _ _ _ q13 (Tropic.Op.divRow Mist.kit q11 q12) _ _ q135 (Iff.mpr q136 (Classical.byContradiction q141)) :); have q144 := (Tropic.Step.prod_sign Mist.kit q4 q14 q16 (@Eq.refl ℝ q16) false true
     (Classical.byContradiction q69) (Mist.Rule.bridge_nn q14 q13 true q143 q142) :); have q146 := (Tropic.Step.sign_zero _ _ q132 (Mist.Rule.bridge_nn q9 q16 true q145 q144) :); (Tropic.Step.prod_nz Mist.kit q8 q7 q9
     (Tropic.Op.divRow Mist.kit q8 q6) q85 q97 q146 :) :); have q156 := (Tropic.Step.prod_nz Mist.kit q11 q20 q13 (Tropic.Op.divRow Mist.kit q11 q12) q148 q155 :); have q157 := (Mist.Rule.log_mul _ _ _
     (Tropic.Op.divRow Mist.kit q11 q12) q156 :); have q158 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q20)) (Real.log q13)) false q157 :);
     have q159 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro _ q22 33 _ 75 rfl rfl) q158 :); have q160 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q10 q13 q103) :); have q161 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit q15 (Real.log q13)) true q160 :); have q162 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 33)) q159 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 35)))
     (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q111 q161) :); have q163 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 10))) (@Tropic.Lin.ofGood _ q22 _ q19 _ _ _
     (@Tropic.spot_intro _ q22 10 _ 75 rfl rfl) q100) _ q162 :); have q205 := (fun (q199 : X.coord y i = 0) => have q200 := (Tropic.Step.of_zero _ _ true (@Iff.mpr _ _ q134 (@Iff.mpr _ _ (@And.right _ _ q139) q199)) :);
     have q201 := (Tropic.Step.prod_sign _ _ _ q13 (Tropic.Op.divRow Mist.kit q11 q12) _ _ (Iff.mp q133 q200) (Iff.mpr q136 (Classical.byContradiction q141)) :); have q202 := (Tropic.Step.prod_sign Mist.kit q4 q14 q16
     (@Eq.refl ℝ q16) false true (Classical.byContradiction q69) (Mist.Rule.bridge_nn q14 q13 true q143 q201) :); have q203 := (Tropic.Step.sign_zero _ _ q132 (Mist.Rule.bridge_nn q9 q16 true q145 q202) :);
     (Tropic.Step.prod_nz Mist.kit q8 q7 q9 (Tropic.Op.divRow Mist.kit q8 q6) q85 q97 q203 :) :); have q208 := (fun (q198 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q5)) => have q206 := (@Iff.mpr _
     (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q5)) (Tropic.Op.leSub Mist.kit q2 q5) q198 :); have q207 := (And.intro (Iff.mpr (Iff.refl (¬X.coord y i = 0)) q205) q206 :); (q1 q207 :) :); have q211 := (fun
     (q197 : Tropic.Good Mist.kit false false q21) => have q210 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q21) (Mist.Rule.eq_sign _ _ true (sup_aff X w y i))
     (Tropic.Step.of_zero Mist.kit q21 true q197) :); (Mist.Rule.bridge_pn q2 q5 false q208 q209 q210 :) :); have q212 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q12 q11) q211 :); have q213 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q12) (Real.log (Tropic.Op.inv Mist.kit q11))) (Real.log q21)) false q212 :); have q214 := (Tropic.Lin.ofGood _ _ _ q19 _ _ _ (@Tropic.spot_intro _ q22 38 _ 75 rfl rfl) q213 :);
     have q219 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 38)) q214 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 25))) (Tropic.Lin.ofGood _ _ _ q19 _ _ _ q215 q218) :); have q220 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 19))) q196 _ q219 :); have q221 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q126 _ q163) _ (Tropic.Lin.plus _ _ _ _ _ q176 _ q220) :);
     (Tropic.Lin.finish Mist.kit q22 true q19 true (Tropic.Pack.spot (Nat.pow 75 27)) (Tropic.spot_intro Mist.kit q22 27 q19 75 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 0)) (Tropic.Pack.spot (Nat.pow 75 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 3)) (Tropic.Pack.spot (Nat.pow 75 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 75 27)) (Tropic.Pack.spot (Nat.pow 75 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 5)) (Tropic.Pack.spot (Nat.pow 75 6)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 8)) (Tropic.Pack.spot (Nat.pow 75 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 9))))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 10)) (Tropic.Pack.spot (Nat.pow 75 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 9)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 29)) (Tropic.Pack.spot (Nat.pow 75 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 31))
     (Tropic.Pack.spot (Nat.pow 75 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 32)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 33)) (Tropic.Pack.spot (Nat.pow 75 34)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 35)) (Tropic.Pack.spot (Nat.pow 75 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 14))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 0)) (Tropic.Pack.spot (Nat.pow 75 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 15)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 16)) (Tropic.Pack.spot (Nat.pow 75 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 75 18)) (Tropic.Pack.spot (Nat.pow 75 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 19)) (Tropic.Pack.spot (Nat.pow 75 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 36)) (Tropic.Pack.spot (Nat.pow 75 31))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 30)) (Tropic.Pack.spot (Nat.pow 75 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 37))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 38)) (Tropic.Pack.spot (Nat.pow 75 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 37))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 75 28)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 39))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 23)) (Tropic.Pack.spot (Nat.pow 75 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 7)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 6)) (Tropic.Pack.spot (Nat.pow 75 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 24))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 25)) (Tropic.Pack.spot (Nat.pow 75 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 24)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 20)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 75 26))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 10))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 33))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 35)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 18)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 75 19))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 38)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 25))))))) q221 0 (@Tropic.checked _ q22 _ 75 rfl rfl)
     (Mist.Rule.bridge_s q2 q5 false q208 q224) :) :); have q227 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q226) :); have q228 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q15 (Real.log q10)) true q227 :);
     have q229 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro _ q22 12 _ 75 rfl rfl) q228 :); have q230 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 12))) q229 (Tropic.Pack.spot (Nat.pow 75 16))
     (@Tropic.Lin.ofGood _ q22 _ q18 _ _ _ (@Tropic.spot_intro _ q22 16 _ 75 rfl rfl) q170) :); have q235 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q59 _ q102) _ (Tropic.Lin.plus _ _ _ _ _ q230 _ q234) :);
     have q237 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q226) :); have q241 := (fun (q236 : Tropic.Good Mist.kit true true q10) => have q238 := (Tropic.Step.prod_sign Mist.kit q4 q14 q16 (@Eq.refl ℝ q16) false true
     (Classical.byContradiction q69) (Mist.Rule.bridge_nn q14 q10 true q237 q236) :); have q239 := (Tropic.Step.sign_zero _ _ q132 (Mist.Rule.bridge_nn q9 q16 true q145 q238) :); (Tropic.Step.prod_nz Mist.kit q8 q7 q9
     (Tropic.Op.divRow Mist.kit q8 q6) q85 q97 q239 :) :); (Tropic.Lin.finish Mist.kit q22 true q18 true (Tropic.Pack.spot (Nat.pow 75 22)) (@Tropic.spot_intro _ _ 22 _ 75 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 0)) (Tropic.Pack.spot
                                                              (Nat.pow 75 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 3)) (Tropic.Pack.spot (Nat.pow 75 4)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 5)) (Tropic.Pack.spot (Nat.pow 75 6)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 8)) (Tropic.Pack.spot (Nat.pow 75 5)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 10))
                                                              (Tropic.Pack.spot (Nat.pow 75 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 12)) (Tropic.Pack.spot
                                                              (Nat.pow 75 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 0))
                                                              (Tropic.Pack.spot (Nat.pow 75 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 15)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                              (Nat.pow 75 16)) (Tropic.Pack.spot (Nat.pow 75 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 15)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 18)) (Tropic.Pack.spot (Nat.pow 75 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11))))
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 19)) (Tropic.Pack.spot (Nat.pow 75 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 20)))))
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 21)) (Tropic.Pack.spot (Nat.pow 75 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 75 7))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 22)) (Tropic.Pack.spot (Nat.pow 75 13))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 75 21))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 23)) (Tropic.Pack.spot
                                                              (Nat.pow 75 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 6)) (Tropic.Pack.spot
                                                              (Nat.pow 75 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 24)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 25))
                                                              (Tropic.Pack.spot (Nat.pow 75 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 24)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 20)) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 75 26)))))))) (Tropic.Pack.spot (Nat.pow 75 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 3))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 75 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 12))) (Tropic.Pack.spot (Nat.pow 75 16)))
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 18))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 19))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 75 25))))))) q235 0 (@Tropic.checked _ q22 _ 75 rfl rfl) (Mist.Rule.bridge_s q17 q10 false q63 q241) :)
   exact Classical.byContradiction q243)

lemma sup_aff_eq_of_chord [Mist.Ultra w.v]
    (h : X.chord w x y < (w.sup (X.aff x i))⁻¹) :
    w.sup (X.aff y i) = w.sup (X.aff x i) := by
  have h' := X.coord_le_chord w y x i
  rw [X.chord_comm] at h'
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := World.sup w (aff X y i)
   let q3 := World.sup w (aff X x i)
   let q4 := size X w x
   let q5 : ℝ := Tropic.Op.inv Mist.kit q4
   let q6 := DFunLike.coe (World.v w) (X.coord x i)
   let q7 : ℝ := Tropic.Op.div Mist.kit q6 q4
   let q8 := chord X w x y
   let q9 := DFunLike.coe (World.v w) (X.coord y i)
   let q10 := size X w y
   let q11 : ℝ := Tropic.Op.div Mist.kit q9 q10
   let q12 : ℝ := Tropic.Op.sup Mist.kit q8 q11
   let q13 := Real.log q12
   have q14 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q15 := World.loss w 2
   let q16 : ℝ := Tropic.Op.mul Mist.kit q15 q12
   let q17 : ℝ := Tropic.Op.inv Mist.kit q3
   let q18 : ℝ := Tropic.Op.sub Mist.kit (Real.log q17) (Real.log q8)
   let q19 : ℝ := Tropic.Op.div Mist.kit q4 q6
   let q20 : ℝ := Tropic.Step.one Mist.kit
   let q21 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
   let q22 : ℝ := Tropic.Op.inv Mist.kit q10
   let q23 : ℝ := Tropic.Op.div Mist.kit q10 q9
   let q24 : ℝ := Tropic.Op.sup Mist.kit q8 q7
   let q25 := Real.log q24
   let q26 : ℝ := Tropic.Op.mul Mist.kit q15 q24
   let q27 : (Tropic.Basis Mist.kit) := { base := 67, env := Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q4)
                                            (Tropic.fork Mist.kit 2 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => Real.log q6) fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q5)))) (Tropic.fork Mist.kit 6
                                            (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q5)) (Real.log q7)) fun h => Real.log q7) (Tropic.fork Mist.kit 7 (fun h =>
                                            Tropic.Op.sub Mist.kit q13 (Real.log q8)) (Tropic.fork Mist.kit 8 (fun h => Real.log q8) fun h => q13)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h =>
                                            Real.log q15) fun h => Tropic.Op.add Mist.kit (Real.log q15) q13) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) q13) (Real.log q16))
                                            (Tropic.fork Mist.kit 13 (fun h => Real.log q16) fun h => Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q16)))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h => Real.log q17)
                                            (Tropic.fork Mist.kit 16 (fun h => Real.log q3) fun h => q18)) (Tropic.fork Mist.kit 18 (fun h => Real.log (Tropic.Op.inv Mist.kit q6)) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.add Mist.kit
                                            (Real.log q4) (Real.log (Tropic.Op.inv Mist.kit q6))) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log (Tropic.Op.inv Mist.kit q6))) (Real.log q19))))))
                                            (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => Real.log q19) fun h => Real.log q20) (Tropic.fork Mist.kit 23 (fun h => q21)
     (Tropic.fork Mist.kit 24 (fun h => Real.log q2) fun h => Real.log q22))) (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 26 (fun h => Real.log q10) (Tropic.fork Mist.kit 27 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit
     (Real.log q9) (Real.log q22))) (Tropic.fork Mist.kit 29 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q22)) (Real.log q11)) (Tropic.fork Mist.kit 30 (fun h => Real.log q11) fun h =>
     Tropic.Op.sub Mist.kit q13 (Real.log q11))))) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 33 (Tropic.fork Mist.kit 32 (fun h => Real.log (Tropic.Op.inv Mist.kit q9)) fun h => Tropic.Op.add Mist.kit (Real.log q10) (Real.log
     (Tropic.Op.inv Mist.kit q9))) (Tropic.fork Mist.kit 34 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log (Tropic.Op.inv Mist.kit q9))) (Real.log q23)) (Tropic.fork Mist.kit 35 (fun h => Real.log q23)
     fun h => Tropic.Op.sub Mist.kit q25 (Real.log q7)))) (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 37 (fun h => q25) (Tropic.fork Mist.kit 38 (fun h => Tropic.Op.add Mist.kit (Real.log q15) q25) fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q15) q25) (Real.log q26))) (Tropic.fork Mist.kit 40 (fun h => Real.log q26) (Tropic.fork Mist.kit 41 (fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q26)) fun h => Tropic.Op.sub Mist.kit q25
     (Real.log q8)))))) }
   have q28 := Tropic.spot_intro Mist.kit q27 3 (Real.log q6) 67 rfl rfl
   have q29 := Tropic.spot_intro Mist.kit q27 0 (Real.log q5) 67 rfl rfl
   have q30 := Tropic.spot_intro Mist.kit q27 4 (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q5)) 67 rfl rfl
   have q31 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q5))
   have q32 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q30 q31)
   have q33 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q27 5 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 6 _ 67 rfl rfl) _ _ q30 (@Tropic.Op.subRow _ _ _)
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 67 rfl rfl) (@Mist.Rule.log_inv _)) _
     (Tropic.Lin.rzPlus _ _ _ q32 _ q33)
   have q35 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 12 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 13 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 11 _ 67 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q36 := Tropic.spot_intro Mist.kit q27 14 (Tropic.Op.sub Mist.kit (Real.log q7) (Real.log q16)) 67 rfl rfl
   have q37 := Tropic.spot_intro Mist.kit q27 13 (Real.log q16) 67 rfl rfl
   have q38 := Tropic.spot_intro Mist.kit q27 6 (Real.log q7) 67 rfl rfl
   have q39 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log q16)
   have q40 := Tropic.Lin.rzPlus _ _ _ q35 _ (Tropic.Lin.radd _ _ _ _ q36 _ _ q37 _ _ q38 q39)
   have q41 := Tropic.spot_intro Mist.kit q27 8 (Real.log q8) 67 rfl rfl
   have q42 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q27 7 _ 67 rfl rfl) _ _ q41 _ _ (Tropic.spot_intro Mist.kit q27 9 q13 67 rfl rfl) (Tropic.Op.subRow Mist.kit q13 (Real.log q8))
   have q43 := Tropic.spot_intro Mist.kit q27 10 (Real.log q15) 67 rfl rfl
   have q44 := Tropic.Lin.radd _ _ _ _ q43 _ _ (Tropic.spot_intro Mist.kit q27 9 q13 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 11 _ 67 rfl rfl) rfl
   have q45 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q42 _ q44) _ q40
   have q46 := Tropic.spot_intro Mist.kit q27 15 (Real.log q17) 67 rfl rfl
   have q47 := Tropic.Op.subRow Mist.kit (Real.log q17) (Real.log q8)
   have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q27 17 q18 67 rfl rfl) _ _ q41 _ _ q46 q47
   have q49 := Tropic.spot_intro Mist.kit q27 2 (Tropic.Step.zero Mist.kit) 67 rfl rfl
   have q50 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q27 18 _ 67 rfl rfl) _ _ q28 _ _ q49 (Mist.Rule.log_inv q6)
   have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q48) _ q50
   have q52 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 15 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 16 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 2 _ 67 rfl rfl)
     (@Mist.Rule.log_inv q3))) _ q51
   have q53 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 1 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 18 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 19 _ 67 rfl rfl) rfl)) _
     (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 20 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 21 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 19 _ 67 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q54 := Tropic.spot_intro Mist.kit q27 22 (Real.log q20) 67 rfl rfl
   have q55 := Mist.Rule.eq_log _ q20 (@World.loss_ultra _ qi1 2)
   have q56 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q43 _ _ q54 q55)
   have q57 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q27 _ _ (@Tropic.spot_intro _ q27 16 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 21 _ 67 rfl rfl) (@Mist.Rule.eq_log q3 q19 (@sup_aff X w x i))) _ q56
   have q58 := Tropic.Lin.rzPlus _ _ _ q52 _ (Tropic.Lin.rzPlus _ _ _ q53 _ q57)
   have q59 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q34 _ q45) _ q58
   have q60 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q61 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q18 _ q59) (Tropic.Pack.spot (Nat.pow 67 2)) (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q49 q60)
   let q64 : ℝ := Tropic.Op.sub Mist.kit q17 q8
   have q66 := fun (q63 : Tropic.Good Mist.kit true true q64) => have q65 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q64) (Tropic.Op.leSub Mist.kit q17 q8) q63 :); (Iff.mp (Tropic.Op.ltNot Mist.kit q8 q17) h q65 :)
   have q67 := Tropic.Step.inv_good Mist.kit q3 q17 rfl true true
   have q69 := Mist.Rule.eq_sign _ q20 false (@World.loss_ultra _ qi1 2)
   have q71 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q8 q15)) (Tropic.Op.leSub Mist.kit q8 q15) (chord_le X w x y)
   have q73 := fun (q70 : ¬Tropic.Good Mist.kit true false q15) => Mist.Rule.bridge_np q8 q15 true q71 q70 (chord_nonneg X w x y)
   have q74 := @Iff.mp (Tropic.Good Mist.kit true false q15) (Tropic.Good Mist.kit true false q20) q69 (Classical.byContradiction q73)
   have q75 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q20 q4)) (Tropic.Op.leSub Mist.kit q20 q4) (one_le_size X w x)
   have q76 := fun (q68 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q20 q4 true q75 q68 q74
   have q77 := Tropic.Step.inv_good Mist.kit q6 (Tropic.Op.inv Mist.kit q6) rfl true true
   have q82 := fun (q62 : Tropic.Good Mist.kit false false q6) => have q78 := (Iff.mpr q77 (Tropic.Step.of_zero Mist.kit q6 true q62) :); have q79 := (Tropic.Step.prod_sign _ _ _ q19 (Tropic.Op.divRow Mist.kit q4 q6) _ _
     (Classical.byContradiction q76) q78 :); have q80 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q19) (Mist.Rule.eq_sign _ _ true (sup_aff X w x i)) q79 :);
     (Mist.Rule.bridge_pn q17 q8 false q66 (chord_nonneg X w x y) (Iff.mpr q67 q80) :)
   have q84 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q4)) (Tropic.Op.leSub Mist.kit q6 q4) (@And.left _ _ (@le_size' X w x i))
   have q85 := Tropic.Step.inv_good Mist.kit q4 q5 rfl true true
   have q91 := fun (q83 : Tropic.Good Mist.kit false false q5) => have q86 := (Iff.mp q85 (Tropic.Step.of_zero Mist.kit q5 true q83) :); have q87 := (Iff.mpr q77 (Mist.Rule.bridge_nn q6 q4 true q84 q86) :);
     have q88 := (Tropic.Step.prod_sign _ _ _ q19 (Tropic.Op.divRow Mist.kit q4 q6) _ _ (Classical.byContradiction q76) q87 :); have q89 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q19)
     (Mist.Rule.eq_sign _ _ true (sup_aff X w x i)) q88 :); (Mist.Rule.bridge_pn q17 q8 false q66 (chord_nonneg X w x y) (Iff.mpr q67 q89) :)
   have q92 := Tropic.Step.prod_nz Mist.kit q6 q5 q7 (Tropic.Op.divRow Mist.kit q6 q4) q82 q91
   have q93 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q6 q4) q92
   have q94 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q5)) (Real.log q7)) true q93
   have q95 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro _ q27 5 _ 67 rfl rfl) q94
   have q97 := Tropic.spot_intro Mist.kit q27 16 (Real.log q3) 67 rfl rfl
   have q98 := Tropic.spot_intro Mist.kit q27 24 (Real.log q2) 67 rfl rfl
   have q99 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
   have q100 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q27 23 q21 67 rfl rfl) _ _ q97 _ _ q98 q99
   have q101 := Tropic.spot_intro Mist.kit q27 25 (Real.log q22) 67 rfl rfl
   have q102 := Tropic.spot_intro Mist.kit q27 26 (Real.log q10) 67 rfl rfl
   have q103 := Tropic.Lin.radd _ _ _ _ q101 _ _ q102 _ _ q49 (Mist.Rule.log_inv q10)
   have q104 := Tropic.Lin.rzPlus _ _ _ q103 _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 27 _ 67 rfl rfl) _ _ q101 _ _ (@Tropic.spot_intro _ q27 28 _ 67 rfl rfl) rfl))
   have q105 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q27 _ _ q43 q25 _ (@Tropic.spot_intro _ q27 37 q25 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 38 _ 67 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _
     (@Tropic.spot_intro _ q27 39 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 40 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 38 _ 67 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q106 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q27 29 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 30 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 28 _ 67 rfl rfl) (@Tropic.Op.subRow _ _ _)
   have q107 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q27 42 _ 67 rfl rfl) _ _ q41 _ _ (Tropic.spot_intro Mist.kit q27 37 q25 67 rfl rfl) (Tropic.Op.subRow Mist.kit q25 (Real.log q8))
   have q108 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q106 _ q107) _ q105
   have q109 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q100 _ q104) _ q108
   have q110 := Tropic.spot_intro Mist.kit q27 41 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q26)) 67 rfl rfl
   have q111 := Tropic.spot_intro Mist.kit q27 40 (Real.log q26) 67 rfl rfl
   have q112 := Tropic.spot_intro Mist.kit q27 30 (Real.log q11) 67 rfl rfl
   have q113 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q26)
   have q114 := Tropic.Lin.radd _ _ _ _ q110 _ _ q111 _ _ q112 q113
   have q115 := Tropic.Lin.radd _ _ _ _ q46 _ _ q97 _ _ q49 (Mist.Rule.log_inv q3)
   have q116 := Tropic.Lin.rzPlus _ _ _ q114 _ (Tropic.Lin.rzNeg _ _ _ q115)
   have q117 := Tropic.Lin.rzPlus _ _ _ q116 _ (@Tropic.Lin.rzPlus _ q27 _ (Tropic.Lin.rzNeg _ _ _ q48) _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 32 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 27 _ 67 rfl rfl) _ _ q49
     (@Mist.Rule.log_inv q9)))
   have q118 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ q102 _ _ (@Tropic.spot_intro _ q27 32 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 33 _ 67 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q27 _ _
     (@Tropic.spot_intro _ q27 34 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 35 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 33 _ 67 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q119 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q27 _ _ q98 _ _ (@Tropic.spot_intro _ q27 35 _ 67 rfl rfl) (@Mist.Rule.eq_log q2 q23 (@sup_aff X w y i))) _ q56
   have q120 := Tropic.Lin.rzPlus _ _ _ q117 _ (Tropic.Lin.rzPlus _ _ _ q118 _ q119)
   have q121 := Tropic.Lin.ofZero _ _ true q21 _ (Tropic.Lin.rzPlus _ _ _ q109 _ q120)
   have q122 := Tropic.Lin.plus _ _ _ _ _ q121 (Tropic.Pack.spot (Nat.pow 67 2)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q49 q60)
   have q124 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord x i)
   have q125 := Tropic.Step.inv_good Mist.kit q4 q5 rfl true false
   have q126 := Tropic.Step.prod_sign Mist.kit q6 q5 q7 (Tropic.Op.divRow Mist.kit q6 q4) false false (And.left q124) (Iff.mpr q125 (Classical.byContradiction q76))
   have q127 := Tropic.Step.inv_good Mist.kit q9 (Tropic.Op.inv Mist.kit q9) rfl true true
   have q128 := Tropic.Step.inv_good Mist.kit q9 (Tropic.Op.inv Mist.kit q9) rfl false false
   have q130 := Tropic.Step.inv_good Mist.kit q10 q22 rfl true false
   have q132 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 q10)) (Tropic.Op.leSub Mist.kit q9 q10) (@And.left _ _ (@le_size' X w y i))
   have q133 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord y i)
   have q135 := fun (q131 : ¬Tropic.Good Mist.kit true false q10) => Mist.Rule.bridge_np q9 q10 true q132 q131 (And.left q133)
   have q139 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q16)) (Tropic.Op.leSub Mist.kit q7 q16) (coord_le_chord X w x y i)
   have q144 := Mist.Rule.eq_sign _ q20 true (@World.loss_ultra _ qi1 2)
   have q145 := @Iff.mp (1 ≤ q10) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q20 q10)) (Tropic.Op.leSub Mist.kit q20 q10) (one_le_size X w y)
   have q146 := Tropic.Step.inv_good Mist.kit q10 q22 rfl true true
   have q153 := fun (q149 : ¬Tropic.Good Mist.kit true false q12) => have q150 := (Tropic.Step.prod_sign _ _ q12 q16 rfl _ true (Classical.byContradiction q73) (Tropic.Step.sign_cover _ _ q149) :);
     have q151 := (Tropic.Step.sign_zero _ _ q126 (Mist.Rule.bridge_nn q7 q16 true q139 q150) :); (Tropic.Step.prod_nz Mist.kit q6 q5 q7 (Tropic.Op.divRow Mist.kit q6 q4) q82 q91 q151 :)
   have q157 := fun (q143 : Tropic.Good Mist.kit false false q22) => have q147 := (Iff.mp q146 (Tropic.Step.of_zero Mist.kit q22 true q143) :); have q148 := (@Iff.mpr (Tropic.Good Mist.kit true true q15)
     (Tropic.Good Mist.kit true true q20) q144 (Mist.Rule.bridge_nn q20 q10 true q145 q147) :); have q154 := (Tropic.Step.prod_sign _ _ _ q16 rfl _ _ q148 (Classical.byContradiction q153) :); have q155 := (Tropic.Step.sign_zero _ _ q126
     (Mist.Rule.bridge_nn q7 q16 true q139 q154) :); (Tropic.Step.prod_nz Mist.kit q6 q5 q7 (Tropic.Op.divRow Mist.kit q6 q4) q82 q91 q155 :)
   have q163 := Tropic.Lin.rzPlus _ _ _ q100 _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ q29 _ _ (@Tropic.spot_intro _ q27 1 _ 67 rfl rfl) _ _ q49 (@Mist.Rule.log_inv q4)))
   have q164 := Tropic.Lin.rzPlus _ _ _ q163 _ (@Tropic.Lin.rzPlus _ q27 _ (Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q30 q31) _ (@Tropic.Lin.rzPlus _ q27 _ (@Tropic.Lin.rzNeg _ q27 _ q33) _ q103))
   have q165 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 27 _ 67 rfl rfl) _ _ q101 _ _ (@Tropic.spot_intro _ q27 28 _ 67 rfl rfl) rfl)) _ q106
   have q166 := Tropic.spot_intro Mist.kit q27 36 (Tropic.Op.sub Mist.kit q25 (Real.log q7)) 67 rfl rfl
   have q167 := Tropic.Lin.radd _ _ _ _ q166 _ _ q38 _ _ (Tropic.spot_intro Mist.kit q27 37 q25 67 rfl rfl) (Tropic.Op.subRow Mist.kit q25 (Real.log q7))
   have q168 := Tropic.Lin.rzPlus _ _ _ q165 _ (Tropic.Lin.rzPlus _ _ _ q167 _ q105)
   have q169 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 34 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 35 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 33 _ 67 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
     (@Tropic.Lin.req _ q27 _ _ q98 _ _ (@Tropic.spot_intro _ q27 35 _ 67 rfl rfl) (@Mist.Rule.eq_log q2 q23 (@sup_aff X w y i)))
   have q170 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ q102 _ _ (@Tropic.spot_intro _ q27 32 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 33 _ 67 rfl rfl) rfl)) _ q169
   have q171 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q27 _ q114 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 32 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 27 _ 67 rfl rfl) _ _ q49 (@Mist.Rule.log_inv q9))) _ q170
   have q172 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.req _ q27 _ _ q97 _ _ (@Tropic.spot_intro _ q27 21 _ 67 rfl rfl) (@Mist.Rule.eq_log q3 q19 (sup_aff X w x i)))) _ q56
   have q173 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 20 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 21 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 19 _ 67 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q172
   have q174 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q27 _ (@Tropic.Lin.rzNeg _ q27 _ q50) _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 1 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 18 _ 67 rfl rfl) _ _
     (@Tropic.spot_intro _ q27 19 _ 67 rfl rfl) rfl)) _ q173
   have q175 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q164 _ q168) _ (Tropic.Lin.rzPlus _ _ _ q171 _ q174)
   have q176 := Tropic.spot_intro Mist.kit q27 5 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q5)) (Real.log q7)) 67 rfl rfl
   have q177 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q5)) (Real.log q7)) false q93
   have q178 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q175) (Tropic.Pack.spot (Nat.pow 67 5)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q176 q177)
   have q181 := fun (q179 : Tropic.Good Mist.kit true true q7) => Tropic.Step.prod_nz Mist.kit q6 q5 q7 (Tropic.Op.divRow Mist.kit q6 q4) q82 q91 (Tropic.Step.sign_zero _ _ q126 q179)
   have q182 := Mist.Rule.bridge_np q24 q7 false (Tropic.Op.maxY Mist.kit q8 q7) q181
   have q190 := fun (q186 : Tropic.Good Mist.kit false false q15) => have q187 := (Tropic.Step.prod_sign _ _ _ q16 rfl _ _ (Tropic.Step.of_zero Mist.kit q15 true q186) (Classical.byContradiction q153) :);
     have q188 := (Tropic.Step.sign_zero _ _ q126 (Mist.Rule.bridge_nn q7 q16 true q139 q187) :); (Tropic.Step.prod_nz Mist.kit q6 q5 q7 (Tropic.Op.divRow Mist.kit q6 q4) q82 q91 q188 :)
   have q193 := fun (q191 : Tropic.Good Mist.kit false false q24) => Mist.Rule.bridge_np q24 q7 false (Tropic.Op.maxY Mist.kit q8 q7) q181 (Tropic.Step.of_zero Mist.kit q24 true q191)
   have q194 := Tropic.Step.prod_nz Mist.kit q15 q24 q26 rfl q190 q193
   have q195 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) q25) (Real.log q26)) false (Mist.Rule.log_mul _ _ _ rfl q194)
   have q196 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro _ q27 39 _ 67 rfl rfl) q195
   have q202 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q26)) (Tropic.Op.leSub Mist.kit q11 q26) h'
   have q206 := Tropic.Step.inv_good Mist.kit q10 q22 rfl false false
   have q213 := fun (q205 : Tropic.Good Mist.kit false false q10) => have q207 := (Tropic.Step.of_zero Mist.kit q22 true (Iff.mpr q206 q205) :); have q208 := (Mist.Rule.bridge_nn q20 q10 true q145 (Iff.mp q146 q207) :);
     have q209 := (@Iff.mpr (Tropic.Good Mist.kit true true q15) (Tropic.Good Mist.kit true true q20) q144 q208 :); have q210 := (Tropic.Step.prod_sign _ _ _ q16 rfl _ _ q209 (Classical.byContradiction q153) :);
     have q211 := (Tropic.Step.sign_zero _ _ q126 (Mist.Rule.bridge_nn q7 q16 true q139 q210) :); (Tropic.Step.prod_nz Mist.kit q6 q5 q7 (Tropic.Op.divRow Mist.kit q6 q4) q82 q91 q211 :)
   have q225 := Tropic.Step.inv_good Mist.kit q4 q5 rfl false false
   have q231 := fun (q224 : Tropic.Good Mist.kit false false q4) => have q226 := (Tropic.Step.of_zero Mist.kit q5 true (Iff.mpr q225 q224) :); have q227 := (Mist.Rule.bridge_nn q6 q4 true q84 (Iff.mp q85 q226) :);
     have q228 := (Tropic.Step.prod_sign _ _ _ q19 (Tropic.Op.divRow Mist.kit q4 q6) _ _ (Classical.byContradiction q76) (Iff.mpr q77 q227) :); have q229 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q19)
     (Mist.Rule.eq_sign _ _ true (sup_aff X w x i)) q228 :); (Mist.Rule.bridge_pn q17 q8 false q66 (chord_nonneg X w x y) (Iff.mpr q67 q229) :)
   have q233 := Tropic.Step.inv_good Mist.kit q6 (Tropic.Op.inv Mist.kit q6) rfl false false
   have q238 := fun (q232 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit q6)) => have q234 := (Tropic.Step.of_zero Mist.kit q6 true (Iff.mp q233 q232) :); have q235 := (Tropic.Step.prod_sign _ _ _ q19
     (Tropic.Op.divRow Mist.kit q4 q6) _ _ (Classical.byContradiction q76) (Iff.mpr q77 q234) :); have q236 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q19) (Mist.Rule.eq_sign _ _ true
     (sup_aff X w x i)) q235 :); (Mist.Rule.bridge_pn q17 q8 false q66 (chord_nonneg X w x y) (Iff.mpr q67 q236) :)
   have q239 := Tropic.Step.prod_nz Mist.kit q4 (Tropic.Op.inv Mist.kit q6) q19 (Tropic.Op.divRow Mist.kit q4 q6) q231 q238
   have q240 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q4 q6) q239
   have q241 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log (Tropic.Op.inv Mist.kit q6))) (Real.log q19)) false q240
   have q242 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro _ q27 20 _ 67 rfl rfl) q241
   have q243 := Tropic.Step.of_zero Mist.kit (Real.log q20) true Real.log_one
   have q244 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 20)) q242 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q54 q243)
   let q248 : ℝ := Tropic.Op.sub Mist.kit q2 q3
   have q252 := fun (q250 : Tropic.Good Mist.kit true true q3) => Mist.Rule.bridge_pn q17 q8 false q66 (chord_nonneg X w x y) (@Iff.mpr _ _ q67 q250)
   have q254 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q27 _ (@Tropic.Lin.rzNeg _ q27 _ q100) _ (@Tropic.Lin.radd _ q27 _ _ q29 _ _ (@Tropic.spot_intro _ q27 1 _ 67 rfl rfl) _ _ q49 (@Mist.Rule.log_inv q4))) _
     (@Tropic.Lin.rzPlus _ q27 _ q32 _ (@Tropic.Lin.rzPlus _ q27 _ q33 _ (@Tropic.Lin.rzNeg _ q27 _ q103)))
   have q255 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 27 _ 67 rfl rfl) _ _ q101 _ _ (@Tropic.spot_intro _ q27 28 _ 67 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q27 _ q106)
   have q256 := Tropic.spot_intro Mist.kit q27 31 (Tropic.Op.sub Mist.kit q13 (Real.log q11)) 67 rfl rfl
   have q257 := Tropic.Lin.radd _ _ _ _ q256 _ _ q112 _ _ (Tropic.spot_intro Mist.kit q27 9 q13 67 rfl rfl) (Tropic.Op.subRow Mist.kit q13 (Real.log q11))
   have q258 := Tropic.Lin.rzPlus _ _ _ q257 _ (Tropic.Lin.rzPlus _ _ _ q44 _ q35)
   have q259 := Tropic.Lin.rzPlus _ _ _ q254 _ (Tropic.Lin.rzPlus _ _ _ q255 _ q258)
   have q260 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q36 _ _ q37 _ _ q38 q39) _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 32 _ 67 rfl rfl) _ _
     (@Tropic.spot_intro _ q27 27 _ 67 rfl rfl) _ _ q49 (@Mist.Rule.log_inv q9)))
   have q261 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q27 _ _ q98 _ _ (@Tropic.spot_intro _ q27 35 _ 67 rfl rfl) (@Mist.Rule.eq_log q2 q23 (@sup_aff X w y i)))
   have q262 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 34 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 35 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 33 _ 67 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q261
   have q263 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q27 _ _ q102 _ _ (@Tropic.spot_intro _ q27 32 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 33 _ 67 rfl rfl) rfl) _ q262
   have q264 := Tropic.Lin.rzPlus _ _ _ q50 _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 1 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 18 _ 67 rfl rfl) _ _
     (@Tropic.spot_intro _ q27 19 _ 67 rfl rfl) rfl))
   have q265 := Tropic.Lin.rzPlus _ _ _ q264 _ (@Tropic.Lin.rzPlus _ q27 _ (@Tropic.Lin.radd _ q27 _ _ (@Tropic.spot_intro _ q27 20 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 21 _ 67 rfl rfl) _ _ (@Tropic.spot_intro _ q27 19 _ 67 rfl rfl)
     (@Tropic.Op.subRow _ _ _)) _ q57)
   have q266 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q260 _ q263) _ q265
   have q267 := Tropic.Lin.ofZero _ _ true q21 _ (Tropic.Lin.rzPlus _ _ _ q259 _ q266)
   have q268 := Tropic.Lin.plus _ _ _ _ _ q267 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 5))) (@Tropic.Lin.ofGood _ q27 _ q21 _ _ _ q176 q94)
   have q269 := Tropic.spot_intro Mist.kit q27 29 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q22)) (Real.log q11)) 67 rfl rfl
   have q278 := fun (q274 : Tropic.Good Mist.kit false false q12) => have q275 := (Tropic.Step.prod_sign _ _ _ q16 rfl _ _ (Classical.byContradiction q73) (Tropic.Step.of_zero Mist.kit q12 true q274) :);
     have q276 := (Tropic.Step.sign_zero _ _ q126 (Mist.Rule.bridge_nn q7 q16 true q139 q275) :); (Tropic.Step.prod_nz Mist.kit q6 q5 q7 (Tropic.Op.divRow Mist.kit q6 q4) q82 q91 q276 :)
   have q279 := Tropic.Step.prod_nz Mist.kit q15 q12 q16 rfl q190 q278
   have q280 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q15) q13) (Real.log q16)) false (Mist.Rule.log_mul _ _ _ rfl q279)
   have q281 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro _ q27 12 _ 67 rfl rfl) q280
   have q282 := Tropic.Lin.ofGood _ _ true q21 true _ _ q36 (Mist.Rule.bridge_lr q7 q16 false q139 q181)
   have q283 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 12)) q281 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 14))) q282
   have q284 := Tropic.spot_intro Mist.kit q27 20 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log (Tropic.Op.inv Mist.kit q6))) (Real.log q19)) 67 rfl rfl
   have q285 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log (Tropic.Op.inv Mist.kit q6))) (Real.log q19)) true q240
   have q286 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 20))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q284 q285) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q54 q243)
   have q287 := Tropic.spot_intro Mist.kit q27 34 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log (Tropic.Op.inv Mist.kit q9))) (Real.log q23)) 67 rfl rfl
   have q299 := Tropic.Step.inv_good Mist.kit q9 (Tropic.Op.inv Mist.kit q9) rfl true false
   have q300 := Tropic.Step.prod_sign _ _ _ q23 (Tropic.Op.divRow Mist.kit q10 q9) _ _ (Classical.byContradiction q135) (Iff.mpr q299 (And.left q133))
   have q312 := fun (q310 : ¬Tropic.Good Mist.kit true false q64) => have q311 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q64) (Tropic.Op.leSub Mist.kit q17 q8) (Tropic.Step.sign_cover _ _ q310) :);
     (Iff.mp (Tropic.Op.ltNot Mist.kit q8 q17) h q311 :)
   have q328 := Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro _ q27 12 _ 67 rfl rfl) q280
   have q329 := Tropic.Lin.ofGood _ _ true q18 true _ _ q36 (Mist.Rule.bridge_lr q7 q16 false q139 q181)
   have q330 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 12)) q328 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 14))) q329
   have q331 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 20))) (@Tropic.Lin.ofGood _ q27 _ q18 _ _ _ q284 q285) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22)))
     (Tropic.Lin.ofGood _ _ _ q18 _ _ _ q54 q243)
   have q340 := fun (q1 : ¬q2 = q3) => have q323 := (fun (q96 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q12 q8)) => have q137 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q8 q11 q96) :); have q142 := (fun
     (q123 : Tropic.Good Mist.kit false false q9) => have q129 := (Iff.mp q127 (Tropic.Step.of_zero _ _ true (Iff.mpr q128 q123)) :); have q136 := (Tropic.Step.prod_sign _ _ _ q11 (Tropic.Op.divRow Mist.kit q9 q10) _ _ q129 (Iff.mpr q130
     (Classical.byContradiction q135)) :); have q138 := (Tropic.Step.prod_sign Mist.kit q15 q12 q16 (@Eq.refl ℝ q16) false true (Classical.byContradiction q73) (Mist.Rule.bridge_nn q12 q11 true q137 q136) :);
     have q140 := (Tropic.Step.sign_zero _ _ q126 (Mist.Rule.bridge_nn q7 q16 true q139 q138) :); (Tropic.Step.prod_nz Mist.kit q6 q5 q7 (Tropic.Op.divRow Mist.kit q6 q4) q82 q91 q140 :) :);
     have q158 := (Tropic.Step.prod_nz Mist.kit q9 q22 q11 (Tropic.Op.divRow Mist.kit q9 q10) q142 q157 :); have q159 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q9 q10) q158 :); have q160 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q22)) (Real.log q11)) true q159 :); have q161 := (Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro _ q27 29 _ 67 rfl rfl) q160 :); have q201 := (fun
     (q197 : Tropic.Good Mist.kit true true q11) => have q198 := (Tropic.Step.prod_sign Mist.kit q15 q12 q16 (@Eq.refl ℝ q16) false true (Classical.byContradiction q73) (Mist.Rule.bridge_nn q12 q11 true q137 q197) :);
     have q199 := (Tropic.Step.sign_zero _ _ q126 (Mist.Rule.bridge_nn q7 q16 true q139 q198) :); (Tropic.Step.prod_nz Mist.kit q6 q5 q7 (Tropic.Op.divRow Mist.kit q6 q4) q82 q91 q199 :) :);
     have q203 := (Tropic.Lin.ofGood _ _ true q21 true _ _ q110 (Mist.Rule.bridge_lr q11 q26 false q202 q201) :); have q204 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 39)) q196 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 41))) q203 :); have q219 := (fun (q214 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit q9)) => have q215 := (Tropic.Step.prod_sign _ _ _ q11 (Tropic.Op.divRow Mist.kit q9 q10) _ _ (@Iff.mp _ _ q127
     (@Tropic.Step.of_zero _ _ _ q214)) (Iff.mpr q130 (Classical.byContradiction q135)) :); have q216 := (Tropic.Step.prod_sign Mist.kit q15 q12 q16 (@Eq.refl ℝ q16) false true (Classical.byContradiction q73)
     (Mist.Rule.bridge_nn q12 q11 true q137 q215) :); have q217 := (Tropic.Step.sign_zero _ _ q126 (Mist.Rule.bridge_nn q7 q16 true q139 q216) :); (Tropic.Step.prod_nz Mist.kit q6 q5 q7 (Tropic.Op.divRow Mist.kit q6 q4) q82 q91 q217 :) :);
     have q220 := (Tropic.Step.prod_nz Mist.kit q10 (Tropic.Op.inv Mist.kit q9) q23 (Tropic.Op.divRow Mist.kit q10 q9) q213 q219 :); have q221 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q10 q9) q220 :);
     have q222 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log (Tropic.Op.inv Mist.kit q9))) (Real.log q23)) true q221 :); have q223 := (Tropic.Lin.ofGood _ _ _ q21 _ _ _
     (@Tropic.spot_intro _ q27 34 _ 67 rfl rfl) q222 :); have q245 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 34))) q223 _ q244 :); have q270 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit (Real.log q9) (Real.log q22)) (Real.log q11)) false q159 :); have q271 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q8 q11 q96) :); have q272 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit q13 (Real.log q11)) true q271 :); have q273 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 29)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q269 q270) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 31)))
     (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q256 q272) :); have q288 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q10) (Real.log (Tropic.Op.inv Mist.kit q9))) (Real.log q23)) false q221 :);
     have q289 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 34)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q287 q288) _ q286 :); have q290 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q268 _ q273) _
     (Tropic.Lin.plus _ _ _ _ _ q283 _ q289) :); have q292 := (fun (q253 : ¬Tropic.Good Mist.kit true true q21) => Tropic.Lin.finish Mist.kit q27 true q21 true (Tropic.Pack.spot (Nat.pow 67 23))
     (Tropic.spot_intro Mist.kit q27 23 q21 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 67 23)) (Tropic.Pack.spot (Nat.pow 67 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 0)) (Tropic.Pack.spot (Nat.pow 67 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 3)) (Tropic.Pack.spot (Nat.pow 67 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 5)) (Tropic.Pack.spot (Nat.pow 67 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 25)) (Tropic.Pack.spot (Nat.pow 67 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 67 27)) (Tropic.Pack.spot (Nat.pow 67 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 28)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 29)) (Tropic.Pack.spot
     (Nat.pow 67 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 28)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 31)) (Tropic.Pack.spot (Nat.pow 67 30))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 10)) (Tropic.Pack.spot (Nat.pow 67 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 11)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 12)) (Tropic.Pack.spot (Nat.pow 67 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 11))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 14)) (Tropic.Pack.spot (Nat.pow 67 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 32))
     (Tropic.Pack.spot (Nat.pow 67 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 26)) (Tropic.Pack.spot (Nat.pow 67 32))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 33)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 34)) (Tropic.Pack.spot (Nat.pow 67 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 33)))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 35)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 67 18)) (Tropic.Pack.spot (Nat.pow 67 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 1)) (Tropic.Pack.spot (Nat.pow 67 18)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 19)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 20)) (Tropic.Pack.spot (Nat.pow 67 21))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 19)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 10)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 22)))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 5)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 29)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 31))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 34)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 20)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22))))))) q290 0 (@Tropic.checked _ q27 _ 67 rfl rfl) q253 :); have q294 := (fun (q249 : ¬Tropic.Good Mist.kit true true q248) => Mist.Rule.bridge_s _ _ false q249 q252
     (Classical.byContradiction q292) :); have q297 := (fun (q247 : Tropic.Good Mist.kit true false q248) => have q295 := (Tropic.Step.sign_zero _ _ q247 (Classical.byContradiction q294) :); have q296 := (@Iff.mpr _
     (Tropic.Good Mist.kit false false q248) (Tropic.Op.eqSub Mist.kit q2 q3) q295 :); (q1 q296 :) :); have q303 := (fun (q298 : Tropic.Good Mist.kit true true q2) => have q301 := (@Iff.mp (Tropic.Good Mist.kit true true q2)
     (Tropic.Good Mist.kit true true q23) (Mist.Rule.eq_sign _ _ true (sup_aff X w y i)) q298 :); (Tropic.Step.prod_nz Mist.kit q10 (Tropic.Op.inv Mist.kit q9) q23 (Tropic.Op.divRow Mist.kit q10 q9) q213 q219
     (Tropic.Step.sign_zero _ _ q300 q301) :) :); have q305 := (fun (q162 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q24 q8)) => have q183 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q8 q7 q162) :);
     have q184 := (Tropic.Lin.ofGood _ _ true q21 true _ _ q166 (Mist.Rule.bridge_lr q24 q7 false q183 q182) :); have q185 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 29))) q161 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 36))) q184 :); have q246 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q178 _ q185) _ (Tropic.Lin.plus _ _ _ _ _ q204 _ q245) :); (Tropic.Lin.finish Mist.kit q27 true q21 false (Tropic.Pack.spot
     (Nat.pow 67 23)) (Tropic.spot_intro Mist.kit q27 23 q21 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 67 23)) (Tropic.Pack.spot (Nat.pow 67 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 24)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 0)) (Tropic.Pack.spot
     (Nat.pow 67 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 3)) (Tropic.Pack.spot (Nat.pow 67 0))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 5)) (Tropic.Pack.spot (Nat.pow 67 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 4))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 25)) (Tropic.Pack.spot (Nat.pow 67 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 67 27)) (Tropic.Pack.spot (Nat.pow 67 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 29)) (Tropic.Pack.spot (Nat.pow 67 30)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 36)) (Tropic.Pack.spot (Nat.pow 67 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 37))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 10)) (Tropic.Pack.spot (Nat.pow 67 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 38)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 67 39)) (Tropic.Pack.spot (Nat.pow 67 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 38))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 67 41)) (Tropic.Pack.spot (Nat.pow 67 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 30)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 32)) (Tropic.Pack.spot (Nat.pow 67 27)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 26)) (Tropic.Pack.spot (Nat.pow 67 32))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 33))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 34)) (Tropic.Pack.spot (Nat.pow 67 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 33)))) (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 67 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 35))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 18)) (Tropic.Pack.spot (Nat.pow 67 3)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 1)) (Tropic.Pack.spot (Nat.pow 67 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 19))))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 20)) (Tropic.Pack.spot (Nat.pow 67 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 19))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 67 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 21))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22))))))))))
     (Tropic.Pack.spot (Nat.pow 67 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 36))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 39))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 41)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 34))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 20)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 22))))))) q246 0 (@Tropic.checked _ q27 _ 67 rfl rfl) (Mist.Rule.bridge_sr q2 q3 false q297 q303) :) :); have q306 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q305) :); have q307 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit q25 (Real.log q8)) true q306 :); have q308 := (Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro _ q27 42 _ 67 rfl rfl) q307 :); have q309 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 29))) q161 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 42))) q308 :); have q314 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q305) :); have q316 := (fun (q313 : Tropic.Good Mist.kit true true q8) =>
     Mist.Rule.bridge_np q24 q7 false (Tropic.Op.maxY Mist.kit q8 q7) q181 (Mist.Rule.bridge_nn q24 q8 true q314 q313) :); have q317 := (Mist.Rule.bridge_l q17 q8 false (Classical.byContradiction q312) q316 :);
     have q318 := (Tropic.Lin.ofGood _ _ true q21 false _ _ (Tropic.spot_intro Mist.kit q27 17 q18 67 rfl rfl) q317 :); have q319 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 34))) q223 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 22))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q54 q243) :); have q320 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 67 17)) q318 _ q319 :); have q321 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q122 _ q309) _ (Tropic.Lin.plus _ _ _ _ _ q204 _ q320) :); (Tropic.Lin.finish Mist.kit q27 true q21 false (Tropic.Pack.spot (Nat.pow 67 23)) (Tropic.spot_intro Mist.kit q27 23 q21 67 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 23)) (Tropic.Pack.spot (Nat.pow 67 16))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 24)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 25)) (Tropic.Pack.spot (Nat.pow 67 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 27)) (Tropic.Pack.spot (Nat.pow 67 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 28))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 29)) (Tropic.Pack.spot (Nat.pow 67 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 28)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 42)) (Tropic.Pack.spot
     (Nat.pow 67 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 37))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 10)) (Tropic.Pack.spot (Nat.pow 67 37))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 38)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 39)) (Tropic.Pack.spot (Nat.pow 67 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 38)))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 41)) (Tropic.Pack.spot (Nat.pow 67 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 30)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 15)) (Tropic.Pack.spot (Nat.pow 67 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 67 17)) (Tropic.Pack.spot (Nat.pow 67 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 32)) (Tropic.Pack.spot (Nat.pow 67 27))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 67 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 26)) (Tropic.Pack.spot (Nat.pow 67 32))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 33))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 34)) (Tropic.Pack.spot (Nat.pow 67 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 33))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 67 24)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 35)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22)))))))))
     (Tropic.Pack.spot (Nat.pow 67 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 42))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 39))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 41)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 17)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 34))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 22))))))) q321 0 (@Tropic.checked _ q27 _ 67 rfl rfl) (Mist.Rule.bridge_sr q2 q3 false q297 q303) :) :); have q324 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q323) :); have q325 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit q13 (Real.log q8)) true q324 :); have q326 := (Tropic.Lin.ofGood _ _ _ q18 _ _ _ (@Tropic.spot_intro _ q27 7 _ 67 rfl rfl) q325 :); have q327 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 67 5))) q95 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 7))) q326 :); have q332 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q61 _ q327) _ (Tropic.Lin.plus _ _ _ _ _ q330 _ q331) :);
     have q334 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q323) :); have q338 := (fun (q333 : Tropic.Good Mist.kit true true q8) => have q335 := (Tropic.Step.prod_sign Mist.kit q15 q12 q16 (@Eq.refl ℝ q16) false true
     (Classical.byContradiction q73) (Mist.Rule.bridge_nn q12 q8 true q334 q333) :); have q336 := (Tropic.Step.sign_zero _ _ q126 (Mist.Rule.bridge_nn q7 q16 true q139 q335) :); (Tropic.Step.prod_nz Mist.kit q6 q5 q7
     (Tropic.Op.divRow Mist.kit q6 q4) q82 q91 q336 :) :); (Tropic.Lin.finish Mist.kit q27 true q18 true (Tropic.Pack.spot (Nat.pow 67 17)) (@Tropic.spot_intro _ _ 17 _ 67 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 0)) (Tropic.Pack.spot (Nat.pow 67 1))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 67 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 3)) (Tropic.Pack.spot (Nat.pow 67 0)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 5)) (Tropic.Pack.spot (Nat.pow 67 6))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 67 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 7)) (Tropic.Pack.spot (Nat.pow 67 8)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 10)) (Tropic.Pack.spot (Nat.pow 67 9))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 67 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 12)) (Tropic.Pack.spot
                                                              (Nat.pow 67 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 11))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 14)) (Tropic.Pack.spot
                                                              (Nat.pow 67 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 67 15)) (Tropic.Pack.spot (Nat.pow 67 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 17)) (Tropic.Pack.spot (Nat.pow 67 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 15)))))
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 18)) (Tropic.Pack.spot (Nat.pow 67 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 2))))))
                                                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 1)) (Tropic.Pack.spot (Nat.pow 67 18))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 67 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 20)) (Tropic.Pack.spot (Nat.pow 67 21))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 67 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 21))))
                                                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 67 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22))))))))) (Tropic.Pack.spot (Nat.pow 67 2)))
                                                              (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                              (Tropic.Pack.spot (Nat.pow 67 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 20)))
                                                              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 67 22)))))) q332 0 (@Tropic.checked _ q27 _ 67 rfl rfl) (Mist.Rule.bridge_s q17 q8 false q66 q338) :)
   exact Classical.byContradiction q340)

variable {X w}

lemma Peak.sup_aff (hx : X.Peak w x i) : w.sup (X.aff x i) = 1 :=
  (X.peak_iff_sup_aff ..).mp hx

lemma Peak.aff_le (hx : X.Peak w x i) (j : X.ι) : w.v (X.aff x i j) ≤ 1 := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe (World.v w) (aff X x i j)
   let q3 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log (Tropic.Step.one Mist.kit))
   let q4 := DFunLike.coe (World.v w) (X.coord x i)
   let q5 := DFunLike.coe (World.v w) (X.coord x j)
   let q6 : ℝ := Tropic.Op.div Mist.kit q5 q4
   have q7 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                              Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log (size X w x)) fun h => Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 8
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 9 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6)) (Tropic.fork Mist.kit 10 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log
     (size X w x))))) }) 3 (Real.log q4) 25 rfl rfl
   have q8 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                              Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log (size X w x)) fun h => Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 8
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 9 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6)) (Tropic.fork Mist.kit 10 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log
     (size X w x))))) }) 4 (Real.log (size X w x)) 25 rfl rfl
   have q9 := Tropic.Lin.req _ _ _ _ q7 _ _ q8 (Mist.Rule.eq_log _ _ (eq hx))
   have q10 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 25 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro _ _ 6 _ 25 rfl rfl) (@Mist.Rule.log_inv q4))
   have q11 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log (Tropic.Step.one Mist.kit))
   have q12 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                               Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log (size X w x)) fun h => Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 8
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 9 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6)) (Tropic.fork Mist.kit 10 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log
     (size X w x))))) }) 0 q3 25 rfl rfl
   have q13 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                               Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log (size X w x)) fun h => Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 8
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 9 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6)) (Tropic.fork Mist.kit 10 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log
     (size X w x))))) }) 1 (Real.log (Tropic.Step.one Mist.kit)) 25 rfl rfl
   have q14 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                               Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log (size X w x)) fun h => Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 8
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 9 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6)) (Tropic.fork Mist.kit 10 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log
     (size X w x))))) }) 2 (Real.log q2) 25 rfl rfl
   have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q12 _ _ q13 _ _ q14 q11)
   have q16 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzPlus _ _ _ q9 _ q10)
   have q17 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                               Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log (size X w x)) fun h => Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 8
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 9 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6)) (Tropic.fork Mist.kit 10 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log
     (size X w x))))) }) 7 (Real.log q5) 25 rfl rfl
   have q18 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                               Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log (size X w x)) fun h => Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 8
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 9 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6)) (Tropic.fork Mist.kit 10 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log
     (size X w x))))) }) 5 (Real.log (Tropic.Op.inv Mist.kit q4)) 25 rfl rfl
   have q19 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                               Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log (size X w x)) fun h => Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 8
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 9 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6)) (Tropic.fork Mist.kit 10 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log
     (size X w x))))) }) 8 (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4))) 25 rfl rfl
   have q20 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4)))
   have q21 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 10 _ 25 rfl rfl) _ _ q19 (@Tropic.Op.subRow _ _ _))
   have q22 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 q20) _ q21
   have q23 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ _ _ _ q14 _ _ (@Tropic.spot_intro _ _ 10 _ 25 rfl rfl) (@Mist.Rule.eq_log q2 q6 (@v_aff X w x i j)))
   have q24 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log (size X w x))
   have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 11 _ 25 rfl rfl) _ _ q8 _ _ q17 q24
   have q26 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q25)
   have q27 := Tropic.Lin.ofZero _ _ true q3 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q26)
   have q28 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q29 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                               Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log (size X w x)) fun h => Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 8
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 9 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6)) (Tropic.fork Mist.kit 10 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log
     (size X w x))))) }) 6 (Tropic.Step.zero Mist.kit) 25 rfl rfl
   have q30 := Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q29 q28)
   let q33 : ℝ := Tropic.Op.sub Mist.kit q2 (Tropic.Step.one Mist.kit)
   have q34 := Tropic.Op.leSub Mist.kit q2 (Tropic.Step.one Mist.kit)
   have q38 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 (size X w x))) (Tropic.Op.leSub Mist.kit q5 (size X w x)) (@And.left _ _ (@le_size' X w x j))
   have q39 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord x j)
   have q41 := fun (q37 : ¬Tropic.Good Mist.kit true false (size X w x)) => Mist.Rule.bridge_np q5 (size X w x) true q38 q37 (And.left q39)
   have q42 := @Iff.mpr (Tropic.Good Mist.kit true false q4) (Tropic.Good Mist.kit true false (size X w x)) (Mist.Rule.eq_sign _ _ false (eq hx)) (Classical.byContradiction q41)
   have q43 := Tropic.Step.inv_good Mist.kit q4 (Tropic.Op.inv Mist.kit q4) rfl true false
   have q49 := Tropic.Step.inv_good Mist.kit q4 (Tropic.Op.inv Mist.kit q4) rfl false false
   have q51 := Tropic.Step.inv_good Mist.kit q4 (Tropic.Op.inv Mist.kit q4) rfl true true
   have q59 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                               Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log (size X w x)) fun h => Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 8
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 9 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6)) (Tropic.fork Mist.kit 10 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log
     (size X w x))))) }) 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6)) 25 rfl rfl
   have q66 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h =>
                                               Real.log q2)) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log (size X w x)) fun h => Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 8
     (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 9 (fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6)) (Tropic.fork Mist.kit 10 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log
     (size X w x))))) }) 11 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (size X w x))) 25 rfl rfl
   have q68 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
   have q74 := fun (q1 : ¬q2 ≤ 1) => have q36 := (fun (q32 : ¬Tropic.Good Mist.kit true false q33) => have q35 := (@Iff.mpr (q2 ≤ 1) (Tropic.Good Mist.kit true true q33) q34 (Tropic.Step.sign_cover _ _ q32) :); (q1 q35 :) :);
     have q47 := (fun (q31 : Tropic.Good Mist.kit false false q5) => have q44 := (Tropic.Step.prod_sign _ _ _ q6 (Tropic.Op.divRow Mist.kit q5 q4) _ _ (Tropic.Step.of_zero Mist.kit q5 true q31) (Iff.mpr q43 q42) :); have q45 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ _ true (v_aff X w x i j)) q44 :); (Mist.Rule.bridge_np q2 (Tropic.Step.one Mist.kit) false (Classical.byContradiction q36)
     (Tropic.Step.pos_one Mist.kit) q45 :) :); have q55 := (fun (q48 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit q4)) => have q50 := (Tropic.Step.of_zero Mist.kit q4 true (Iff.mp q49 q48) :);
     have q52 := (Tropic.Step.prod_sign Mist.kit q5 (Tropic.Op.inv Mist.kit q4) q6 (Tropic.Op.divRow Mist.kit q5 q4) false true (And.left q39) (Iff.mpr q51 q50) :); have q53 := (@Iff.mpr (Tropic.Good Mist.kit true true q2)
     (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ _ true (v_aff X w x i j)) q52 :); (Mist.Rule.bridge_np q2 (Tropic.Step.one Mist.kit) false (Classical.byContradiction q36) (Tropic.Step.pos_one Mist.kit) q53 :) :);
     have q56 := (Tropic.Step.prod_nz Mist.kit q5 (Tropic.Op.inv Mist.kit q4) q6 (Tropic.Op.divRow Mist.kit q5 q4) q47 q55 :); have q57 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q5 q4) q56 :);
     have q58 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6)) false q57 :); have q64 := (fun (q60 : Tropic.Good Mist.kit true true q5) =>
     have q61 := (Tropic.Step.prod_sign _ _ _ q6 (Tropic.Op.divRow Mist.kit q5 q4) _ _ q60 (Iff.mpr q43 q42) :); have q62 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q6) (Mist.Rule.eq_sign _ _ true
     (v_aff X w x i j)) q61 :); (Mist.Rule.bridge_np q2 (Tropic.Step.one Mist.kit) false (Classical.byContradiction q36) (Tropic.Step.pos_one Mist.kit) q62 :) :); have q65 := (Mist.Rule.bridge_lr q5 (size X w x) false q38 q64 :);
     have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q59 q58) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11))) (Tropic.Lin.ofGood _ _ true q3 true _ _ q66 q65) :);
     have q69 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Lin.ofGood _ _ _ q3 _ _ _ q13 q68) _ q67 :); have q71 := (fun (q70 : Tropic.Good Mist.kit true true q33) => q1 (@Iff.mpr _ _ q34 q70) :);
     have q72 := (Mist.Rule.bridge_s q2 (Tropic.Step.one Mist.kit) false q71 (Tropic.Step.pos_one Mist.kit) :);
     (Tropic.Lin.finish Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q3) (Tropic.fork Mist.kit 1 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Real.log q2))
                                      (Tropic.fork Mist.kit 3 (fun h => Real.log q4) (Tropic.fork Mist.kit 4 (fun h => Real.log (size X w x)) fun h => Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6
        (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4)))) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit
        (Tropic.Op.add Mist.kit (Real.log q5) (Real.log (Tropic.Op.inv Mist.kit q4))) (Real.log q6)) (Tropic.fork Mist.kit 10 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (size X w x))))) }) true q3 true
        (Tropic.Pack.spot (Nat.pow 25 0)) (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 25 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 25 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 11)))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q69) 0
        (@Tropic.checked _ _ _ 25 rfl rfl) q72 :)
   exact Classical.byContradiction q74)

lemma Peak.aff_sub_le (hx : X.Peak w x i) (hy : X.Peak w y i) :
    w.sup (X.aff x i - X.aff y i) ≤ X.chord w x y := by
  simpa [hx.sup_aff, hy.sup_aff] using X.aff_sub_le w hx.ne hy.ne

lemma Peak.aff_sub_eq [Mist.Ultra w.v] (hx : X.Peak w x i) (hy : X.Peak w y i) :
    w.sup (X.aff x i - X.aff y i) = X.chord w x y := by
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1
   let q2 := World.sup w (aff X x i - aff X y i)
   let q3 := chord X w x y
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q5 := Mist.Rule.eq_log _ (Tropic.Step.one Mist.kit) (@World.loss_ultra _ qi1 2)
   let q6 := Real.log q2
   let q7 : ℝ := Tropic.Op.sub Mist.kit q6 (Real.log q3)
   let q8 := World.loss w 2
   let q9 : ℝ := Tropic.Op.mul Mist.kit q8 q2
   have q10 := Tropic.spot_intro Mist.kit ({ base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => q6) fun h => Real.log q8))
                                               (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q8) q6) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q6) (Real.log q9))
     (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 3 (Real.log q8) 19 rfl rfl
   have q11 := Tropic.spot_intro Mist.kit ({ base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => q6) fun h => Real.log q8))
                                               (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q8) q6) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q6) (Real.log q9))
     (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 8 (Real.log (Tropic.Step.one Mist.kit)) 19 rfl rfl
   have q12 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q10 _ _ q11 q5)
   have q13 := Tropic.spot_intro Mist.kit ({ base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => q6) fun h => Real.log q8))
                                               (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q8) q6) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q6) (Real.log q9))
     (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 7 (Tropic.Op.sub Mist.kit (Real.log q3)
     (Real.log q9)) 19 rfl rfl
   have q14 := Tropic.spot_intro Mist.kit ({ base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => q6) fun h => Real.log q8))
                                               (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q8) q6) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q6) (Real.log q9))
     (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 6 (Real.log q9) 19 rfl rfl
   have q15 := Tropic.spot_intro Mist.kit ({ base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => q6) fun h => Real.log q8))
                                               (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q8) q6) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q6) (Real.log q9))
     (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 1 (Real.log q3) 19 rfl rfl
   have q16 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q9)
   have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q16) _ q12
   have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 4 _ 19 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q17
   have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 q7 19 rfl rfl) _ _ q15 _ _ (@Tropic.spot_intro _ _ 2 q6 19 rfl rfl) (Tropic.Op.subRow Mist.kit q6 (Real.log q3))
   have q20 := Tropic.Lin.radd _ _ _ _ q10 _ _ (@Tropic.spot_intro _ _ 2 q6 19 rfl rfl) _ _ (@Tropic.spot_intro _ _ 4 _ 19 rfl rfl) rfl
   have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20) _ q18
   let q24 : ℝ := Tropic.Op.sub Mist.kit q2 q3
   have q25 := @Iff.mp _ (Tropic.Good Mist.kit true true q24) (Tropic.Op.leSub Mist.kit q2 q3) (aff_sub_le hx hy)
   have q28 := @World.sup_nonneg w _ (@Finite.of_fintype X.ι X.fin) (aff X x i - aff X y i)
   have q30 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q9)) (Tropic.Op.leSub Mist.kit q3 q9) (chord_le_aff _ w (ne hx) y)
   have q35 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q8)) (Tropic.Op.leSub Mist.kit q3 q8) (chord_le X w x y)
   have q37 := fun (q34 : ¬Tropic.Good Mist.kit true false q8) => Mist.Rule.bridge_np q3 q8 true q35 q34 (chord_nonneg X w x y)
   have q43 := Tropic.spot_intro Mist.kit ({ base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => q6) fun h => Real.log q8))
                                               (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q8) q6) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q6) (Real.log q9))
     (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 5 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
     (Real.log q8) q6) (Real.log q9)) 19 rfl rfl
   have q48 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
   have q55 := fun (q1 : ¬q2 = q3) => have q27 := (fun (q23 : Tropic.Good Mist.kit true false q24) => have q26 := (@Iff.mpr _ (Tropic.Good Mist.kit false false q24) (Tropic.Op.eqSub Mist.kit q2 q3) (Tropic.Step.sign_zero _ _ q23 q25) :);
     (q1 q26 :) :); have q32 := (fun (q22 : Tropic.Good Mist.kit false false q8) => have q29 := (Tropic.Step.prod_sign Mist.kit q8 q2 q9 (@Eq.refl ℝ q9) true false (Tropic.Step.of_zero Mist.kit q8 true q22) q28 :);
     (Mist.Rule.bridge_pn q2 q3 true q27 (Mist.Rule.bridge_nn q3 q9 true q30 q29) q28 :) :); have q40 := (fun (q33 : Tropic.Good Mist.kit false false q2) => have q38 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Classical.byContradiction q37)
     (Tropic.Step.of_zero Mist.kit q2 true q33) :); (Mist.Rule.bridge_pn q2 q3 true q27 (Mist.Rule.bridge_nn q3 q9 true q30 q38) q28 :) :); have q41 := (Tropic.Step.prod_nz Mist.kit q8 q2 q9 rfl q32 q40 :);
     have q42 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q6) (Real.log q9)) false (Mist.Rule.log_mul _ _ _ rfl q41) :); have q44 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q7 _ q21) (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q43 q42) :); have q46 := (fun (q45 : Tropic.Good Mist.kit true true q3) => Mist.Rule.bridge_pn q2 q3 true q27 q45 q28 :);
     have q47 := (Tropic.Lin.ofGood _ _ true q7 true _ _ q13 (Mist.Rule.bridge_lr q3 q9 false q30 q46) :); have q49 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) q47 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 19 8))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q11 q48) :); have q53 := (fun (q50 : Tropic.Good Mist.kit true true q2) => have q51 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Classical.byContradiction q37) q50 :);
     (Mist.Rule.bridge_pn q2 q3 true q27 (Mist.Rule.bridge_nn q3 q9 true q30 q51) q28 :) :);
     (Tropic.Lin.finish Mist.kit ({ base := 19, env := Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q7) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => q6) fun h => Real.log q8))
                                      (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q8) q6) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q8) q6) (Real.log q9))
        (Tropic.fork Mist.kit 6 (fun h => Real.log q9) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) true q7 false (Tropic.Pack.spot (Nat.pow 19 0))
        (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 5)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 19 7)) (Tropic.Pack.spot (Nat.pow 19 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 19 8)))))))) (Tropic.Pack.spot (Nat.pow 19 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Lin.plus _ _ _ _ _ q44 _ q49) 0
        (@Tropic.checked _ _ _ 19 rfl rfl) (Mist.Rule.bridge_sr q2 q3 false q27 q53) :)
   exact Classical.byContradiction q55)

lemma Peak.aff_bound_of_chord (hx : X.Peak w x i)
    (h : X.chord w x y < (w.loss 2)⁻¹) :
    X.coord y i ≠ 0 ∧ w.sup (X.aff y i) ≤ w.loss 2 := by
  simpa using X.aff_bound_of_chord w hx.ne hx.sup_aff.le (y := y) (by simpa)

lemma Peak.aff_sub_le_of_chord (hx : X.Peak w x i)
    (h : X.chord w x y < (w.loss 2)⁻¹) :
    w.sup (X.aff x i - X.aff y i) ≤ w.loss 2 * X.chord w x y := by
  obtain ⟨hy, hy'⟩ := hx.aff_bound_of_chord h
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := World.sup w (aff X x i - aff X y i)
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q4 := World.loss w 2
   let q5 := chord X w x y
   let q6 : ℝ := Tropic.Op.mul Mist.kit q4 q5
   let q7 := Real.log q6
   let q8 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) q7
   let q9 := World.sup w (aff X x i)
   let q10 : ℝ := Tropic.Op.mul Mist.kit q5 q9
   let q11 := Real.log q10
   let q12 := World.sup w (aff X y i)
   let q13 : ℝ := Tropic.Op.mul Mist.kit q10 q12
   have q14 := Tropic.spot_intro Mist.kit ({ base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                               (fun h => q7) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)))))
                                               (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) fun h => q11)
     (Tropic.fork Mist.kit 11 (fun h => Real.log q12) fun h => Tropic.Op.add Mist.kit q11 (Real.log q12))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12))
     (Real.log q13)) fun h => Real.log q13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) (Tropic.fork Mist.kit 16 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit
     (Real.log q12) (Real.log q4))))) }) 0 (Real.log q4) 37 rfl rfl
   have q15 := Tropic.spot_intro Mist.kit ({ base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                               (fun h => q7) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)))))
                                               (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) fun h => q11)
     (Tropic.fork Mist.kit 11 (fun h => Real.log q12) fun h => Tropic.Op.add Mist.kit q11 (Real.log q12))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12))
     (Real.log q13)) fun h => Real.log q13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) (Tropic.fork Mist.kit 16 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit
     (Real.log q12) (Real.log q4))))) }) 1 (Real.log q5) 37 rfl rfl
   have q16 := Tropic.spot_intro Mist.kit ({ base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                               (fun h => q7) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)))))
                                               (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) fun h => q11)
     (Tropic.fork Mist.kit 11 (fun h => Real.log q12) fun h => Tropic.Op.add Mist.kit q11 (Real.log q12))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12))
     (Real.log q13)) fun h => Real.log q13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) (Tropic.fork Mist.kit 16 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit
     (Real.log q12) (Real.log q4))))) }) 2 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) 37 rfl rfl
   have q17 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5))
   have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q17)
   have q19 := Tropic.spot_intro Mist.kit ({ base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                               (fun h => q7) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)))))
                                               (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) fun h => q11)
     (Tropic.fork Mist.kit 11 (fun h => Real.log q12) fun h => Tropic.Op.add Mist.kit q11 (Real.log q12))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12))
     (Real.log q13)) fun h => Real.log q13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) (Tropic.fork Mist.kit 16 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit
     (Real.log q12) (Real.log q4))))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7) 37 rfl rfl
   have q20 := Tropic.spot_intro Mist.kit ({ base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                               (fun h => q7) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)))))
                                               (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) fun h => q11)
     (Tropic.fork Mist.kit 11 (fun h => Real.log q12) fun h => Tropic.Op.add Mist.kit q11 (Real.log q12))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12))
     (Real.log q13)) fun h => Real.log q13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) (Tropic.fork Mist.kit 16 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit
     (Real.log q12) (Real.log q4))))) }) 4 q7 37 rfl rfl
   have q21 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7
   have q22 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q16 q21)
   have q23 := Tropic.Lin.radd _ _ _ _ q15 _ _ (@Tropic.spot_intro _ _ 7 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ _ 8 _ 37 rfl rfl) rfl
   have q24 := Tropic.spot_intro Mist.kit ({ base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                               (fun h => q7) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)))))
                                               (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) fun h => q11)
     (Tropic.fork Mist.kit 11 (fun h => Real.log q12) fun h => Tropic.Op.add Mist.kit q11 (Real.log q12))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12))
     (Real.log q13)) fun h => Real.log q13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) (Tropic.fork Mist.kit 16 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit
     (Real.log q12) (Real.log q4))))) }) 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) 37 rfl rfl
   have q25 := Tropic.spot_intro Mist.kit ({ base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                               (fun h => q7) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)))))
                                               (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) fun h => q11)
     (Tropic.fork Mist.kit 11 (fun h => Real.log q12) fun h => Tropic.Op.add Mist.kit q11 (Real.log q12))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12))
     (Real.log q13)) fun h => Real.log q13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) (Tropic.fork Mist.kit 16 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit
     (Real.log q12) (Real.log q4))))) }) 10 q11 37 rfl rfl
   have q26 := Tropic.spot_intro Mist.kit ({ base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                               (fun h => q7) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)))))
                                               (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) fun h => q11)
     (Tropic.fork Mist.kit 11 (fun h => Real.log q12) fun h => Tropic.Op.add Mist.kit q11 (Real.log q12))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12))
     (Real.log q13)) fun h => Real.log q13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) (Tropic.fork Mist.kit 16 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit
     (Real.log q12) (Real.log q4))))) }) 8 (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) 37 rfl rfl
   have q27 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11
   have q28 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q24 _ _ q25 _ _ q26 q27)
   have q29 := Tropic.spot_intro Mist.kit ({ base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                               (fun h => q7) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)))))
                                               (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) fun h => q11)
     (Tropic.fork Mist.kit 11 (fun h => Real.log q12) fun h => Tropic.Op.add Mist.kit q11 (Real.log q12))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12))
     (Real.log q13)) fun h => Real.log q13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) (Tropic.fork Mist.kit 16 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit
     (Real.log q12) (Real.log q4))))) }) 5 q8 37 rfl rfl
   have q30 := Tropic.spot_intro Mist.kit ({ base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                               (fun h => q7) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)))))
                                               (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) fun h => q11)
     (Tropic.fork Mist.kit 11 (fun h => Real.log q12) fun h => Tropic.Op.add Mist.kit q11 (Real.log q12))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12))
     (Real.log q13)) fun h => Real.log q13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) (Tropic.fork Mist.kit 16 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit
     (Real.log q12) (Real.log q4))))) }) 6 (Real.log q2) 37 rfl rfl
   have q31 := Tropic.Lin.radd _ _ _ _ q29 _ _ q20 _ _ q30 (Tropic.Op.subRow Mist.kit (Real.log q2) q7)
   have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q31) _ (Tropic.Lin.rzPlus _ _ _ q23 _ q28)
   have q33 := Tropic.Lin.radd _ _ _ _ q25 _ _ (@Tropic.spot_intro _ _ 11 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ _ 12 _ 37 rfl rfl) rfl
   have q34 := Tropic.spot_intro Mist.kit ({ base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                               (fun h => q7) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)))))
                                               (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) fun h => q11)
     (Tropic.fork Mist.kit 11 (fun h => Real.log q12) fun h => Tropic.Op.add Mist.kit q11 (Real.log q12))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12))
     (Real.log q13)) fun h => Real.log q13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) (Tropic.fork Mist.kit 16 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit
     (Real.log q12) (Real.log q4))))) }) 13 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12)) (Real.log q13)) 37 rfl rfl
   have q35 := Tropic.spot_intro Mist.kit ({ base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                               (fun h => q7) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)))))
                                               (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) fun h => q11)
     (Tropic.fork Mist.kit 11 (fun h => Real.log q12) fun h => Tropic.Op.add Mist.kit q11 (Real.log q12))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12))
     (Real.log q13)) fun h => Real.log q13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) (Tropic.fork Mist.kit 16 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit
     (Real.log q12) (Real.log q4))))) }) 14 (Real.log q13) 37 rfl rfl
   have q36 := Tropic.spot_intro Mist.kit ({ base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                               (fun h => q7) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)))))
                                               (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) fun h => q11)
     (Tropic.fork Mist.kit 11 (fun h => Real.log q12) fun h => Tropic.Op.add Mist.kit q11 (Real.log q12))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12))
     (Real.log q13)) fun h => Real.log q13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) (Tropic.fork Mist.kit 16 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit
     (Real.log q12) (Real.log q4))))) }) 12 (Tropic.Op.add Mist.kit q11 (Real.log q12)) 37 rfl rfl
   have q37 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12)) (Real.log q13)
   have q38 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q34 _ _ q35 _ _ q36 q37)
   have q39 := Mist.Rule.eq_log _ (Tropic.Step.one Mist.kit) (sup_aff hx)
   have q40 := Tropic.spot_intro Mist.kit ({ base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                               (fun h => q7) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)))))
                                               (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) fun h => q11)
     (Tropic.fork Mist.kit 11 (fun h => Real.log q12) fun h => Tropic.Op.add Mist.kit q11 (Real.log q12))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12))
     (Real.log q13)) fun h => Real.log q13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) (Tropic.fork Mist.kit 16 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit
     (Real.log q12) (Real.log q4))))) }) 7 (Real.log q9) 37 rfl rfl
   have q41 := Tropic.spot_intro Mist.kit ({ base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                               (fun h => q7) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)))))
                                               (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) fun h => q11)
     (Tropic.fork Mist.kit 11 (fun h => Real.log q12) fun h => Tropic.Op.add Mist.kit q11 (Real.log q12))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12))
     (Real.log q13)) fun h => Real.log q13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) (Tropic.fork Mist.kit 16 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit
     (Real.log q12) (Real.log q4))))) }) 16 (Real.log (Tropic.Step.one Mist.kit)) 37 rfl rfl
   have q42 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q40 _ _ q41 q39)
   have q43 := Tropic.Op.subRow Mist.kit (Real.log q12) (Real.log q4)
   have q44 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 17 _ 37 rfl rfl) _ _ q14 _ _ (@Tropic.spot_intro _ _ 11 _ 37 rfl rfl) q43
   have q45 := Tropic.spot_intro Mist.kit ({ base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h =>
                                               Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                               (fun h => q7) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)))))
                                               (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) fun h => q11)
     (Tropic.fork Mist.kit 11 (fun h => Real.log q12) fun h => Tropic.Op.add Mist.kit q11 (Real.log q12))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12))
     (Real.log q13)) fun h => Real.log q13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) (Tropic.fork Mist.kit 16 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit
     (Real.log q12) (Real.log q4))))) }) 15 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) 37 rfl rfl
   have q46 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q13)
   have q47 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q45 _ _ q35 _ _ q30 q46) _ (Tropic.Lin.rzPlus _ _ _ q42 _ q44)
   have q48 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q33 _ q38) _ q47
   have q49 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q22 _ q32) _ q48
   have q55 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q4)) (Tropic.Op.leSub Mist.kit q5 q4) (chord_le X w x y)
   have q57 := fun (q54 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q5 q4 true q55 q54 (chord_nonneg X w x y)
   have q58 := Tropic.Step.prod_sign Mist.kit q4 q5 q6 (@Eq.refl ℝ q6) false false (Classical.byContradiction q57) (chord_nonneg X w x y)
   let q59 := DFunLike.coe (World.v w) (X.coord x i)
   have q61 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q59 (size X w x))) (Tropic.Op.leSub Mist.kit q59 (size X w x)) (@And.left _ _ (@le_size' X w x i))
   have q62 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord x i)
   have q64 := fun (q60 : ¬Tropic.Good Mist.kit true false (size X w x)) => Mist.Rule.bridge_np q59 (size X w x) true q61 q60 (And.left q62)
   let q65 : ℝ := Tropic.Op.div Mist.kit (size X w x) q59
   have q66 := Tropic.Step.inv_good Mist.kit q59 (Tropic.Op.inv Mist.kit q59) rfl true false
   have q67 := Tropic.Step.prod_sign _ _ _ q65 (Tropic.Op.divRow Mist.kit (size X w x) q59) _ _ (Classical.byContradiction q64) (Iff.mpr q66 (And.left q62))
   have q68 := @Iff.mpr (Tropic.Good Mist.kit true false q9) (Tropic.Good Mist.kit true false q65) (Mist.Rule.eq_sign _ _ false (PV.sup_aff X w x i)) q67
   have q69 := Tropic.Step.prod_sign Mist.kit q5 q9 q10 (@Eq.refl ℝ q10) false false (chord_nonneg X w x y) q68
   have q70 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q4)) (Tropic.Op.leSub Mist.kit q12 q4) hy'
   have q73 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q13)) (Tropic.Op.leSub Mist.kit q2 q13) (PV.aff_sub_le _ w (ne hx) hy)
   let q78 := DFunLike.coe (World.v w) (X.coord y i)
   have q80 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q78 (size X w y))) (Tropic.Op.leSub Mist.kit q78 (size X w y)) (@And.left _ _ (@le_size' X w y i))
   have q81 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (X.coord y i)
   have q83 := fun (q79 : ¬Tropic.Good Mist.kit true false (size X w y)) => Mist.Rule.bridge_np q78 (size X w y) true q80 q79 (And.left q81)
   let q84 : ℝ := Tropic.Op.div Mist.kit (size X w y) q78
   have q85 := Tropic.Step.inv_good Mist.kit q78 (Tropic.Op.inv Mist.kit q78) rfl true false
   have q86 := Tropic.Step.prod_sign _ _ _ q84 (Tropic.Op.divRow Mist.kit (size X w y) q78) _ _ (Classical.byContradiction q83) (Iff.mpr q85 (And.left q81))
   have q87 := @Iff.mpr (Tropic.Good Mist.kit true false q12) (Tropic.Good Mist.kit true false q84) (Mist.Rule.eq_sign _ _ false (PV.sup_aff X w y i)) q86
   have q112 := Tropic.spot_intro Mist.kit ({ base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h =>
                                                Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                                (fun h => q7) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)))))
                                                (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) fun h => q11)
     (Tropic.fork Mist.kit 11 (fun h => Real.log q12) fun h => Tropic.Op.add Mist.kit q11 (Real.log q12))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12))
     (Real.log q13)) fun h => Real.log q13) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) (Tropic.fork Mist.kit 16 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit
     (Real.log q12) (Real.log q4))))) }) 17 (Tropic.Op.sub Mist.kit (Real.log q12) (Real.log q4)) 37 rfl rfl
   have q114 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
   have q121 := fun (q1 : ¬q2 ≤ q4 * q5) => have q53 := (fun (q51 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) => have q52 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6))
     (Tropic.Op.leSub Mist.kit q2 q6) q51 :); (q1 q52 :) :); have q75 := (fun (q50 : Tropic.Good Mist.kit false false q4) => have q71 := (Mist.Rule.bridge_nn q12 q4 true q70 (Tropic.Step.of_zero Mist.kit q4 true q50) :);
     have q72 := (Tropic.Step.prod_sign _ _ _ _ rfl false true q69 q71 :); (Mist.Rule.bridge_pn q2 q6 false q53 q58 (Mist.Rule.bridge_nn q2 q13 true q73 q72) :) :); have q89 := (fun (q76 : Tropic.Good Mist.kit false false q5) =>
     have q77 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Tropic.Step.of_zero Mist.kit q5 true q76) q68 :); have q88 := (Mist.Rule.bridge_nn q2 q13 true q73 (Tropic.Step.prod_sign _ _ _ _ rfl true _ q77 q87) :);
     (Mist.Rule.bridge_pn q2 q6 false q53 q58 q88 :) :); have q90 := (Tropic.Step.prod_nz Mist.kit q4 q5 q6 rfl q75 q89 :); have q91 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
     (Real.log q5)) q7) true (Mist.Rule.log_mul _ _ _ rfl q90) :); have q95 := (fun (q92 : Tropic.Good Mist.kit false false q9) => have q93 := (Tropic.Step.prod_sign Mist.kit q5 q9 q10 (@Eq.refl ℝ q10) false true (chord_nonneg X w x y)
     (Tropic.Step.of_zero Mist.kit q9 true q92) :); have q94 := (Mist.Rule.bridge_nn q2 q13 true q73 (Tropic.Step.prod_sign _ _ _ _ rfl true _ q93 q87) :); (Mist.Rule.bridge_pn q2 q6 false q53 q58 q94 :) :);
     have q96 := (Tropic.Step.prod_nz Mist.kit q5 q9 q10 rfl q89 q95 :); have q97 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) false (Mist.Rule.log_mul _ _ _ rfl q96) :);
     have q98 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q19 q91) (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q24 q97) :);
     have q99 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q49) _ q98 :); have q103 := (fun (q100 : Tropic.Good Mist.kit false false q12) => have q101 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q69
     (Tropic.Step.of_zero Mist.kit q12 true q100) :); (Mist.Rule.bridge_pn q2 q6 false q53 q58 (Mist.Rule.bridge_nn q2 q13 true q73 q101) :) :); have q104 := (Tropic.Step.prod_nz Mist.kit q10 q12 q13 (@Eq.refl ℝ q13) q96 q103 :);
     have q105 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12)) (Real.log q13)) false (Mist.Rule.log_mul _ _ _ rfl q104) :); have q106 := (Mist.Rule.bridge_lr q2 q13 false q73
     (Mist.Rule.bridge_pn q2 q6 false q53 q58) :); have q107 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q34 q105) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))
     (Tropic.Lin.ofGood _ _ true q8 true _ _ q45 q106) :); have q111 := (fun (q108 : Tropic.Good Mist.kit true true q12) => have q109 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q69 q108 :); (Mist.Rule.bridge_pn q2 q6 false q53 q58
     (Mist.Rule.bridge_nn q2 q13 true q73 q109) :) :); have q113 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q112 (Mist.Rule.bridge_lr q12 q4 false q70 q111) :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 37 16))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q41 q114) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17))) q113 :); have q116 := (Tropic.Lin.plus _ _ _ _ _ q99 _ (Tropic.Lin.plus _ _ _ _ _ q107 _ q115) :); have q119 := (fun
     (q117 : Tropic.Good Mist.kit true true q6) => Tropic.Step.prod_nz Mist.kit q4 q5 q6 rfl q75 q89 (Tropic.Step.sign_zero _ _ q58 q117) :);
     (Tropic.Lin.finish Mist.kit ({ base := 37, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log q5) (Tropic.fork Mist.kit 2 (fun h =>
                                      Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log q5)) q7)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h =>
                                      q7) fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9))))) (Tropic.fork Mist.kit 12
        (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q9)) q11) fun h => q11) (Tropic.fork Mist.kit 11 (fun h => Real.log q12) fun h =>
        Tropic.Op.add Mist.kit q11 (Real.log q12))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q12)) (Real.log q13)) fun h => Real.log q13)
        (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q13)) (Tropic.fork Mist.kit 16 (fun h => Real.log (Tropic.Step.one Mist.kit)) fun h => Tropic.Op.sub Mist.kit (Real.log q12)
        (Real.log q4))))) }) true q8 true (Tropic.Pack.spot (Nat.pow 37 5)) (@Tropic.spot_intro _ _ 5 _ 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 3))
        (Tropic.Pack.spot (Nat.pow 37 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.spot (Nat.pow 37 4)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 1)) (Tropic.Pack.spot (Nat.pow 37 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))))
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15))
        (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 6)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 37 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 17)) (Tropic.Pack.spot (Nat.pow 37 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))))))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.spot (Nat.pow 37 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 37 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 17)))))) q116 0 (@Tropic.checked _ _ _ 37 rfl rfl) (Mist.Rule.bridge_s q2 q6 false q53 q119) :)
   exact Classical.byContradiction q121)

end SAV.PV
