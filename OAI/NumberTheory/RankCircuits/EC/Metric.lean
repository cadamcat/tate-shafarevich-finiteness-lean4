-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.RankCircuits.EC.MetricAt

/-!
# Metric estimates

Slack factor `Geo.slack w` is one at good finite places, at most
`max 2 Cgeo` elsewhere. `mist` automates `delta`/`rho` comparison with slack.
For a good place give `E.slack_good` to `mist`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Geo

variable (E : Geo) (w : World)

lemma quad : Quadratic (E.logN w) := E.quadratic w

@[simp] lemma logN_zero : E.logN w 0 = 0 := (E.quad w).zero
@[simp] lemma logN_neg (P) : E.logN w (-P) = E.logN w P := (E.quad w).neg P

lemma logN_nsmul (n : ℕ) (P) : E.logN w (n • P) = n^2 * E.logN w P := (E.quad w).nsmul ..
lemma logN_tors {P} (hp : IsOfFinAddOrder P) : E.logN w P = 0 := (E.quad w).tors hp
lemma logN_add_tors (P) {Q} (hq : IsOfFinAddOrder Q) : E.logN w (P+Q) = E.logN w P :=
  (E.quad w).add_tors P hq

lemma delta_nonneg (P) : 0 ≤ E.delta w P := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := E.delta w (DFunLike.coe pr z)
   let q5 := Real.exp (E.logN w (DFunLike.coe pr z))
   have q7 := fun (q4 : Tropic.Good Mist.kit false false q5) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q5 true q4)
   have q10 := fun (q8 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.exp_pos _ (Tropic.Step.sign_cover _ _ q8)
   have q12 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Theta.sigma E.T z)
   have q13 := @Iff.mp (Tropic.Good Mist.kit true false (DFunLike.coe (World.v w) (Theta.sigma E.T z))) (Tropic.Good Mist.kit true false (Tropic.Op.mul Mist.kit q2 q5)) (Mist.Rule.eq_sign _ _ false (metric E w z)) (And.left q12)
   have q17 := fun (q1 : ¬0 ≤ q2) => have q11 := (Tropic.Step.prod_sign Mist.kit q2 q5 (Tropic.Op.mul Mist.kit q2 q5) (@Eq.refl ℝ (Tropic.Op.mul Mist.kit q2 q5)) true false (Tropic.Step.sign_cover Mist.kit q2 q1)
     (Classical.byContradiction q10) :); have q15 := (fun (q3 : ¬Tropic.Good Mist.kit false false q2) => Tropic.Step.prod_nz Mist.kit q2 q5 (Tropic.Op.mul Mist.kit q2 q5) (@Eq.refl ℝ (Tropic.Op.mul Mist.kit q2 q5)) q3 q7
     (Tropic.Step.sign_zero _ _ q13 q11) :); have q16 := (Tropic.Step.of_zero Mist.kit q2 false (Classical.byContradiction q15) :); (q1 q16 :)
   exact Classical.byContradiction q17)

@[simp] lemma delta_eq_zero (P) : E.delta w P = 0 ↔ P = 0 := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := E.delta w (DFunLike.coe pr z)
   let q9 := Real.exp (E.logN w (DFunLike.coe pr z))
   have q11 := fun (q8 : Tropic.Good Mist.kit false false q9) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q9 true q8)
   let q12 := DFunLike.coe (World.v w) (Theta.sigma E.T z)
   let q14 := Tropic.Op.mul Mist.kit q2 q9
   have q16 := @Iff.mp (Tropic.Good Mist.kit true false q12) (Tropic.Good Mist.kit true false q14) (Mist.Rule.eq_sign _ _ false (metric E w z)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q29 := fun (q1 : ¬(q2 = 0 ↔ DFunLike.coe pr z = 0)) => have q18 := (fun (q5 : DFunLike.coe pr z = 0) => have q7 := (fun (q6 : Tropic.Good Mist.kit false false q2) => q1 (Tropic.Op.iffPos (q2 = 0) _ q6 q5) :);
     have q13 := (Tropic.Step.of_zero Mist.kit q12 true (@Iff.mpr _ _ (@And.right _ _ (@Mist.Abs.basic _ _ _ _)) (@Iff.mpr _ _ (Theta.sigma_eq_zero E.T z) q5)) :); have q15 := (@Iff.mp (Tropic.Good Mist.kit true true q12)
     (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ _ true (metric E w z)) q13 :); (Tropic.Step.prod_nz Mist.kit q2 q9 q14 (@Eq.refl ℝ q14) q7 q11 (Tropic.Step.sign_zero _ _ q16 q15) :) :); have q19 := (fun
     (q4 : ¬Tropic.Good Mist.kit false false q2) => q1 (Tropic.Op.iffNeg (q2 = 0) _ q4 q18) :); have q20 := (Tropic.Step.prod_left Mist.kit q2 q9 q14 rfl (Classical.byContradiction q19) :); have q21 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ _ true (metric E w z)) (Tropic.Step.of_zero _ _ true q20) :); have q22 := (Tropic.Step.sign_zero Mist.kit q12 (@And.left _ _
     (@Mist.Abs.basic _ _ _ _)) q21 :); have q23 := (Iff.mp (@And.right _ _ (@Mist.Abs.basic _ _ _ _)) q22 :); have q25 := (fun (q3 : Tropic.Good Mist.kit false false q2) => have q24 := (Tropic.Op.iffPos (q2 = 0) _ q3 (Iff.mp
     (Theta.sigma_eq_zero E.T z) q23) :); (q1 q24 :) :); have q26 := (Tropic.Step.of_zero Mist.kit q12 true (@Iff.mpr _ _ (@And.right _ _ (@Mist.Abs.basic _ _ _ _)) (@Iff.mpr _ _ (Theta.sigma_eq_zero E.T z) (Iff.mp
     (Theta.sigma_eq_zero E.T z) q23))) :); have q27 := (@Iff.mp (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ _ true (metric E w z)) q26 :);
     (Tropic.Step.prod_nz Mist.kit q2 q9 q14 (@Eq.refl ℝ q14) q25 q11 (Tropic.Step.sign_zero _ _ q16 q27) :)
   exact Classical.byContradiction q29)

lemma delta_pos {P} (hp : P ≠ 0) : 0 < E.delta w P :=
  lt_of_le_of_ne (E.delta_nonneg ..) (Ne.symm ((E.delta_eq_zero ..).not.mpr hp))

@[simp] lemma delta_zero : E.delta w 0 = 0 := (E.delta_eq_zero ..).mpr rfl

@[simp] lemma delta_neg (P) : E.delta w (-P) = E.delta w P := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  have a := E.metric w (-z); rw [map_neg, logN_neg,Theta.sigma_neg] at a
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := E.delta w (-DFunLike.coe pr z)
   let q3 := E.delta w (DFunLike.coe pr z)
   let q6 := Tropic.Op.sub Mist.kit q2 q3
   let q12 := Real.exp (E.logN w (DFunLike.coe pr z))
   have q14 := fun (q11 : Tropic.Good Mist.kit false false q12) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q12 true q11)
   let q18 := Tropic.Op.mul Mist.kit q2 q12
   have q19 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
   let q20 := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
   let q21 := DFunLike.coe (World.v w) (-Theta.sigma E.T z)
   let q22 := Tropic.Op.mul Mist.kit q3 q12
   let q23 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q12)) (Real.log q22)
   let q24 := DFunLike.coe (World.v w) (Theta.sigma E.T z)
   let q25 : (Tropic.Basis Mist.kit) := { base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q20) (Tropic.fork Mist.kit 1 (fun h => Real.log q3) fun h => Real.log q2)) (Tropic.fork Mist.kit 3
                                            (fun h => Real.log q12) (Tropic.fork Mist.kit 4 (fun h => Tropic.Op.add Mist.kit (Real.log q2) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q12))
                                            (Real.log q18)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q18) (Tropic.fork Mist.kit 7 (fun h => Real.log q21) fun h => Tropic.Op.add Mist.kit (Real.log q3)
     (Real.log q12))) (Tropic.fork Mist.kit 9 (fun h => q23) (Tropic.fork Mist.kit 10 (fun h => Real.log q22) fun h => Real.log q24))) }
   have q26 := Tropic.spot_intro Mist.kit q25 1 (Real.log q3) 25 rfl rfl
   have q27 := Tropic.spot_intro Mist.kit q25 2 (Real.log q2) 25 rfl rfl
   have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q25 0 q20 25 rfl rfl) _ _ q26 _ _ q27 q19
   have q29 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q25 _ _ q27 _ _ (@Tropic.spot_intro _ q25 3 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q25 4 _ 25 rfl rfl) rfl)
   have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ q29
   have q31 := Tropic.Lin.rzPlus _ _ _ q30 _ (@Tropic.Lin.rzPlus _ q25 _ (@Tropic.Lin.radd _ q25 _ _ (@Tropic.spot_intro _ q25 5 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q25 6 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q25 4 _ 25 rfl rfl)
     (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.req _ q25 _ _ (@Tropic.spot_intro _ q25 7 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q25 6 _ 25 rfl rfl) (@Mist.Rule.eq_log q21 q18 a)))
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q25 _ _ q26 _ _ (@Tropic.spot_intro _ q25 3 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q25 8 _ 25 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 q23 _
     (@Tropic.spot_intro _ q25 9 q23 25 rfl rfl) _ _ (@Tropic.spot_intro _ q25 10 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q25 8 _ 25 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q33 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q25 _ _ (@Tropic.spot_intro _ q25 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q25 10 _ 25 rfl rfl) (@Mist.Rule.eq_log q24 q22 (@metric E w z)))
   have q34 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q25 _ _ (@Tropic.spot_intro _ q25 7 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q25 11 _ 25 rfl rfl) (@Mist.Rule.eq_log q21 q24 (@Mist.Abs.neg _ _ _ _)))
   have q35 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q34)
   have q36 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q35)
   have q38 := @Mist.Abs.neg ℂ Complex.instField (World.v w) (Theta.sigma E.T z)
   have q39 := @Iff.mpr (Tropic.Good Mist.kit true false q21) (Tropic.Good Mist.kit true false q24) (Mist.Rule.eq_sign _ _ false q38) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q40 := @Iff.mp (Tropic.Good Mist.kit true false q21) (Tropic.Good Mist.kit true false q18) (Mist.Rule.eq_sign _ _ false a) q39
   have q43 := fun (q41 : ¬Tropic.Good Mist.kit true false q12) => Mist.Rule.exp_pos _ (Tropic.Step.sign_cover _ _ q41)
   have q52 := Tropic.spot_intro Mist.kit q25 5 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q12)) (Real.log q18)) 25 rfl rfl
   have q68 := @Iff.mp (Tropic.Good Mist.kit true false q24) (Tropic.Good Mist.kit true false q22) (Mist.Rule.eq_sign _ _ false (metric E w z)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ q52 _ _ (@Tropic.spot_intro _ q25 6 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q25 4 _ 25 rfl rfl) (@Tropic.Op.subRow _ _ _))) _
     (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.req _ q25 _ _ (@Tropic.spot_intro _ q25 7 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q25 6 _ 25 rfl rfl) (@Mist.Rule.eq_log q21 q18 a)))
   have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q25 _ q28 _ (@Tropic.Lin.radd _ q25 _ _ q27 _ _ (@Tropic.spot_intro _ q25 3 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q25 4 _ 25 rfl rfl) rfl)) _ q75
   have q77 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q25 _ (@Tropic.Lin.radd _ q25 _ _ q26 _ _ (@Tropic.spot_intro _ q25 3 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q25 8 _ 25 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q25 q23 _
     (Tropic.spot_intro Mist.kit q25 9 q23 25 rfl rfl) _ _ (@Tropic.spot_intro _ q25 10 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q25 8 _ 25 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q78 := Tropic.Lin.rzPlus _ _ _ q77 _ (@Tropic.Lin.rzPlus _ q25 _ (@Tropic.Lin.req _ q25 _ _ (@Tropic.spot_intro _ q25 11 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q25 10 _ 25 rfl rfl) (@Mist.Rule.eq_log q24 q22 (metric E w z))) _
     (@Tropic.Lin.req _ q25 _ _ (@Tropic.spot_intro _ q25 7 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ q25 11 _ 25 rfl rfl) (@Mist.Rule.eq_log q21 q24 q38)))
   have q79 := Tropic.Lin.ofZero _ _ true q20 _ (Tropic.Lin.rzPlus _ _ _ q76 _ q78)
   have q105 := fun (q1 : ¬q2 = q3) => have q72 := (fun (q5 : Tropic.Good Mist.kit true false q6) => have q9 := (fun (q7 : Tropic.Good Mist.kit true true q6) => have q8 := (@Iff.mpr _ (Tropic.Good Mist.kit false false q6)
     (Tropic.Op.eqSub Mist.kit q2 q3) (Tropic.Step.sign_zero _ _ q5 q7) :); (q1 q8 :) :); have q62 := (fun (q17 : ¬Tropic.Good Mist.kit false false q18) => have q48 := (fun (q37 : Tropic.Good Mist.kit false false q3) =>
     have q44 := (Tropic.Step.prod_sign _ _ _ q22 rfl _ _ (Tropic.Step.of_zero Mist.kit q3 true q37) (Classical.byContradiction q43) :); have q45 := (@Iff.mpr (Tropic.Good Mist.kit true true q24) (Tropic.Good Mist.kit true true q22)
     (Mist.Rule.eq_sign _ _ true (metric E w z)) q44 :); have q46 := (@Iff.mpr (Tropic.Good Mist.kit true true q21) (Tropic.Good Mist.kit true true q24) (Mist.Rule.eq_sign _ _ true q38) q45 :); have q47 := (@Iff.mp
     (Tropic.Good Mist.kit true true q21) (Tropic.Good Mist.kit true true q18) (Mist.Rule.eq_sign _ _ true a) q46 :); (q17 (Tropic.Step.sign_zero _ _ q40 q47) :) :); have q49 := (Tropic.Step.prod_nz Mist.kit q3 q12 q22 rfl q48 q14 :);
     have q50 := (Tropic.Step.of_zero Mist.kit q23 false (Mist.Rule.log_mul _ _ _ rfl q49) :); have q51 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro Mist.kit q25 9 q23 25 rfl rfl) q50 :);
     have q53 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q12)) (Real.log q18)) true (Mist.Rule.log_mul _ _ _ rfl q17) :); have q54 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q52 q53) (Tropic.Pack.spot (Nat.pow 25 9)) q51 :); have q60 := (fun (q55 : Tropic.Good Mist.kit true true q3) =>
     have q56 := (Tropic.Step.prod_sign _ _ _ q22 rfl _ _ q55 (Classical.byContradiction q43) :); have q57 := (@Iff.mpr (Tropic.Good Mist.kit true true q24) (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true
     (metric E w z)) q56 :); have q58 := (@Iff.mpr (Tropic.Good Mist.kit true true q21) (Tropic.Good Mist.kit true true q24) (Mist.Rule.eq_sign _ _ true q38) q57 :); have q59 := (@Iff.mp (Tropic.Good Mist.kit true true q21)
     (Tropic.Good Mist.kit true true q18) (Mist.Rule.eq_sign _ _ true a) q58 :); (q17 (Tropic.Step.sign_zero _ _ q40 q59) :) :); (Tropic.Lin.finish Mist.kit q25 true q20 true (Tropic.Pack.spot (Nat.pow 25 0))
     (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 11)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 5))) (Tropic.Pack.spot (Nat.pow 25 9)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q54) 0 (@Tropic.checked _ q25 _ 25 rfl rfl)
     (Mist.Rule.bridge_s q2 q3 false q9 q60) :) :); have q64 := (fun (q16 : ¬Tropic.Good Mist.kit false false q2) => Tropic.Step.prod_nz Mist.kit q2 q12 q18 (@Eq.refl ℝ q18) q16 q14 (Classical.byContradiction q62) :);
     have q65 := (Tropic.Step.of_zero Mist.kit q2 true (Classical.byContradiction q64) :); have q66 := (fun (q15 : ¬Tropic.Good Mist.kit true true q3) => Mist.Rule.bridge_np q2 q3 false q5 q15 q65 :);
     have q67 := (Tropic.Step.prod_sign _ _ _ q22 rfl _ _ (Classical.byContradiction q66) (Classical.byContradiction q43) :); have q70 := (fun (q10 : ¬Tropic.Good Mist.kit false false q3) => Tropic.Step.prod_nz Mist.kit q3 q12 q22
     (@Eq.refl ℝ q22) q10 q14 (Tropic.Step.sign_zero _ _ q68 q67) :); have q71 := (Tropic.Step.of_zero Mist.kit q3 false (Classical.byContradiction q70) :); (Mist.Rule.bridge_pn q2 q3 false q9 q71 q65 :) :); have q93 := (fun
     (q74 : ¬Tropic.Good Mist.kit false false q18) => have q83 := (fun (q80 : Tropic.Good Mist.kit false false q3) => have q81 := (Mist.Rule.bridge_nn q2 q3 true (Tropic.Step.sign_cover _ _ q72)
     (Tropic.Step.of_zero Mist.kit q3 true q80) :); have q82 := (Tropic.Step.prod_sign Mist.kit q2 q12 q18 (@Eq.refl ℝ q18) true false q81 (Classical.byContradiction q43) :); (q74 (Tropic.Step.sign_zero _ _ q40 q82) :) :);
     have q84 := (Tropic.Step.prod_nz Mist.kit q3 q12 q22 rfl q83 q14 :); have q85 := (Tropic.Step.of_zero Mist.kit q23 true (Mist.Rule.log_mul _ _ _ rfl q84) :); have q86 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _
     (Tropic.spot_intro Mist.kit q25 9 q23 25 rfl rfl) q85 :); have q87 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q2) (Real.log q12)) (Real.log q18)) false
     (Mist.Rule.log_mul _ _ _ rfl q74) :); have q88 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Lin.ofGood _ _ _ q20 _ _ _ q52 q87) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))) q86 :); have q91 := (fun
     (q89 : Tropic.Good Mist.kit true true q2) => have q90 := (Tropic.Step.prod_sign _ _ _ q18 rfl _ _ q89 (Classical.byContradiction q43) :); (q74 (Tropic.Step.sign_zero _ _ q40 q90) :) :); (Tropic.Lin.finish Mist.kit q25 true q20 false
     (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.spot_intro Mist.kit q25 0 q20 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0))
     (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 2)) (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 4))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 1))
     (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 9)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 7)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 25 11))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 9))))) (Tropic.Lin.plus _ _ _ _ _ q79 _ q88) 0 (@Tropic.checked _ q25 _ 25 rfl rfl)
     (Mist.Rule.bridge_sr q2 q3 false q72 q91) :) :); have q95 := (fun (q73 : ¬Tropic.Good Mist.kit false false q2) => Tropic.Step.prod_nz Mist.kit q2 q12 q18 (@Eq.refl ℝ q18) q73 q14 (Classical.byContradiction q93) :);
     have q96 := (Tropic.Step.of_zero Mist.kit q2 false (Classical.byContradiction q95) :); have q98 := (fun (q4 : Tropic.Good Mist.kit false false q3) => Mist.Rule.bridge_pn q2 q3 true q72 (Tropic.Step.of_zero Mist.kit q3 true q4) q96 :);
     have q99 := (Tropic.Step.of_zero Mist.kit q2 true (Classical.byContradiction q95) :); have q100 := (Tropic.Step.prod_sign _ _ _ q18 rfl _ _ q99 (Classical.byContradiction q43) :); have q101 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q21) (Tropic.Good Mist.kit true true q18) (Mist.Rule.eq_sign _ _ true a) q100 :); have q102 := (@Iff.mp (Tropic.Good Mist.kit true true q21) (Tropic.Good Mist.kit true true q24)
     (Mist.Rule.eq_sign _ _ true q38) q101 :); have q103 := (@Iff.mp (Tropic.Good Mist.kit true true q24) (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true (metric E w z)) q102 :);
     (Tropic.Step.prod_nz Mist.kit q3 q12 q22 (@Eq.refl ℝ q22) q98 q14 (Tropic.Step.sign_zero _ _ q68 q103) :)
   exact Classical.byContradiction q105)

def StandardAt : World → Prop
  | .inf _ => False
  | @World.fin p _ => E.Good p

open Classical in
def slack : ℝ :=
  if E.StandardAt w then 1 else max 2 (E.Cgeo : ℝ)

open Classical in
lemma slack_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) :
    E.slack (.fin e) = if E.Good p then 1 else max 2 (E.Cgeo : ℝ) := rfl

lemma slack_good {p : Nat.Primes} (e : ℂ ≃+* Cp p) (h : E.Good p) :
    E.slack (.fin e) = 1 := if_pos h

@[simp] lemma slack_inf (g) : E.slack (.inf g) = max 2 (E.Cgeo : ℝ) :=
  if_neg (fun h ↦ h)

lemma slack_basic :
    1 ≤ E.slack w ∧ w.loss 2 ≤ E.slack w := by
  cases w with
  | inf => rw [slack_inf]; (set_option backward.isDefEq.respectTransparency false in
                            rename_i qi1
                            have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                            let q3 : ℝ := max 2 (Nat.cast E.Cgeo)
                            let q4 := World.loss (World.inf qi1) 2
                            have q5 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                            let q6 : ℝ := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                            let q7 : ℝ := Tropic.Op.sup Mist.kit (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast E.Cgeo)
                            let q8 : ℝ := Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q7)
                            let q9 : (Tropic.Basis Mist.kit) := { base := 9610692967, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2)))
                                                                    (Tropic.fork Mist.kit 1 (fun h => Real.log (Mist.Rule.nat 2)) fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 3 (fun h =>
                                                                    Tropic.Step.one Mist.kit) (Tropic.fork Mist.kit 4 (fun h => q6) fun h => Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6
                              (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q7)
                              (Real.log (Mist.Rule.nat 2))) fun h => Real.log q7)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q7)) fun h => Real.log
                              (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 11 (fun h => q8) fun h => Real.log q4))) }
                            have q10 := Tropic.spot_intro Mist.kit q9 4 q6 9610692967 rfl rfl
                            have q11 := Tropic.spot_intro Mist.kit q9 2 (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) 9610692967 rfl rfl
                            have q12 := Tropic.spot_intro Mist.kit q9 0 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 9610692967 rfl rfl
                            have q13 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q5)
                            have q14 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 9610692967 rfl rfl) 1 69314
                              (@Mist.Rule.scale_row _ 69314)) 69315) _ (Tropic.Lin.rzTimes _ _ _ q13 69315)
                            have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 9610692967 rfl rfl) 1 100000
                              (@Mist.Rule.scale_row _ 100000))) _ q14
                            have q16 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q9 _ (@Tropic.Lin.rscale _ q9 _ _ (@Tropic.spot_intro _ q9 5 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q9 3 _ 9610692967 rfl rfl) 1 69315
                              (@Mist.Rule.scale_row _ 69315))) 69314
                            have q17 := Tropic.spot_intro Mist.kit q9 5 (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) 9610692967 rfl rfl
                            have q18 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))
                            have q19 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q9 6 _ 9610692967 rfl rfl) _ _ q17 _ _ q12 q18
                            have q20 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzTimes _ _ _ q19 69314)
                            have q21 := Tropic.spot_intro Mist.kit q9 1 (Real.log (Mist.Rule.nat 2)) 9610692967 rfl rfl
                            have q22 := Tropic.spot_intro Mist.kit q9 8 (Real.log q7) 9610692967 rfl rfl
                            have q23 := Tropic.Op.subRow Mist.kit (Real.log q7) (Real.log (Mist.Rule.nat 2))
                            have q24 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q9 7 _ 9610692967 rfl rfl) _ _ q21 _ _ q22 q23
                            have q25 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) 100000
                            have q26 := Tropic.spot_intro Mist.kit q9 10 (Real.log (Tropic.Step.one Mist.kit)) 9610692967 rfl rfl
                            have q27 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q7)
                            have q28 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q9 9 _ 9610692967 rfl rfl) _ _ q22 _ _ q26 q27
                            have q29 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) 100000
                            have q30 := Tropic.Lin.rzPlus _ _ _ q20 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q29)
                            have q31 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q15 _ q30)
                            have q32 := Tropic.Lin.ofGood _ _ true q6 true _ _ (@Tropic.spot_intro _ q9 6 _ 9610692967 rfl rfl) (@Tropic.Step.sign_cover _ _ Mist.Rule.log_two_upper)
                            have q33 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 6))) q32 69314
                            have q34 := Tropic.Op.maxX ((Mist.kit : Tropic.Kit) :) (((Mist.Rule.nat 2) : ℝ) :) (((Nat.cast E.Cgeo) : ℝ) :)
                            have q35 := Mist.Rule.bridge_l q7 (Mist.Rule.nat 2) false q34 (Mist.Rule.pos_nat 0)
                            have q36 := Tropic.Lin.ofGood _ _ true q6 false _ _ (@Tropic.spot_intro _ q9 7 _ 9610692967 rfl rfl) q35
                            have q37 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 7)) q36 100000
                            have q38 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
                            have q39 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q26 q38) 100000
                            let q43 : ℝ := Tropic.Op.sub Mist.kit q4 q7
                            have q44 := Mist.Rule.bridge_np q7 (Mist.Rule.nat 2) false q34 (Mist.Rule.pos_nat 0)
                            have q46 := Tropic.spot_intro Mist.kit q9 11 q8 9610692967 rfl rfl
                            have q47 := Tropic.spot_intro Mist.kit q9 12 (Real.log q4) 9610692967 rfl rfl
                            have q48 := Mist.Rule.eq_log _ (Mist.Rule.nat 2) (World.loss_inf qi1 2)
                            have q49 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q47 _ _ q21 q48)
                            have q50 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q7)
                            have q51 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q46 _ _ q22 _ _ q47 q50)
                            have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q24) _ (Tropic.Lin.rzPlus _ _ _ q51 _ q49)
                            have q53 := Tropic.Lin.ofGood _ _ true q8 false _ _ (@Tropic.spot_intro _ q9 7 _ 9610692967 rfl rfl) q35
                            have q54 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q52) (Tropic.Pack.spot (Nat.pow 9610692967 7)) q53
                            have q56 := fun (q45 : ¬Tropic.Good Mist.kit true true q8) => Tropic.Lin.finish Mist.kit q9 true q8 true (Tropic.Pack.spot (Nat.pow 9610692967 11)) q46 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 7)) (Tropic.Pack.spot (Nat.pow 9610692967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 8))))) (Tropic.Pack.plus
                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 11)) (Tropic.Pack.spot (Nat.pow 9610692967 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 12)))))
                              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 1))))))) (Tropic.Pack.spot (Nat.pow 9610692967 7))) q54 0
                              (@Tropic.checked _ q9 _ 9610692967 rfl rfl) q45
                            have q58 := fun (q42 : ¬Tropic.Good Mist.kit true true q43) => Mist.Rule.bridge_s q4 q7 false q42 q44 (Classical.byContradiction q56)
                            have q59 := @Iff.mpr (q4 ≤ q3) (Tropic.Good Mist.kit true true q43) (Tropic.Op.leSub Mist.kit q4 q7) (Classical.byContradiction q58)
                            have q60 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q7
                            have q70 := fun (q1 : ¬(1 ≤ q3 ∧ q4 ≤ q3)) => have q62 := (fun (q41 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q7)) => have q61 := (@Iff.mpr (1 ≤ q3)
                              (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q7)) q60 q41 :); (q1 (And.intro q61 q59) :) :); have q64 := (fun (q40 : ¬Tropic.Good Mist.kit true false
                              (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q7))) => Mist.Rule.bridge_s (Tropic.Step.one Mist.kit) q7 false q62 q44 (@Tropic.Step.sign_cover _ _ q40) :);
                              have q65 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro _ q9 9 _ 9610692967 rfl rfl) (Classical.byContradiction q64) :); have q66 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                              (Nat.pow 9610692967 9)) q65 100000 :); have q67 := (Tropic.Lin.plus _ _ _ _ _ q37 _ (Tropic.Lin.plus _ _ _ _ _ q39 _ q66) :); have q68 := (Tropic.Lin.plus _ _ _ _ _
                              (Tropic.Lin.plus _ _ _ _ _ q31 _ q33) _ q67 :); (Tropic.Lin.finish Mist.kit q9 true q6 true (Tropic.Pack.spot (Nat.pow 9610692967 4)) (@Tropic.spot_intro _ _ 4 _ 9610692967 rfl rfl) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 0)) 1)
                                                                                 (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 1)) 100000)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                                 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 3)) 69314))) 69315)
                                                                                 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 4)) (Tropic.Pack.spot (Nat.pow 9610692967 2)))
                                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 0))))) 69315))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                 (Nat.pow 9610692967 3)) 69315)))) 69314) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 6)) (Tropic.Pack.spot
                                                                                 (Nat.pow 9610692967 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 0)))) 69314)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 7)) (Tropic.Pack.spot (Nat.pow 9610692967 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                 (Nat.pow 9610692967 8))))) 100000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 9))
                                                                                 (Tropic.Pack.spot (Nat.pow 9610692967 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))))) 100000)))) (Tropic.Pack.times (Tropic.Pack.swap
                                                                                 (Tropic.Pack.spot (Nat.pow 9610692967 6))) 69314)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 7)) 100000) (Tropic.Pack.plus
                                                                                 (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))) 100000) (Tropic.Pack.times (Tropic.Pack.spot
                                                                                 (Nat.pow 9610692967 9)) 100000)))) q68 69314 (@Tropic.checked _ q9 _ 9610692967 rfl rfl) Mist.Rule.log_two_lower :)
                            exact Classical.byContradiction q70)
  | fin => rw [World.loss_fin,slack]; split <;> (first
                                                 | (set_option backward.isDefEq.respectTransparency false in
                                                    have q2 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) (Tropic.Step.one Mist.kit)
                                                    have q3 := Mist.Rule.diff_eq _ _ (@Eq.refl ℝ (Tropic.Step.one Mist.kit))
                                                    have q4 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) (Tropic.Step.one Mist.kit)) true q3
                                                    have q5 := @Iff.mpr (@LE.le ℝ _ 1 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) (Tropic.Step.one Mist.kit))) q2 q4
                                                    have q6 := fun (q1 : @Not (@And (@LE.le ℝ _ 1 1) (@LE.le ℝ _ 1 1))) => q1 (And.intro q5 q5)
                                                    exact Classical.byContradiction q6)
                                                 | (set_option backward.isDefEq.respectTransparency false in
                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    have q3 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                                                    let q4 : ℝ := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                                                    let q5 : ℝ := Tropic.Op.sup Mist.kit (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast E.Cgeo)
                                                    have q6 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 100000 (Real.log
                                                                                               (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                                                                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                      Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315
                                                      (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2)))) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                      Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 4 q4 9610692967 rfl rfl
                                                    have q7 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 100000 (Real.log
                                                                                               (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                                                                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                      Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315
                                                      (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2)))) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                      Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 2 (Mist.Rule.scale 69314
                                                      (Tropic.Step.one Mist.kit)) 9610692967 rfl rfl
                                                    have q8 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 100000 (Real.log
                                                                                               (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                                                                                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                      Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315
                                                      (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2)))) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                      Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 0 (Mist.Rule.scale 100000 (Real.log
                                                      (Mist.Rule.nat 2))) 9610692967 rfl rfl
                                                    have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 q3)
                                                    have q10 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 9610692967 rfl rfl) _ _
                                                      (@Tropic.spot_intro _ _ 3 _ 9610692967 rfl rfl) 1 69314 (@Mist.Rule.scale_row _ 69314)) 69315) _ (Tropic.Lin.rzTimes _ _ _ q9 69315)
                                                    have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9610692967 rfl rfl) _ _
                                                      (@Tropic.spot_intro _ _ 1 _ 9610692967 rfl rfl) 1 100000 (@Mist.Rule.scale_row _ 100000))) _ q10
                                                    have q12 := Mist.Rule.scale_row (Tropic.Step.one Mist.kit) 69315
                                                    have q13 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 100000 (Real.log
                                                                                                (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                                                                                                (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                      Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315
                                                      (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2)))) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                      Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 5 (Mist.Rule.scale 69315
                                                      (Tropic.Step.one Mist.kit)) 9610692967 rfl rfl
                                                    have q14 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 100000 (Real.log
                                                                                                (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                                                                                                (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                      Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315
                                                      (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2)))) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                      Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 3 (Tropic.Step.one Mist.kit) 9610692967 rfl rfl
                                                    have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q13 _ _ q14 _ _ q12)
                                                    have q16 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))
                                                    have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 9610692967 rfl rfl) _ _ q13 _ _ q8 q16
                                                    have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q15 69314) _ (Tropic.Lin.rzTimes _ _ _ q17 69314)
                                                    have q19 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2))
                                                    have q20 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 100000 (Real.log
                                                                                                (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                                                                                                (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                      Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315
                                                      (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2)))) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                      Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 7 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log
                                                      (Mist.Rule.nat 2))) 9610692967 rfl rfl
                                                    have q21 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 100000 (Real.log
                                                                                                (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                                                                                                (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                      Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315
                                                      (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2)))) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                      Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 1 (Real.log (Mist.Rule.nat 2)) 9610692967 rfl rfl
                                                    have q22 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 100000 (Real.log
                                                                                                (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                                                                                                (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                      Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315
                                                      (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2)))) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                      Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 8 (Real.log q5) 9610692967 rfl rfl
                                                    have q23 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q22 q19)
                                                    have q24 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)
                                                    have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 _ 9610692967 rfl rfl) _ _ q22 _ _ (@Tropic.spot_intro _ _ 10 _ 9610692967 rfl rfl) q24
                                                    have q26 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) 100000
                                                    have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q23 100000) _ q26
                                                    have q28 := Tropic.Lin.rzPlus _ _ _ q11 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q27)
                                                    have q29 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 100000 (Real.log
                                                                                                (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                                                                                                (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                      Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315
                                                      (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2)))) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                      Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 6 (Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log
                                                      (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))) 9610692967 rfl rfl
                                                    have q30 := Tropic.Step.sign_cover Mist.kit (Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315
                                                      (Tropic.Step.one Mist.kit))) Mist.Rule.log_two_upper
                                                    have q31 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 6))) (Tropic.Lin.ofGood _ _ true q4 true _ _ q29 q30) 69314
                                                    have q32 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q28) _ q31
                                                    have q33 := Tropic.Op.maxX ((Mist.kit : Tropic.Kit) :) (((Mist.Rule.nat 2) : ℝ) :) (((Nat.cast E.Cgeo) : ℝ) :)
                                                    have q34 := Mist.Rule.bridge_l q5 (Mist.Rule.nat 2) false q33 (Mist.Rule.pos_nat 0)
                                                    have q35 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 7)) (Tropic.Lin.ofGood _ _ true q4 false _ _ q20 q34) 100000
                                                    have q37 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q5
                                                    have q40 := Mist.Rule.bridge_np q5 (Mist.Rule.nat 2) false q33 (Mist.Rule.pos_nat 0)
                                                    have q42 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 100000 (Real.log
                                                                                                (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                                                                                                (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                      Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315
                                                      (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2)))) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                      Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 9 (Tropic.Op.sub Mist.kit (Real.log
                                                      (Tropic.Step.one Mist.kit)) (Real.log q5)) 9610692967 rfl rfl
                                                    have q44 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
                                                    have q45 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 100000 (Real.log
                                                                                                (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                                                                                                (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                      Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315
                                                      (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2)))) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h =>
                                                      Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 10 (Real.log (Tropic.Step.one Mist.kit)) 9610692967 rfl rfl
                                                    have q46 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q45 q44) 100000
                                                    have q49 := fun (q1 : @Not (@And (@LE.le ℝ _ 1 (max 2 (Nat.cast E.Cgeo))) (@LE.le ℝ _ 1 (max 2 (Nat.cast E.Cgeo))))) => have q39 := (fun (q36 : ¬Tropic.Good Mist.kit true false
                                                      (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) q5)) => have q38 := (@Iff.mpr (@LE.le ℝ _ 1 (max 2 (Nat.cast E.Cgeo))) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit
                                                      (Tropic.Step.one Mist.kit) q5)) q37 (@Tropic.Step.sign_cover _ _ q36) :); (q1 (And.intro q38 q38) :) :); have q41 := (Mist.Rule.bridge_l (Tropic.Step.one Mist.kit) q5 false
                                                      (Classical.byContradiction q39) q40 :); have q43 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Lin.ofGood _ _ true q4 false _ _ q42 q41) 100000 :);
                                                      have q47 := (Tropic.Lin.plus _ _ _ _ _ q35 _ (Tropic.Lin.plus _ _ _ _ _ q46 _ q43) :);
                                                      (Tropic.Lin.finish Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 100000 (Real.log
                                                                                       (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                                                                                       (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                         Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315
                                                         (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2)))) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9
                                                         (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) true q4 true (Tropic.Pack.spot
                                                         (Nat.pow 9610692967 4)) (@Tropic.spot_intro _ _ 4 _ 9610692967 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 1)) 100000)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                         (Nat.pow 9610692967 3)) 69314))) 69315) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 4)) (Tropic.Pack.spot
                                                         (Nat.pow 9610692967 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 0))))) 69315))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 3)) 69315)))) 69314)
                                                         (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 6)) (Tropic.Pack.spot (Nat.pow 9610692967 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 9610692967 0)))) 69314)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 7))
                                                         (Tropic.Pack.spot (Nat.pow 9610692967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 8))))) 100000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Pack.spot (Nat.pow 9610692967 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))))) 100000))))
                                                         (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 6))) 69314)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 7)) 100000)
                                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))) 100000) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 9)) 100000))))
                                                         (Tropic.Lin.plus _ _ _ _ _ q32 _ q47) 69314 (@Tropic.checked _ _ _ 9610692967 rfl rfl) Mist.Rule.log_two_lower :)
                                                    exact Classical.byContradiction q49))

lemma one_le_slack : 1 ≤ E.slack w := (E.slack_basic w).1

lemma slack_max : E.slack w ≤ max 2 (E.Cgeo : ℝ) := by unfold slack; split <;> (first
                                                                                | (set_option backward.isDefEq.respectTransparency false in
                                                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                   have q3 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                                                                                   let q4 : ℝ := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit))
                                                                                   let q5 : ℝ := Tropic.Op.sup Mist.kit (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast E.Cgeo)
                                                                                   have q6 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                                                              Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2
                                                                                                                              (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 3 (fun h =>
                                                                                                                              Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log
                                                                                     (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2))))
                                                                                     (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit))
                                                                                     (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 4 q4 9610692967 rfl rfl
                                                                                   have q7 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                                                              Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2
                                                                                                                              (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 3 (fun h =>
                                                                                                                              Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log
                                                                                     (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2))))
                                                                                     (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit))
                                                                                     (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 2 (Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) 9610692967 rfl rfl
                                                                                   have q8 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                                                              Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2
                                                                                                                              (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 3 (fun h =>
                                                                                                                              Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log
                                                                                     (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2))))
                                                                                     (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit))
                                                                                     (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 0 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 9610692967 rfl rfl
                                                                                   have q9 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q6 _ _ q7 _ _ q8 q3)
                                                                                   have q10 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 9610692967 rfl rfl) _ _
                                                                                     (@Tropic.spot_intro _ _ 3 _ 9610692967 rfl rfl) 1 69314 (@Mist.Rule.scale_row _ 69314)) 69315) _ (Tropic.Lin.rzTimes _ _ _ q9 69315)
                                                                                   have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9610692967 rfl rfl) _ _
                                                                                     (@Tropic.spot_intro _ _ 1 _ 9610692967 rfl rfl) 1 100000 (@Mist.Rule.scale_row _ 100000))) _ q10
                                                                                   have q12 := Mist.Rule.scale_row (Tropic.Step.one Mist.kit) 69315
                                                                                   have q13 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                                                               Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2
                                                                                                                               (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 3 (fun h =>
                                                                                                                               Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log
                                                                                     (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2))))
                                                                                     (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit))
                                                                                     (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 5 (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) 9610692967 rfl rfl
                                                                                   have q14 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                                                               Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2
                                                                                                                               (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 3 (fun h =>
                                                                                                                               Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log
                                                                                     (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2))))
                                                                                     (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit))
                                                                                     (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 3 (Tropic.Step.one Mist.kit) 9610692967 rfl rfl
                                                                                   have q15 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q13 _ _ q14 _ _ q12)
                                                                                   have q16 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))
                                                                                   have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 6 _ 9610692967 rfl rfl) _ _ q13 _ _ q8 q16
                                                                                   have q18 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q15 69314) _ (Tropic.Lin.rzTimes _ _ _ q17 69314)
                                                                                   have q19 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2))
                                                                                   have q20 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                                                               Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2
                                                                                                                               (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 3 (fun h =>
                                                                                                                               Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log
                                                                                     (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2))))
                                                                                     (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit))
                                                                                     (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 7 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2))) 9610692967 rfl rfl
                                                                                   have q21 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                                                               Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2
                                                                                                                               (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 3 (fun h =>
                                                                                                                               Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log
                                                                                     (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2))))
                                                                                     (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit))
                                                                                     (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 1 (Real.log (Mist.Rule.nat 2)) 9610692967 rfl rfl
                                                                                   have q22 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                                                               Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2
                                                                                                                               (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 3 (fun h =>
                                                                                                                               Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log
                                                                                     (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2))))
                                                                                     (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit))
                                                                                     (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 8 (Real.log q5) 9610692967 rfl rfl
                                                                                   have q23 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q20 _ _ q21 _ _ q22 q19)
                                                                                   have q24 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)
                                                                                   have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 _ 9610692967 rfl rfl) _ _ q22 _ _ (@Tropic.spot_intro _ _ 10 _ 9610692967 rfl rfl) q24
                                                                                   have q26 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) 100000
                                                                                   have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q23 100000) _ q26
                                                                                   have q28 := Tropic.Lin.rzPlus _ _ _ q11 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q27)
                                                                                   have q29 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                                                               Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2
                                                                                                                               (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 3 (fun h =>
                                                                                                                               Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log
                                                                                     (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2))))
                                                                                     (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit))
                                                                                     (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 6 (Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2)))
                                                                                     (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))) 9610692967 rfl rfl
                                                                                   have q30 := Tropic.Step.sign_cover Mist.kit (Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315
                                                                                     (Tropic.Step.one Mist.kit))) Mist.Rule.log_two_upper
                                                                                   have q31 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 6))) (Tropic.Lin.ofGood _ _ true q4 true _ _ q29 q30) 69314
                                                                                   have q32 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q28) _ q31
                                                                                   have q33 := Tropic.Op.maxX ((Mist.kit : Tropic.Kit) :) (((Mist.Rule.nat 2) : ℝ) :) (((Nat.cast E.Cgeo) : ℝ) :)
                                                                                   have q34 := Mist.Rule.bridge_l q5 (Mist.Rule.nat 2) false q33 (Mist.Rule.pos_nat 0)
                                                                                   have q35 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 7)) (Tropic.Lin.ofGood _ _ true q4 false _ _ q20 q34) 100000
                                                                                   have q37 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) q5
                                                                                   have q40 := Mist.Rule.bridge_np q5 (Mist.Rule.nat 2) false q33 (Mist.Rule.pos_nat 0)
                                                                                   have q42 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                                                               Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2
                                                                                                                               (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 3 (fun h =>
                                                                                                                               Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log
                                                                                     (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2))))
                                                                                     (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit))
                                                                                     (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 9 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit))
                                                                                     (Real.log q5)) 9610692967 rfl rfl
                                                                                   have q44 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) true Real.log_one
                                                                                   have q45 := Tropic.spot_intro Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                                                               Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2
                                                                                                                               (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 3 (fun h =>
                                                                                                                               Tropic.Step.one Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h =>
                                                                                     Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log
                                                                                     (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2))))
                                                                                     (Tropic.fork Mist.kit 8 (fun h => Real.log q5) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit))
                                                                                     (Real.log q5)) fun h => Real.log (Tropic.Step.one Mist.kit)))) }) 10 (Real.log (Tropic.Step.one Mist.kit)) 9610692967 rfl rfl
                                                                                   have q46 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q45 q44) 100000
                                                                                   have q49 := fun (q1 : @Not (@LE.le ℝ _ 1 (max 2 (Nat.cast E.Cgeo)))) => have q39 := (fun (q36 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit
                                                                                     (Tropic.Step.one Mist.kit) q5)) => have q38 := (@Iff.mpr (@LE.le ℝ _ 1 (max 2 (Nat.cast E.Cgeo))) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit
                                                                                     (Tropic.Step.one Mist.kit) q5)) q37 (@Tropic.Step.sign_cover _ _ q36) :); (q1 q38 :) :); have q41 := (Mist.Rule.bridge_l
                                                                                     (Tropic.Step.one Mist.kit) q5 false (Classical.byContradiction q39) q40 :); have q43 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 9))
                                                                                     (Tropic.Lin.ofGood _ _ true q4 false _ _ q42 q41) 100000 :); have q47 := (Tropic.Lin.plus _ _ _ _ _ q35 _ (Tropic.Lin.plus _ _ _ _ _ q46 _ q43) :);
                                                                                     (Tropic.Lin.finish Mist.kit ({ base := 9610692967, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                                                      Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2
                                                                                                                      (fun h => Mist.Rule.scale 69314 (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.one Mist.kit)
                                                                                                                      fun h => q4))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Mist.Rule.scale 69315 (Tropic.Step.one Mist.kit))
                                                                                        (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315
                                                                                        (Tropic.Step.one Mist.kit))) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log (Mist.Rule.nat 2)))) (Tropic.fork Mist.kit 8 (fun h => Real.log q5)
                                                                                        (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log q5)) fun h => Real.log
                                                                                        (Tropic.Step.one Mist.kit)))) }) true q4 true (Tropic.Pack.spot (Nat.pow 9610692967 4)) (@Tropic.spot_intro _ _ 4 _ 9610692967 rfl rfl)
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                        (Nat.pow 9610692967 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 1)) 100000)))) (Tropic.Pack.plus
                                                                                        (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                        (Tropic.Pack.spot (Nat.pow 9610692967 3)) 69314))) 69315) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                        (Nat.pow 9610692967 4)) (Tropic.Pack.spot (Nat.pow 9610692967 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 0))))) 69315)))
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                        (Nat.pow 9610692967 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 3)) 69315)))) 69314) (Tropic.Pack.times
                                                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 6)) (Tropic.Pack.spot (Nat.pow 9610692967 5))) (Tropic.Pack.swap
                                                                                        (Tropic.Pack.spot (Nat.pow 9610692967 0)))) 69314)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                        (Tropic.Pack.spot (Nat.pow 9610692967 7)) (Tropic.Pack.spot (Nat.pow 9610692967 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                        (Nat.pow 9610692967 8))))) 100000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 9))
                                                                                        (Tropic.Pack.spot (Nat.pow 9610692967 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))))) 100000)))) (Tropic.Pack.times
                                                                                        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 6))) 69314)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                                        (Nat.pow 9610692967 7)) 100000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))) 100000)
                                                                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 9)) 100000)))) (Tropic.Lin.plus _ _ _ _ _ q32 _ q47) 69314
                                                                                        (@Tropic.checked _ _ _ 9610692967 rfl rfl) Mist.Rule.log_two_lower :)
                                                                                   exact Classical.byContradiction q49)
                                                                                | (set_option backward.isDefEq.respectTransparency false in
                                                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                                   have q3 := Tropic.Op.leSub Mist.kit (Tropic.Op.sup Mist.kit (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast E.Cgeo)) (Tropic.Op.sup Mist.kit
                                                                                     (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast E.Cgeo))
                                                                                   have q4 := @Iff.mpr (@LE.le ℝ _ (max 2 (Nat.cast E.Cgeo)) (max 2 (Nat.cast E.Cgeo))) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit
                                                                                     (Tropic.Op.sup Mist.kit (Mist.Rule.nat (nat_lit 2)) (@Nat.cast Real Real.instNatCast E.Cgeo)) (Tropic.Op.sup Mist.kit (Mist.Rule.nat (nat_lit 2))
                                                                                     (@Nat.cast Real Real.instNatCast E.Cgeo)))) q3 (@Tropic.Step.of_zero _ _ _ (@Mist.Rule.diff_eq _ _ rfl))
                                                                                   have q5 := fun (q1 : @Not (@LE.le ℝ _ (max 2 (Nat.cast E.Cgeo)) (max 2 (Nat.cast E.Cgeo)))) => q1 q4
                                                                                   exact Classical.byContradiction q5))

lemma Cgeo_ge : (1:ℝ) ≤ E.Cgeo := by exact_mod_cast E.Cgeo_pos

lemma delta_x {P} (hp : P ≠ 0) :
    let z := E.delta w P ^ 2 * max 1 (w.v (E.T.x P))
    z ≤ E.slack w ∧ 1 ≤ E.slack w * z := by
  dsimp only
  by_cases h : E.StandardAt w
  · cases w with
    | inf => exact h.elim
    | fin e => rw [World.v_fin,E.x_exact e P hp (.inl h)]; (set_option backward.isDefEq.respectTransparency false in
                                                            rename_i qi1
                                                            let q2 := slack E (World.fin e)
                                                            let q3 := Tropic.Step.one Mist.kit
                                                            let q4 := Real.log q2
                                                            let q5 := Tropic.Op.add Mist.kit q4 (Real.log q3)
                                                            let q6 := Tropic.Op.mul Mist.kit q2 q3
                                                            let q7 := Real.log q6
                                                            let q8 := Tropic.Op.sub Mist.kit q5 q7
                                                            let q9 := Tropic.Op.sub Mist.kit (Real.log q3) q7
                                                            let q10 : (Tropic.Basis Mist.kit) := { base := 17, env := Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) q4) (Tropic.fork Mist.kit 1
                                                                                                     (fun h => q4) fun h => Real.log q3)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q5) fun h => q8) (Tropic.fork Mist.kit 5
                                                              (fun h => q7) fun h => q9)) }
                                                            have q11 := Tropic.spot_intro Mist.kit q10 0 (Tropic.Op.sub Mist.kit (Real.log q3) q4) 17 rfl rfl
                                                            have q12 := Tropic.spot_intro Mist.kit q10 2 (Real.log q3) 17 rfl rfl
                                                            have q13 := Tropic.Lin.radd _ _ _ _ q11 _ _ (Tropic.spot_intro Mist.kit q10 1 q4 17 rfl rfl) _ _ q12 (Tropic.Op.subRow Mist.kit (Real.log q3) q4)
                                                            have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q10 1 q4 17 rfl rfl) _ _ q12 _ _ (Tropic.spot_intro Mist.kit q10 3 q5 17 rfl rfl) rfl
                                                            have q15 := Tropic.Lin.rzPlus _ _ _ q13 _ (Tropic.Lin.rzNeg _ _ _ q14)
                                                            have q16 := Tropic.Lin.radd Mist.kit q10 q8 (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.spot_intro Mist.kit q10 4 q8 17 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 17 5))
                                                              (Tropic.spot_intro Mist.kit q10 5 q7 17 rfl rfl) q5 (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.spot_intro Mist.kit q10 3 q5 17 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q7)
                                                            have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q10 6 q9 17 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q10 5 q7 17 rfl rfl) _ _ q12 (Tropic.Op.subRow Mist.kit
                                                              (Real.log q3) q7)
                                                            have q18 := Tropic.Lin.rzNeg Mist.kit q10 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap
                                                              (Tropic.Pack.spot (Nat.pow 17 2)))) q17
                                                            have q19 := Tropic.Lin.rzPlus _ _ _ q15 _ (Tropic.Lin.rzPlus _ _ _ q16 _ q18)
                                                            have q20 := Tropic.Step.of_zero Mist.kit (Real.log q3) false Real.log_one
                                                            have q21 := Tropic.Lin.plus Mist.kit q10 true q9 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot
                                                              (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.spot
                                                              (Nat.pow 17 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot
                                                              (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot
                                                              (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))))) (Tropic.Lin.ofZero _ _ true q9 _ q19) (Tropic.Pack.spot (Nat.pow 17 2))
                                                              (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q12 q20)
                                                            have q22 := Mist.Rule.bridge_lr q3 q2 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q3 q2) (@And.left _ _ (@slack_basic E _))) (Tropic.Step.pos_one Mist.kit)
                                                            have q25 := fun (q23 : Tropic.Good Mist.kit false false q2) => have q24 := (Mist.Rule.bridge_nn q3 q2 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q3 q2) (@And.left _ _
                                                              (@slack_basic E _))) (Tropic.Step.of_zero Mist.kit q2 true q23) :); (Tropic.Step.pos_one _ q24 :)
                                                            have q28 := fun (q26 : Tropic.Good Mist.kit false false q3) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q26)
                                                            have q29 := Tropic.Step.prod_nz Mist.kit q2 q3 q6 (@Eq.refl ℝ q6) q25 q28
                                                            have q30 := Tropic.Step.of_zero Mist.kit q8 true (Mist.Rule.log_mul _ _ _ rfl q29)
                                                            have q31 := Tropic.Lin.ofGood _ _ _ q9 _ _ _ (Tropic.spot_intro Mist.kit q10 4 q8 17 rfl rfl) q30
                                                            have q32 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q11 q22) (Tropic.Pack.swap (Tropic.Pack.spot
                                                              (Nat.pow 17 4))) q31
                                                            have q39 := fun (q37 : ¬Tropic.Good Mist.kit true false q2) => have q38 := (Mist.Rule.bridge_nn q3 q2 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q3 q2) (@And.left _ _
                                                              (@slack_basic E _))) (Tropic.Step.sign_cover _ _ q37) :); (Tropic.Step.pos_one _ q38 :)
                                                            have q40 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                            have q41 := @World.loss_ultra _ (@World.instUltraComplexVFin qi1 e) 2
                                                            let q43 := World.loss (World.fin e) 2
                                                            have q45 := fun (q42 : ¬Tropic.Good Mist.kit true false q43) => have q44 := (@Iff.mp (Tropic.Good Mist.kit true true q43) (Tropic.Good Mist.kit true true q3)
                                                              (Mist.Rule.eq_sign _ q3 true q41) (Tropic.Step.sign_cover _ _ q42) :); (Tropic.Step.pos_one _ q44 :)
                                                            have q46 := @Iff.mp (Tropic.Good Mist.kit true false q43) (Tropic.Good Mist.kit true false q3) (Mist.Rule.eq_sign _ q3 false q41) (Classical.byContradiction q45)
                                                            have q47 := Tropic.Step.prod_sign _ _ _ q6 rfl _ _ (Classical.byContradiction q39) q46
                                                            have q49 := fun (q36 : Tropic.Good Mist.kit true true q6) => Tropic.Step.prod_nz Mist.kit q2 q3 q6 (@Eq.refl ℝ q6) q25 q28 (Tropic.Step.sign_zero _ _ q47 q36)
                                                            have q51 := fun (q1 : ¬(1 ≤ q2 ∧ 1 ≤ q2 * 1)) => have q35 := (fun (q33 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q6)) => q1 (@And.intro _ _ (@And.left _ _
                                                              (@slack_basic E _)) (@Iff.mpr _ _ (@Tropic.Op.leSub _ q3 q6) q33)) :);
                                                              (Tropic.Lin.finish Mist.kit q10 true q9 true (Tropic.Pack.spot (Nat.pow 17 6)) (@Tropic.spot_intro _ _ 6 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 17 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 1)) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 17 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 4)) (Tropic.Pack.spot (Nat.pow 17 5)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot
                                                                 (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))))) (Tropic.Pack.spot (Nat.pow 17 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 17 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 4))))) (Tropic.Lin.plus _ _ _ _ _ q21 _ q32) 0 (@Tropic.checked _ q10 _ 17 rfl rfl)
                                                                 (Mist.Rule.bridge_s q3 q6 false q35 q49) :)
                                                            exact Classical.byContradiction q51)
  · obtain ⟨l,r⟩ := E.x_metric w P hp
    rw [slack,if_neg h]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := DFunLike.coe (World.v w) (Theta.x E.T P)
     let q3 := E.delta w P ^ 2 * max 1 q2
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q5 : ℝ := Nat.cast E.Cgeo
     let q6 := max 2 q5
     let q7 := q6 * q3
     let q8 := Tropic.Op.sup Mist.kit (Mist.Rule.nat 2) q5
     let q9 := Real.log q8
     let q10 := Real.log q5
     let q11 := Tropic.Op.pow Mist.kit (E.delta w P) 2
     let q12 := Tropic.Step.one Mist.kit
     let q13 := Tropic.Op.sup Mist.kit q12 q2
     let q14 := Tropic.Op.mul Mist.kit q11 q13
     let q15 := Real.log q14
     let q16 := Tropic.Op.sub Mist.kit q15 q9
     let q17 := Tropic.Op.add Mist.kit q9 q15
     let q18 := Tropic.Op.mul Mist.kit q8 q14
     let q19 := Real.log q18
     let q20 := Tropic.Op.sub Mist.kit q17 q19
     let q21 := Tropic.Op.sub Mist.kit (Real.log q12) q19
     let q22 := Tropic.Op.inv Mist.kit q5
     let q23 := Tropic.Op.add Mist.kit (Real.log q12) (Real.log q22)
     let q24 := Tropic.Op.div Mist.kit q12 q5
     let q25 := Real.log q24
     let q26 := Tropic.Op.sub Mist.kit q23 q25
     let q27 : (Tropic.Basis Mist.kit) := { base := 31, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit q9 q10) fun h => q10) (Tropic.fork Mist.kit 2
                                              (fun h => q9) fun h => q16)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q15) fun h => Tropic.Op.sub Mist.kit q15 q10) (Tropic.fork Mist.kit 6 (fun h => q17) fun h => q20)))
                                              (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q19) fun h => q21) (Tropic.fork Mist.kit 10 (fun h => Real.log q12) fun h => Real.log q22))
       (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Step.zero Mist.kit) fun h => q23) (Tropic.fork Mist.kit 14 (fun h => q26) (Tropic.fork Mist.kit 15 (fun h => q25) fun h => Tropic.Op.sub Mist.kit q25 q15)))) }
     have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q27 3 q16 31 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 2 q9 31 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 4 q15 31 rfl rfl) (Tropic.Op.subRow Mist.kit q15 q9)
     have q29 := Tropic.spot_intro Mist.kit q27 5 (Tropic.Op.sub Mist.kit q15 q10) 31 rfl rfl
     have q30 := Tropic.Lin.radd _ _ _ _ q29 _ _ (Tropic.spot_intro Mist.kit q27 1 q10 31 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 4 q15 31 rfl rfl) (Tropic.Op.subRow Mist.kit q15 q10)
     have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ q30
     have q32 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q27 0 _ 31 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 1 q10 31 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 2 q9 31 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q10)
     have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q32) _ q31
     have q36 := fun (q34 : Tropic.Good Mist.kit true true q5) => have q35 := (Mist.Rule.bridge_nn q12 q5 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q12 q5) (@Cgeo_ge E)) q34 :); (Tropic.Step.pos_one _ q35 :)
     have q37 := Mist.Rule.bridge_l q8 q5 false (Tropic.Op.maxY Mist.kit (Mist.Rule.nat 2) q5) q36
     have q38 := Tropic.Lin.ofGood _ _ true q16 false _ _ (@Tropic.spot_intro _ q27 0 _ 31 rfl rfl) q37
     have q42 := fun (q40 : Tropic.Good Mist.kit false false q12) => Tropic.Step.pos_one _ (Tropic.Step.of_zero _ _ true q40)
     have q44 := @Iff.mp (1 ≤ q5) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q12 q5)) (Tropic.Op.leSub Mist.kit q12 q5) (Cgeo_ge E)
     have q45 := Tropic.Step.inv_good Mist.kit q5 q22 rfl true true
     have q47 := fun (q43 : Tropic.Good Mist.kit false false q22) => have q46 := (Mist.Rule.bridge_nn q12 q5 true q44 (Iff.mp q45 (Tropic.Step.of_zero _ _ true q43)) :); (Tropic.Step.pos_one _ q46 :)
     have q50 := fun (q48 : ¬Tropic.Good Mist.kit true false q12) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q48)
     have q51 := Tropic.Step.inv_good Mist.kit q5 q22 rfl true false
     have q52 := Tropic.Step.prod_sign _ _ _ _ (Tropic.Op.divRow Mist.kit q12 q5) _ _ (Classical.byContradiction q50) (Iff.mpr q51 (Mist.nnonneg E.Cgeo))
     have q55 := fun (q39 : Tropic.Good Mist.kit true true q14) => have q53 := (Mist.Rule.bridge_nn q24 q14 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q24 q14) l) q39 :);
       (Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.divRow Mist.kit q12 q5) q42 q47 (Tropic.Step.sign_zero _ _ q52 q53) :)
     have q56 := Mist.Rule.bridge_lr q14 q5 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q14 q5) r) q55
     have q57 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 0)) q38 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 5))) (Tropic.Lin.ofGood _ _ true q16 true _ _ q29 q56)
     have q58 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q16 _ q33) _ q57
     let q60 := Tropic.Op.sub Mist.kit q14 q8
     let q62 := Tropic.Op.sub Mist.kit q12 q18
     have q66 := fun (q64 : Tropic.Good Mist.kit false false q8) => Mist.Rule.bridge_np q8 (Mist.Rule.nat 2) false (Tropic.Op.maxX Mist.kit (Mist.Rule.nat 2) q5) (Mist.Rule.pos_nat 0) (Tropic.Step.of_zero _ _ true q64)
     have q68 := Mist.Rule.bridge_nn q13 q2 false (Tropic.Op.maxY Mist.kit q12 q2) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q72 := fun (q67 : Tropic.Good Mist.kit false false q11) => have q69 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero _ _ true q67) q68 :); have q70 := (Mist.Rule.bridge_nn q24 q14 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q24 q14) l) q69 :); (Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.divRow Mist.kit q12 q5) q42 q47 (Tropic.Step.sign_zero _ _ q52 q70) :)
     have q75 := fun (q73 : Tropic.Good Mist.kit false false q13) => Mist.Rule.bridge_np q13 q12 false (Tropic.Op.maxX Mist.kit q12 q2) (Tropic.Step.pos_one Mist.kit) (Tropic.Step.of_zero _ _ true q73)
     have q76 := Mist.Rule.bridge_nn q8 q5 false (Tropic.Op.maxY Mist.kit (Mist.Rule.nat 2) q5) (Mist.nnonneg E.Cgeo)
     have q77 := Tropic.Step.pow_even Mist.kit (E.delta w P) q11 1 rfl
     have q78 := Tropic.Step.prod_sign _ _ _ _ rfl false false q77 q68
     have q79 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q18) false false q76 q78
     have q81 := fun (q63 : Tropic.Good Mist.kit true true q18) => Tropic.Step.prod_nz _ _ _ _ rfl q66 (Tropic.Step.prod_nz _ _ _ _ rfl q72 q75) (Tropic.Step.sign_zero _ _ q79 q63)
     have q83 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q32) _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 q9 _ (Tropic.spot_intro Mist.kit q27 2 q9 31 rfl rfl) q15 _ (Tropic.spot_intro Mist.kit q27 4 q15 31 rfl rfl) q17 _
       (@Tropic.spot_intro _ q27 6 q17 31 rfl rfl) rfl))
     have q84 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q27 7 q20 31 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 8 q19 31 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 6 q17 31 rfl rfl) (Tropic.Op.subRow Mist.kit q17 q19)
     have q85 := Tropic.spot_intro Mist.kit q27 10 (Real.log q12) 31 rfl rfl
     have q86 := Tropic.Lin.radd Mist.kit q27 q21 (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.spot_intro Mist.kit q27 9 q21 31 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 31 8)) (Tropic.spot_intro Mist.kit q27 8 q19 31 rfl rfl) (Real.log q12)
       (Tropic.Pack.spot (Nat.pow 31 10)) q85 (Tropic.Op.subRow Mist.kit (Real.log q12) q19)
     have q87 := Tropic.Lin.rzNeg Mist.kit q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10)))) q86
     have q88 := Tropic.Lin.rzPlus _ _ _ q83 _ (Tropic.Lin.rzPlus _ _ _ q84 _ q87)
     have q89 := Tropic.spot_intro Mist.kit q27 11 (Real.log q22) 31 rfl rfl
     have q90 := Tropic.spot_intro Mist.kit q27 12 (Tropic.Step.zero Mist.kit) 31 rfl rfl
     have q91 := Tropic.Lin.radd _ _ _ _ q89 _ _ (Tropic.spot_intro Mist.kit q27 1 q10 31 rfl rfl) _ _ q90 (Mist.Rule.log_inv q5)
     have q92 := Tropic.Lin.rzPlus _ _ _ q91 _ (@Tropic.Lin.rzNeg _ q27 _ (@Tropic.Lin.radd _ q27 _ _ q85 _ _ q89 q23 _ (@Tropic.spot_intro _ q27 13 q23 31 rfl rfl) rfl))
     have q93 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q27 14 q26 31 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 15 q25 31 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 13 q23 31 rfl rfl) (Tropic.Op.subRow Mist.kit q23 q25)
     have q94 := Tropic.spot_intro Mist.kit q27 16 (Tropic.Op.sub Mist.kit q25 q15) 31 rfl rfl
     have q95 := Tropic.Lin.radd _ _ _ _ q94 _ _ (Tropic.spot_intro Mist.kit q27 4 q15 31 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 15 q25 31 rfl rfl) (Tropic.Op.subRow Mist.kit q25 q15)
     have q96 := Tropic.Lin.rzPlus _ _ _ q92 _ (Tropic.Lin.rzPlus _ _ _ q93 _ q95)
     have q97 := Tropic.Lin.ofZero _ _ true q21 _ (Tropic.Lin.rzPlus _ _ _ q88 _ q96)
     have q98 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q99 := Tropic.Lin.ofGood _ _ true q21 false _ _ (@Tropic.spot_intro _ q27 0 _ 31 rfl rfl) q37
     have q100 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q90 q98) (Tropic.Pack.spot (Nat.pow 31 0)) q99
     have q101 := Tropic.Step.prod_nz _ _ _ _ rfl q66 (Tropic.Step.prod_nz _ _ _ _ rfl q72 q75)
     have q102 := Tropic.Step.of_zero Mist.kit q20 true (Mist.Rule.log_mul _ _ _ rfl q101)
     have q103 := Tropic.Lin.ofGood Mist.kit q27 true q21 true q20 (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.spot_intro Mist.kit q27 7 q20 31 rfl rfl) q102
     have q104 := Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.divRow Mist.kit q12 q5) q42 q47
     have q105 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q12 q5) q104
     have q106 := Tropic.Lin.ofGood Mist.kit q27 true q21 true q26 (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.spot_intro Mist.kit q27 14 q26 31 rfl rfl) (Tropic.Step.of_zero Mist.kit q26 true q105)
     have q109 := fun (q107 : Tropic.Good Mist.kit true true q24) => Tropic.Step.prod_nz _ _ _ _ (Tropic.Op.divRow Mist.kit q12 q5) q42 q47 (Tropic.Step.sign_zero _ _ q52 q107)
     have q110 := Mist.Rule.bridge_lr q24 q14 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q24 q14) l) q109
     have q111 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) q106 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Lin.ofGood _ _ true q21 true _ _ q94 q110)
     have q112 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) q103 _ q111
     have q113 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q97 _ q100) _ q112
     have q115 := fun (q82 : ¬Tropic.Good Mist.kit true true q21) => Tropic.Lin.finish Mist.kit q27 true q21 true (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.spot_intro Mist.kit q27 9 q21 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 2)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot
       (Nat.pow 31 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 10)) (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 31 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 14)) (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 13)))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 16)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 12)) (Tropic.Pack.spot
       (Nat.pow 31 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16)))))) q113 0
       (@Tropic.checked _ q27 _ 31 rfl rfl) q82
     have q117 := fun (q61 : ¬Tropic.Good Mist.kit true true q62) => Mist.Rule.bridge_s _ _ false q61 q81 (Classical.byContradiction q115)
     have q118 := @Iff.mpr (1 ≤ q7) (Tropic.Good Mist.kit true true q62) (Tropic.Op.leSub Mist.kit q12 q18) (Classical.byContradiction q117)
     have q121 := Mist.Rule.bridge_np q8 (Mist.Rule.nat 2) false (Tropic.Op.maxX Mist.kit (Mist.Rule.nat 2) q5) (Mist.Rule.pos_nat 0)
     have q123 := fun (q1 : ¬(q3 ≤ q6 ∧ 1 ≤ q7)) => have q120 := (fun (q59 : Tropic.Good Mist.kit true true q60) => have q119 := (@Iff.mpr (q3 ≤ q6) (Tropic.Good Mist.kit true true q60) (Tropic.Op.leSub Mist.kit q14 q8) q59 :); (q1
       (And.intro q119 q118) :) :); (Tropic.Lin.finish Mist.kit q27 true q16 true (Tropic.Pack.spot (Nat.pow 31 3)) (@Tropic.spot_intro _ _ 3 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                       (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 4)))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 31 5))))) q58 0 (@Tropic.checked _ q27 _ 31 rfl rfl) (Mist.Rule.bridge_s q14 q8 false q120 q121) :)
     exact Classical.byContradiction q123)

lemma delta_compare (P) :
    E.delta w P ≤ E.slack w * E.rho w P ∧
    E.rho w P ≤ E.slack w * E.delta w P := by
  rcases eq_or_ne P 0 with rfl|hp
  · simp
  have pos := E.delta_pos w hp
  cases w with
  | fin e => (set_option backward.isDefEq.respectTransparency false in
              rename_i qi1
              let q2 := E.delta (World.fin e) P
              let q3 := slack E (World.fin e)
              let q4 := Model.rho E.toModel (World.fin e) P
              let q5 := Real.log q3
              let q6 := Real.log q4
              let q7 := Tropic.Op.add Mist.kit q5 q6
              let q8 := Tropic.Op.mul Mist.kit q3 q4
              let q9 := Real.log q8
              let q10 := Tropic.Op.sub Mist.kit q7 q9
              let q11 := Real.log q2
              let q12 := Tropic.Op.sub Mist.kit q11 q9
              let q13 := Tropic.Op.pow Mist.kit q2 2
              let q14 := Tropic.Step.one Mist.kit
              let q15 := DFunLike.coe (World.v (World.fin e)) (Theta.x E.T P)
              let q16 := Tropic.Op.sup Mist.kit q14 q15
              let q17 := Real.log q16
              let q18 := Tropic.Op.mul Mist.kit q13 q16
              let q19 := Real.log q18
              let q20 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q13) q17) q19
              let q21 := Tropic.Op.pow Mist.kit q4 2
              let q22 := Tropic.Op.mul Mist.kit q21 q16
              let q23 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q21) q17) (Real.log q22)
              have q24 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
              let q25 := World.loss (World.fin e) 2
              let q26 := Tropic.Op.mul Mist.kit q3 q2
              let q27 := Real.log q26
              let q28 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 q11) q27
              let q29 := Tropic.Op.sub Mist.kit q6 q27
              let q30 := Tropic.Op.mul Mist.kit q3 q18
              let q31 := Real.log q30
              let q32 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 q19) q31
              let q33 : (Tropic.Basis Mist.kit) := { base := 63, env := Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q5) (Tropic.fork Mist.kit 1 (fun h => q6) fun h => q7))
                                                       (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q10) fun h => q9) (Tropic.fork Mist.kit 5 (fun h => q12) fun h => q11))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7
                                                       (fun h => Real.log q13) (Tropic.fork Mist.kit 8 (fun h => q17) fun h => Tropic.Op.add Mist.kit (Real.log q13) q17)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q20)
                                                       fun h => q19) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit q19 q5) fun h => Real.log q21)))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 14
                (fun h => Tropic.Op.add Mist.kit (Real.log q21) q17) (Tropic.fork Mist.kit 15 (fun h => q23) fun h => Real.log q22)) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit
                (Real.log q25) q5) (Tropic.fork Mist.kit 19 (fun h => Real.log q25) fun h => Tropic.Op.add Mist.kit q5 q11))) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 21 (fun h => q28) (Tropic.fork Mist.kit 22 (fun h => q27) fun h =>
                q29)) (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => Tropic.Op.add Mist.kit q5 q19) fun h => q32) (Tropic.fork Mist.kit 26 (fun h => q31) fun h => Tropic.Op.sub Mist.kit (Real.log q14) q31)))) }
              have q34 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 0 q5 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 1 q6 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 2 q7 63 rfl rfl) (@Eq.refl ℝ q7)
              have q35 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q34) 2
              have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 5 q12 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 4 q9 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 6 q11 63 rfl rfl)
                (Tropic.Op.subRow Mist.kit q11 q9)
              have q37 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q36) 2
              have q38 := Tropic.Lin.radd Mist.kit q33 q10 (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.spot_intro Mist.kit q33 3 q10 63 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 63 4)) (Tropic.spot_intro Mist.kit q33 4 q9 63 rfl rfl) q7
                (Tropic.Pack.spot (Nat.pow 63 2)) (Tropic.spot_intro Mist.kit q33 2 q7 63 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q9)
              have q39 := Tropic.Lin.rzTimes Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2)))) q38 2
              have q40 := Tropic.Lin.rzPlus _ _ _ q35 _ (Tropic.Lin.rzPlus _ _ _ q39 _ q37)
              have q41 := Tropic.spot_intro Mist.kit q33 7 (Real.log q13) 63 rfl rfl
              have q42 := Tropic.Lin.rscale _ _ _ _ q41 _ _ (Tropic.spot_intro Mist.kit q33 6 q11 63 rfl rfl) _ _ (Mist.Rule.log_pow q2 2)
              have q43 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q33 _ _ q41 q17 _ (@Tropic.spot_intro _ q33 8 q17 63 rfl rfl) _ _ (@Tropic.spot_intro _ q33 9 _ 63 rfl rfl) rfl)
              have q44 := Tropic.spot_intro Mist.kit q33 9 (Tropic.Op.add Mist.kit (Real.log q13) q17) 63 rfl rfl
              have q45 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q13) q17) q19
              have q46 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 10 q20 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 11 q19 63 rfl rfl) _ _ q44 q45
              have q47 := Tropic.Lin.rzPlus _ _ _ q42 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q46)
              have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.rscale _ q33 _ _ (@Tropic.spot_intro _ q33 13 _ 63 rfl rfl) q6 _ (Tropic.spot_intro Mist.kit q33 1 q6 63 rfl rfl) 1 2 (@Mist.Rule.log_pow q4 2))) _
                (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 13 _ 63 rfl rfl) q17 _ (@Tropic.spot_intro _ q33 8 q17 63 rfl rfl) _ _ (@Tropic.spot_intro _ q33 14 _ 63 rfl rfl) rfl)
              have q49 := Tropic.spot_intro Mist.kit q33 12 (Tropic.Op.sub Mist.kit q19 q5) 63 rfl rfl
              have q50 := Tropic.Lin.radd _ _ _ _ q49 _ _ (Tropic.spot_intro Mist.kit q33 0 q5 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 11 q19 63 rfl rfl) (Tropic.Op.subRow Mist.kit q19 q5)
              have q51 := Tropic.spot_intro Mist.kit q33 17 (Real.log q14) 63 rfl rfl
              have q52 := @Model.rho_x E.toModel _ (@World.instUltraComplexVFin qi1 e) _ hp
              have q53 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q33 16 _ 63 rfl rfl) _ _ q51 (Mist.Rule.eq_log q22 q14 q52)
              have q54 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 q23 _ (@Tropic.spot_intro _ q33 15 q23 63 rfl rfl) _ _ (@Tropic.spot_intro _ q33 16 _ 63 rfl rfl) _ _
                (@Tropic.spot_intro _ q33 14 _ 63 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q53
              have q55 := Tropic.spot_intro Mist.kit q33 19 (Real.log q25) 63 rfl rfl
              have q56 := @World.loss_ultra _ (@World.instUltraComplexVFin qi1 e) 2
              have q57 := Tropic.Lin.req _ _ _ _ q55 _ _ q51 (Mist.Rule.eq_log _ q14 q56)
              have q58 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q33 18 _ 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 0 q5 63 rfl rfl) _ _ q55 (Tropic.Op.subRow Mist.kit (Real.log q25) q5)
              have q59 := Tropic.Lin.rzPlus _ _ _ q54 _ (Tropic.Lin.rzPlus _ _ _ q58 _ q57)
              have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q50 _ q48) _ q59
              have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q40 _ q47) _ q60
              have q64 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
              have q67 := fun (q63 : Tropic.Good Mist.kit false false q13) => have q65 := (Tropic.Step.of_zero Mist.kit q2 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link _ q2 q13 1 rfl) q63) :);
                (@Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q64 pos q65 :)
              have q70 := fun (q68 : Tropic.Good Mist.kit false false q16) => Mist.Rule.bridge_np q16 q14 false (Tropic.Op.maxX Mist.kit q14 q15) (Tropic.Step.pos_one Mist.kit) (Tropic.Step.of_zero _ _ true q68)
              have q71 := Mist.Rule.bridge_nn q16 q15 false (Tropic.Op.maxY Mist.kit q14 q15) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
              have q72 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q18) false false (Tropic.Step.pow_even Mist.kit q2 q13 1 rfl) q71
              have q75 := fun (q62 : Tropic.Good Mist.kit false false q3) => have q73 := (Mist.Rule.bridge_nn q18 q3 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q18 q3) (@And.left _ _ (@delta_x E _ P hp)))
                (Tropic.Step.of_zero Mist.kit q3 true q62) :); (Tropic.Step.prod_nz _ _ _ _ rfl q67 q70 (Tropic.Step.sign_zero _ _ q72 q73) :)
              have q80 := fun (q76 : Tropic.Good Mist.kit false false q4) => have q77 := (@Iff.mpr (Tropic.Good Mist.kit false false q21) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q21 1 rfl) q76 :);
                have q78 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero _ _ true q77) q71 :); have q79 := (@Iff.mp (Tropic.Good Mist.kit true true q22) (Tropic.Good Mist.kit true true q14)
                (Mist.Rule.eq_sign q22 q14 true q52) q78 :); (Tropic.Step.pos_one _ q79 :)
              have q81 := Tropic.Step.prod_nz Mist.kit q3 q4 q8 rfl q75 q80
              have q82 := Tropic.Step.of_zero Mist.kit q10 true (Mist.Rule.log_mul _ _ _ rfl q81)
              have q83 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro Mist.kit q33 3 q10 63 rfl rfl) q82
              have q84 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3))) q83 2
              have q85 := Tropic.Step.of_zero Mist.kit (Real.log q14) false Real.log_one
              have q86 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 17)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q51 q85) 2
              have q87 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q12 _ q61) _ (Tropic.Lin.plus _ _ _ _ _ q84 _ q86)
              have q88 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q67 q70)
              have q89 := Tropic.Lin.ofGood Mist.kit q33 true q12 true q20 (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.spot_intro Mist.kit q33 10 q20 63 rfl rfl) (Tropic.Step.of_zero Mist.kit q20 true q88)
              have q92 := fun (q90 : Tropic.Good Mist.kit true true q18) => Tropic.Step.prod_nz _ _ _ _ rfl q67 q70 (Tropic.Step.sign_zero _ _ q72 q90)
              have q93 := Mist.Rule.bridge_lr q18 q3 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q18 q3) (@And.left _ _ (@delta_x E _ P hp))) q92
              have q94 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10))) q89 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 12))) (Tropic.Lin.ofGood _ _ true q12 true _ _ q49 q93)
              have q98 := fun (q95 : Tropic.Good Mist.kit false false q21) => have q96 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero _ _ true q95) q71 :); have q97 := (@Iff.mp (Tropic.Good Mist.kit true true q22)
                (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign q22 q14 true q52) q96 :); (Tropic.Step.pos_one _ q97 :)
              have q99 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q98 q70)
              have q100 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro Mist.kit q33 15 q23 63 rfl rfl) (Tropic.Step.of_zero Mist.kit q23 false q99)
              have q103 := fun (q101 : Tropic.Good Mist.kit true true q25) => have q102 := (@Iff.mp (Tropic.Good Mist.kit true true q25) (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ q14 true q56) q101 :);
                (Tropic.Step.pos_one _ q102 :)
              have q104 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q25 q3)) (Tropic.Op.leSub Mist.kit q25 q3) (@And.right _ _ (@slack_basic E _))
              have q105 := Tropic.Lin.ofGood _ _ true q12 true _ _ (@Tropic.spot_intro _ q33 18 _ 63 rfl rfl) (Mist.Rule.bridge_lr q25 q3 false q104 q103)
              have q106 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 15)) q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 18))) q105
              have q107 := Tropic.Lin.plus _ _ _ _ _ q87 _ (Tropic.Lin.plus _ _ _ _ _ q94 _ q106)
              let q110 := Tropic.Op.sub Mist.kit q4 q26
              have q114 := fun (q112 : Tropic.Good Mist.kit false false q2) => @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q64 pos (Tropic.Step.of_zero Mist.kit q2 true q112)
              have q117 := @Iff.mp (q4 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q14)) (Tropic.Op.leSub Mist.kit q4 q14) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ P)))
              have q119 := fun (q116 : ¬Tropic.Good Mist.kit true false q14) => Mist.Rule.bridge_np q4 q14 true q117 q116 (@And.left _ _ (@Model.rho_basic _ _ P))
              have q121 := fun (q115 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q14 q3 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q14 q3) (@And.left _ _ (@slack_basic E _))) q115 (Classical.byContradiction q119)
              have q124 := fun (q122 : ¬Tropic.Good Mist.kit true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q64 pos (Tropic.Step.sign_cover _ _ q122)
              have q125 := Tropic.Step.prod_sign _ _ _ q26 rfl _ _ (Classical.byContradiction q121) (Classical.byContradiction q124)
              have q127 := fun (q111 : Tropic.Good Mist.kit true true q26) => Tropic.Step.prod_nz Mist.kit q3 q2 q26 (@Eq.refl ℝ q26) q75 q114 (Tropic.Step.sign_zero _ _ q125 q111)
              have q129 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q33 _ (@Tropic.Lin.radd _ q33 q5 _ (Tropic.spot_intro Mist.kit q33 0 q5 63 rfl rfl) q11 _ (Tropic.spot_intro Mist.kit q33 6 q11 63 rfl rfl) _ _
                (@Tropic.spot_intro _ q33 20 _ 63 rfl rfl) rfl)) 2
              have q130 := Tropic.Lin.radd Mist.kit q33 q29 (Tropic.Pack.spot (Nat.pow 63 23)) (Tropic.spot_intro Mist.kit q33 23 q29 63 rfl rfl) q27 (Tropic.Pack.spot (Nat.pow 63 22)) (Tropic.spot_intro Mist.kit q33 22 q27 63 rfl rfl) q6
                (Tropic.Pack.spot (Nat.pow 63 1)) (Tropic.spot_intro Mist.kit q33 1 q6 63 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q27)
              have q131 := Tropic.Lin.rzNeg Mist.kit q33 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 23)) (Tropic.Pack.spot (Nat.pow 63 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 1)))) q130
              have q132 := Tropic.spot_intro Mist.kit q33 20 (Tropic.Op.add Mist.kit q5 q11) 63 rfl rfl
              have q133 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q5 q11) q27
              have q134 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 21 q28 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 22 q27 63 rfl rfl) _ _ q132 q133
              have q135 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q134 2) _ (Tropic.Lin.rzTimes _ _ _ q131 2)
              have q136 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q33 _ (@Tropic.Lin.rzNeg _ q33 _ q42) _ (@Tropic.Lin.radd _ q33 _ _ q41 q17 _ (@Tropic.spot_intro _ q33 8 q17 63 rfl rfl) _ _ q44 rfl)) _ (@Tropic.Lin.rzPlus _ q33 _
                (@Tropic.Lin.rzNeg _ q33 _ q46) _ (@Tropic.Lin.radd _ q33 q5 _ (Tropic.spot_intro Mist.kit q33 0 q5 63 rfl rfl) q19 _ (Tropic.spot_intro Mist.kit q33 11 q19 63 rfl rfl) _ _ (@Tropic.spot_intro _ q33 24 _ 63 rfl rfl) rfl))
              have q137 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q129 _ q135) _ q136
              have q138 := Tropic.spot_intro Mist.kit q33 24 (Tropic.Op.add Mist.kit q5 q19) 63 rfl rfl
              have q139 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q5 q19) q31
              have q140 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 25 q32 63 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q33 26 q31 63 rfl rfl) _ _ q138 q139
              have q141 := Tropic.spot_intro Mist.kit q33 27 (Tropic.Op.sub Mist.kit (Real.log q14) q31) 63 rfl rfl
              have q142 := Tropic.Lin.radd _ _ _ _ q141 _ _ (Tropic.spot_intro Mist.kit q33 26 q31 63 rfl rfl) _ _ q51 (Tropic.Op.subRow Mist.kit (Real.log q14) q31)
              have q143 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q140) _ q142
              have q144 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ q33 _ _ (@Tropic.spot_intro _ q33 13 _ 63 rfl rfl) q6 _ (Tropic.spot_intro Mist.kit q33 1 q6 63 rfl rfl) 1 2 (@Mist.Rule.log_pow q4 2)) _ (@Tropic.Lin.rzNeg _ q33 _
                (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 13 _ 63 rfl rfl) q17 _ (@Tropic.spot_intro _ q33 8 q17 63 rfl rfl) _ _ (@Tropic.spot_intro _ q33 14 _ 63 rfl rfl) rfl))
              have q145 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q33 _ (@Tropic.Lin.radd _ q33 q23 _ (Tropic.spot_intro Mist.kit q33 15 q23 63 rfl rfl) _ _ (@Tropic.spot_intro _ q33 16 _ 63 rfl rfl) _ _
                (@Tropic.spot_intro _ q33 14 _ 63 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.rzNeg _ q33 _ q53)) _ (Tropic.Lin.rzPlus _ _ _ q58 _ q57)
              have q146 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q143 _ q144) _ q145
              have q147 := Tropic.Lin.ofZero _ _ true q29 _ (Tropic.Lin.rzPlus _ _ _ q137 _ q146)
              have q148 := Tropic.Step.prod_nz Mist.kit q3 q2 q26 rfl q75 q114
              have q149 := Tropic.Step.of_zero Mist.kit q28 true (Mist.Rule.log_mul _ _ _ rfl q148)
              have q150 := Tropic.Lin.ofGood Mist.kit q33 true q29 true q28 (Tropic.Pack.spot (Nat.pow 63 21)) (Tropic.spot_intro Mist.kit q33 21 q28 63 rfl rfl) q149
              have q151 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 21))) q150 2
              have q152 := Tropic.Lin.ofGood Mist.kit q33 true q29 false q20 (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.spot_intro Mist.kit q33 10 q20 63 rfl rfl) (Tropic.Step.of_zero Mist.kit q20 false q88)
              have q153 := Tropic.Lin.plus Mist.kit q33 true q29 (Tropic.Pack.spot (Nat.pow 63 17)) (Tropic.Lin.ofGood _ _ _ q29 _ _ _ q51 q85) (Tropic.Pack.spot (Nat.pow 63 10)) q152
              have q154 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q147 _ q151) _ q153
              have q155 := Tropic.Step.prod_nz Mist.kit q3 q18 q30 (@Eq.refl ℝ q30) q75 (Tropic.Step.prod_nz _ _ _ _ rfl q67 q70)
              have q156 := Tropic.Step.of_zero Mist.kit q32 false (Mist.Rule.log_mul _ _ _ rfl q155)
              have q157 := Tropic.Lin.ofGood Mist.kit q33 true q29 false q32 (Tropic.Pack.spot (Nat.pow 63 25)) (Tropic.spot_intro Mist.kit q33 25 q32 63 rfl rfl) q156
              have q158 := Mist.Rule.bridge_lr q14 q30 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q14 q30) (@And.right _ _ (@delta_x E _ P hp))) (Tropic.Step.pos_one Mist.kit)
              have q159 := Tropic.Lin.ofGood _ _ true q29 true _ _ q141 q158
              have q160 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 63 25)) q157 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 27))) q159
              have q161 := Tropic.Lin.ofGood Mist.kit q33 true q29 true q23 (Tropic.Pack.spot (Nat.pow 63 15)) (Tropic.spot_intro Mist.kit q33 15 q23 63 rfl rfl) (Tropic.Step.of_zero Mist.kit q23 true q99)
              have q162 := Tropic.Lin.ofGood _ _ true q29 true _ _ (@Tropic.spot_intro _ q33 18 _ 63 rfl rfl) (Mist.Rule.bridge_lr q25 q3 false q104 q103)
              have q163 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15))) q161 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 18))) q162
              have q164 := Tropic.Lin.plus _ _ _ _ _ q154 _ (Tropic.Lin.plus _ _ _ _ _ q160 _ q163)
              have q166 := fun (q128 : ¬Tropic.Good Mist.kit true true q29) => Tropic.Lin.finish Mist.kit q33 true q29 true (Tropic.Pack.spot (Nat.pow 63 23)) (Tropic.spot_intro Mist.kit q33 23 q29 63 rfl rfl) (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 0)) (Tropic.Pack.spot
                (Nat.pow 63 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 20))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 21)) (Tropic.Pack.spot (Nat.pow 63 22)))
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 20)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 23)) (Tropic.Pack.spot (Nat.pow 63 22))) (Tropic.Pack.swap
                (Tropic.Pack.spot (Nat.pow 63 1))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                (Nat.pow 63 6)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 7)) (Tropic.Pack.spot (Nat.pow 63 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 9))))) (Tropic.Pack.plus (Tropic.Pack.swap
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                (Nat.pow 63 0)) (Tropic.Pack.spot (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                (Tropic.Pack.spot (Nat.pow 63 25)) (Tropic.Pack.spot (Nat.pow 63 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 27)) (Tropic.Pack.spot
                (Nat.pow 63 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                (Nat.pow 63 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 13)) (Tropic.Pack.spot (Nat.pow 63 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 14))))))) (Tropic.Pack.plus
                (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 15)) (Tropic.Pack.spot (Nat.pow 63 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 14)))) (Tropic.Pack.swap (Tropic.Pack.plus
                (Tropic.Pack.spot (Nat.pow 63 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 18)) (Tropic.Pack.spot (Nat.pow 63 0)))
                (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 19)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 17)))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 63 21))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 17)) (Tropic.Pack.spot (Nat.pow 63 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 25)) (Tropic.Pack.swap (Tropic.Pack.spot
                (Nat.pow 63 27)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 18)))))) q164 1 (@Tropic.checked _ q33 _ 63 rfl rfl) q128
              have q168 := fun (q109 : ¬Tropic.Good Mist.kit true true q110) => Mist.Rule.bridge_s _ _ false q109 q127 (Classical.byContradiction q166)
              have q169 := @Iff.mpr _ (Tropic.Good Mist.kit true true q110) (Tropic.Op.leSub Mist.kit q4 q26) (Classical.byContradiction q168)
              have q173 := And.left (Model.rho_basic E.toModel (World.fin e) P)
              have q174 := Tropic.Step.prod_sign Mist.kit q3 q4 q8 (@Eq.refl ℝ q8) false false (Classical.byContradiction q121) q173
              have q176 := fun (q172 : Tropic.Good Mist.kit true true q8) => Tropic.Step.prod_nz Mist.kit q3 q4 q8 (@Eq.refl ℝ q8) q75 q80 (Tropic.Step.sign_zero _ _ q174 q172)
              have q178 := fun (q1 : ¬(q2 ≤ q3 * q4 ∧ q4 ≤ q3 * q2)) => have q171 := (fun (q108 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q8)) => have q170 := (And.intro (@Iff.mpr _ _
                (@Tropic.Op.leSub _ q2 q8) q108) q169 :); (q1 q170 :) :); (Tropic.Lin.finish Mist.kit q33 true q12 true (Tropic.Pack.spot (Nat.pow 63 5)) (@Tropic.spot_intro _ _ 5 _ 63 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 0))
                                                                             (Tropic.Pack.spot (Nat.pow 63 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                             (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 3)) (Tropic.Pack.spot (Nat.pow 63 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 2)))) 2) (Tropic.Pack.times
                                                                             (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 5)) (Tropic.Pack.spot (Nat.pow 63 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 63 6))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 7)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                             (Tropic.Pack.spot (Nat.pow 63 6)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 7)) (Tropic.Pack.spot
                                                                             (Nat.pow 63 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 10)) (Tropic.Pack.spot
                                                                             (Nat.pow 63 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                             (Tropic.Pack.spot (Nat.pow 63 12)) (Tropic.Pack.spot (Nat.pow 63 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 11)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 13)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 1)) 2))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 13)) (Tropic.Pack.spot (Nat.pow 63 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 14))))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 15)) (Tropic.Pack.spot (Nat.pow 63 16)))
                                                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 14))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 16)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                             (Nat.pow 63 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 18)) (Tropic.Pack.spot (Nat.pow 63 0))) (Tropic.Pack.swap
                                                                             (Tropic.Pack.spot (Nat.pow 63 19)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 63 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 17))))))))
                                                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 3))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 63 17)) 2)))
                                                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 12)))) (Tropic.Pack.plus
                                                                             (Tropic.Pack.spot (Nat.pow 63 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 63 18)))))) q107 1 (@Tropic.checked _ q33 _ 63 rfl rfl)
                                                                             (Mist.Rule.bridge_s q2 q8 false q171 q176) :)
              exact Classical.byContradiction q178)
  | inf g =>
    rw [Model.rho_inf,slack_inf]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := E.delta (World.inf g) P
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 : ℝ := Nat.cast E.Cgeo
     let q5 := ‖DFunLike.coe (E.auto g) P‖
     let q6 := max 2 q4 * q5
     let q7 := max 2 q4 * q2
     let q8 := Tropic.Op.sup Mist.kit (Mist.Rule.nat 2) q4
     let q9 := Real.log q8
     let q10 := Real.log q4
     let q11 := Real.log q5
     let q12 := Tropic.Op.add Mist.kit q9 q11
     let q13 := Tropic.Op.mul Mist.kit q8 q5
     let q14 := Real.log q13
     let q15 := Tropic.Op.sub Mist.kit q12 q14
     let q16 := Real.log q2
     let q17 := Tropic.Op.sub Mist.kit q16 q14
     let q18 := Tropic.Op.add Mist.kit q10 q11
     let q19 := Tropic.Op.mul Mist.kit q4 q5
     let q20 := Real.log q19
     let q21 := Tropic.Op.sub Mist.kit q18 q20
     let q22 := Tropic.Op.add Mist.kit q9 q16
     let q23 := Tropic.Op.mul Mist.kit q8 q2
     let q24 := Real.log q23
     let q25 := Tropic.Op.sub Mist.kit q22 q24
     let q26 := Tropic.Op.sub Mist.kit q11 q24
     let q27 := Tropic.Op.add Mist.kit q10 q16
     let q28 := Tropic.Op.mul Mist.kit q4 q2
     let q29 := Real.log q28
     let q30 := Tropic.Op.sub Mist.kit q27 q29
     let q31 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit q9 q10) fun h => q10) (Tropic.fork Mist.kit 2
                                              (fun h => q9) (Tropic.fork Mist.kit 3 (fun h => q11) fun h => q12))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q15) fun h => q14) (Tropic.fork Mist.kit 7 (fun h => q17)
                                              (Tropic.fork Mist.kit 8 (fun h => q16) fun h => q18)))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q21) fun h => q20) (Tropic.fork Mist.kit 12 (fun h =>
       Tropic.Op.sub Mist.kit q16 q20) (Tropic.fork Mist.kit 13 (fun h => q22) fun h => q25))) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h => q24) (Tropic.fork Mist.kit 16 (fun h => q26) fun h => q27)) (Tropic.fork Mist.kit 18
       (fun h => q30) (Tropic.fork Mist.kit 19 (fun h => q29) fun h => Tropic.Op.sub Mist.kit q11 q29)))) }
     have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q31 2 q9 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 3 q11 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 4 q12 27 rfl rfl) (@Eq.refl ℝ q12)
     have q33 := Tropic.Lin.radd Mist.kit q31 q15 (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.spot_intro Mist.kit q31 5 q15 27 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.spot_intro Mist.kit q31 6 q14 27 rfl rfl) q12
       (Tropic.Pack.spot (Nat.pow 27 4)) (Tropic.spot_intro Mist.kit q31 4 q12 27 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q14)
     have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q32) _ q33
     have q35 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q31 0 _ 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 1 q10 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 2 q9 27 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q10)
     have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q35) _ q34
     have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q31 1 q10 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 3 q11 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 9 q18 27 rfl rfl) rfl
     have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q31 7 q17 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 6 q14 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 8 q16 27 rfl rfl) (Tropic.Op.subRow Mist.kit q16 q14)
     have q39 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q38) _ q37
     have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q31 10 q21 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 11 q20 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 9 q18 27 rfl rfl) (Tropic.Op.subRow Mist.kit q18 q20)
     have q41 := Tropic.spot_intro Mist.kit q31 12 (Tropic.Op.sub Mist.kit q16 q20) 27 rfl rfl
     have q42 := Tropic.Lin.radd _ _ _ _ q41 _ _ (Tropic.spot_intro Mist.kit q31 11 q20 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 8 q16 27 rfl rfl) (Tropic.Op.subRow Mist.kit q16 q20)
     have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q40) _ q42
     have q44 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzPlus _ _ _ q39 _ q43)
     have q46 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q2
     have q53 := fun (q45 : Tropic.Good Mist.kit true true q4) => have q47 := (Tropic.Step.sign_zero Mist.kit q4 (Mist.nnonneg E.Cgeo) q45 :); have q48 := (Tropic.Step.of_zero _ _ true (Tropic.Step.prod_left Mist.kit q4 q2 q28 rfl q47) :);
       have q49 := (Mist.Rule.bridge_nn q5 q28 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q5 q28) (@arch_lower E g P)) q48 :); have q50 := (Tropic.Step.prod_sign Mist.kit q4 q5 q19 rfl false true (Mist.nnonneg E.Cgeo) q49 :);
       have q51 := (Mist.Rule.bridge_nn q2 q19 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q19) (@arch_upper E g P)) q50 :); (@Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q46 pos q51 :)
     have q54 := Mist.Rule.bridge_l q8 q4 false (Tropic.Op.maxY Mist.kit (Mist.Rule.nat 2) q4) q53
     have q55 := Tropic.Lin.ofGood _ _ true q17 false _ _ (@Tropic.spot_intro _ q31 0 _ 27 rfl rfl) q54
     have q56 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q17 _ q44) (Tropic.Pack.spot (Nat.pow 27 0)) q55
     have q59 := fun (q57 : Tropic.Good Mist.kit false false q8) => Mist.Rule.bridge_np q8 q4 false (Tropic.Op.maxY Mist.kit (Mist.Rule.nat 2) q4) q53 (Tropic.Step.of_zero _ _ true q57)
     have q64 := fun (q60 : Tropic.Good Mist.kit false false q5) => have q61 := (Tropic.Step.prod_sign Mist.kit q4 q5 q19 (@Eq.refl ℝ q19) false true (Mist.nnonneg E.Cgeo) (Tropic.Step.of_zero Mist.kit q5 true q60) :);
       have q62 := (Mist.Rule.bridge_nn q2 q19 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q19) (@arch_upper E g P)) q61 :); (@Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q46 pos q62 :)
     have q65 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q59 q64)
     have q66 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro Mist.kit q31 5 q15 27 rfl rfl) (Tropic.Step.of_zero Mist.kit q15 true q65)
     have q73 := fun (q67 : Tropic.Good Mist.kit false false q4) => have q68 := (Tropic.Step.of_zero _ _ true (Tropic.Step.prod_left Mist.kit q4 q2 q28 rfl q67) :); have q69 := (Mist.Rule.bridge_nn q5 q28 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q5 q28) (@arch_lower E g P)) q68 :); have q70 := (Tropic.Step.prod_sign Mist.kit q4 q5 q19 rfl false true (Mist.nnonneg E.Cgeo) q69 :); have q71 := (Mist.Rule.bridge_nn q2 q19 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q2 q19) (@arch_upper E g P)) q70 :); (@Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q46 pos q71 :)
     have q74 := Tropic.Step.prod_nz Mist.kit q4 q5 q19 rfl q73 q64
     have q75 := Tropic.Step.of_zero Mist.kit q21 false (Mist.Rule.log_mul _ _ _ rfl q74)
     have q76 := Tropic.Lin.ofGood _ _ _ q17 _ _ _ (Tropic.spot_intro Mist.kit q31 10 q21 27 rfl rfl) q75
     have q77 := Mist.Rule.bridge_lr q2 q19 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q19) (@arch_upper E g P)) (@Iff.mp _ _ q46 pos)
     have q78 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 10)) q76 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12))) (Tropic.Lin.ofGood _ _ true q17 true _ _ q41 q77)
     have q79 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))) q66 _ q78
     let q81 := Tropic.Op.sub Mist.kit q2 q13
     let q83 := Tropic.Op.sub Mist.kit q5 q23
     have q91 := fun (q85 : Tropic.Good Mist.kit false false q2) => have q86 := (Tropic.Step.prod_right Mist.kit q4 q2 q28 rfl q85 :); have q87 := (Mist.Rule.bridge_nn q5 q28 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q5 q28)
       (@arch_lower E g P)) (Tropic.Step.of_zero _ _ true q86) :); have q88 := (Tropic.Step.prod_sign Mist.kit q4 q5 q19 rfl false true (Mist.nnonneg E.Cgeo) q87 :); have q89 := (Mist.Rule.bridge_nn q2 q19 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q2 q19) (@arch_upper E g P)) q88 :); (@Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q46 pos q89 :)
     have q92 := Mist.Rule.bridge_nn q8 q4 false (Tropic.Op.maxY Mist.kit (Mist.Rule.nat 2) q4) (Mist.nnonneg E.Cgeo)
     have q95 := fun (q93 : ¬Tropic.Good Mist.kit true false q2) => @Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q46 pos (Tropic.Step.sign_cover _ _ q93)
     have q96 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q23) false _ q92 (Classical.byContradiction q95)
     have q98 := fun (q84 : Tropic.Good Mist.kit true true q23) => Tropic.Step.prod_nz _ _ _ _ rfl q59 q91 (Tropic.Step.sign_zero _ _ q96 q84)
     have q100 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q31 14 q25 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 15 q24 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 13 q22 27 rfl rfl) (Tropic.Op.subRow Mist.kit q22 q24)
     have q101 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q31 _ (@Tropic.Lin.radd _ q31 q9 _ (Tropic.spot_intro Mist.kit q31 2 q9 27 rfl rfl) q16 _ (Tropic.spot_intro Mist.kit q31 8 q16 27 rfl rfl) q22 _
       (@Tropic.spot_intro _ q31 13 q22 27 rfl rfl) rfl)) _ q100
     have q102 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q35) _ q101
     have q103 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q31 1 q10 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 8 q16 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 17 q27 27 rfl rfl) rfl
     have q104 := Tropic.Lin.radd Mist.kit q31 q26 (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.spot_intro Mist.kit q31 16 q26 27 rfl rfl) q24 (Tropic.Pack.spot (Nat.pow 27 15)) (Tropic.spot_intro Mist.kit q31 15 q24 27 rfl rfl) q11
       (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.spot_intro Mist.kit q31 3 q11 27 rfl rfl) (Tropic.Op.subRow Mist.kit q11 q24)
     have q105 := Tropic.Lin.rzNeg Mist.kit q31 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) q104
     have q106 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q31 18 q30 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 19 q29 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 17 q27 27 rfl rfl) (Tropic.Op.subRow Mist.kit q27 q29)
     have q107 := Tropic.spot_intro Mist.kit q31 20 (Tropic.Op.sub Mist.kit q11 q29) 27 rfl rfl
     have q108 := Tropic.Lin.radd _ _ _ _ q107 _ _ (Tropic.spot_intro Mist.kit q31 19 q29 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q31 3 q11 27 rfl rfl) (Tropic.Op.subRow Mist.kit q11 q29)
     have q109 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q106) _ q108
     have q110 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q105 _ q103) _ q109
     have q111 := Tropic.Lin.ofZero _ _ true q26 _ (Tropic.Lin.rzPlus _ _ _ q102 _ q110)
     have q112 := Tropic.Lin.ofGood _ _ true q26 false _ _ (@Tropic.spot_intro _ q31 0 _ 27 rfl rfl) q54
     have q113 := Tropic.Lin.plus _ _ _ _ _ q111 (Tropic.Pack.spot (Nat.pow 27 0)) q112
     have q114 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q59 q91)
     have q115 := Tropic.Lin.ofGood Mist.kit q31 true q26 true q25 (Tropic.Pack.spot (Nat.pow 27 14)) (Tropic.spot_intro Mist.kit q31 14 q25 27 rfl rfl) (Tropic.Step.of_zero Mist.kit q25 true q114)
     have q121 := fun (q116 : Tropic.Good Mist.kit false false q28) => have q117 := (Mist.Rule.bridge_nn q5 q28 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q5 q28) (@arch_lower E g P)) (Tropic.Step.of_zero _ _ true q116) :);
       have q118 := (Tropic.Step.prod_sign Mist.kit q4 q5 q19 rfl false true (Mist.nnonneg E.Cgeo) q117 :); have q119 := (Mist.Rule.bridge_nn q2 q19 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q19) (@arch_upper E g P)) q118 :);
       (@Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q46 pos q119 :)
     have q122 := Tropic.Step.of_zero Mist.kit q30 false (Mist.Rule.log_mul _ _ _ rfl q121)
     have q123 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (Tropic.spot_intro Mist.kit q31 18 q30 27 rfl rfl) q122
     have q128 := fun (q124 : Tropic.Good Mist.kit true true q5) => have q125 := (Tropic.Step.prod_sign Mist.kit q4 q5 q19 (@Eq.refl ℝ q19) false true (Mist.nnonneg E.Cgeo) q124 :); have q126 := (Mist.Rule.bridge_nn q2 q19 true (@Iff.mp _ _
       (@Tropic.Op.leSub _ q2 q19) (@arch_upper E g P)) q125 :); (@Iff.mp (0 < q2) (¬Tropic.Good Mist.kit true true q2) q46 pos q126 :)
     have q129 := Mist.Rule.bridge_lr q5 q28 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q5 q28) (@arch_lower E g P)) q128
     have q130 := Tropic.Lin.ofGood _ _ true q26 true _ _ q107 q129
     have q131 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 18)) q123 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20))) q130
     have q132 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) q115 _ q131
     have q134 := fun (q99 : ¬Tropic.Good Mist.kit true true q26) => Tropic.Lin.finish Mist.kit q31 true q26 true (Tropic.Pack.spot (Nat.pow 27 16)) (Tropic.spot_intro Mist.kit q31 16 q26 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 27 14)) (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 27 16)) (Tropic.Pack.spot (Nat.pow 27 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.spot (Nat.pow 27 8))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 27 17))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 27 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 20)) (Tropic.Pack.spot (Nat.pow 27 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))))))) (Tropic.Pack.spot (Nat.pow 27 0)))
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 14))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 18)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 20)))))) (Tropic.Lin.plus _ _ _ _ _ q113 _ q132) 0
       (@Tropic.checked _ q31 _ 27 rfl rfl) q99
     have q136 := fun (q82 : ¬Tropic.Good Mist.kit true true q83) => Mist.Rule.bridge_s _ _ false q82 q98 (Classical.byContradiction q134)
     have q137 := @Iff.mpr (q5 ≤ q7) (Tropic.Good Mist.kit true true q83) (Tropic.Op.leSub Mist.kit q5 q23) (Classical.byContradiction q136)
     have q141 := @Mist.normNonneg Pt NormedAddCommGroup.toSeminormedAddCommGroup (DFunLike.coe (E.auto g) P)
     have q142 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q13) false false q92 q141
     have q144 := fun (q140 : Tropic.Good Mist.kit true true q13) => Tropic.Step.prod_nz _ _ _ _ rfl q59 q64 (Tropic.Step.sign_zero _ _ q142 q140)
     have q146 := fun (q1 : ¬(q2 ≤ q6 ∧ q5 ≤ q7)) => have q139 := (fun (q80 : Tropic.Good Mist.kit true true q81) => have q138 := (@Iff.mpr (q2 ≤ q6) (Tropic.Good Mist.kit true true q81) (Tropic.Op.leSub Mist.kit q2 q13) q80 :); (q1
       (And.intro q138 q137) :) :); (Tropic.Lin.finish Mist.kit q31 true q17 true (Tropic.Pack.spot (Nat.pow 27 7)) (@Tropic.spot_intro _ _ 7 _ 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus
                                       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4))))) (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 27 1)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 12))
                                       (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8))))))) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5)))
                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))) (Tropic.Lin.plus _ _ _ _ _ q56 _ q79) 0 (@Tropic.checked _ q31 _ 27 rfl rfl)
                                       (Mist.Rule.bridge_s q2 q13 false q139 q144) :)
     exact Classical.byContradiction q146)

lemma delta_le (P) : E.delta w P ≤ E.slack w := by (set_option backward.isDefEq.respectTransparency false in
                                                    let q2 := E.delta w P
                                                    let q3 := slack E w
                                                    let q4 := Real.log q2
                                                    let q5 := Real.log q3
                                                    let q6 := Tropic.Op.sub Mist.kit q4 q5
                                                    let q7 := Model.rho E.toModel w P
                                                    let q8 := Real.log q7
                                                    let q9 := Tropic.Op.add Mist.kit q5 q8
                                                    let q10 := Tropic.Op.mul Mist.kit q3 q7
                                                    let q11 := Real.log q10
                                                    let q12 := Tropic.Op.sub Mist.kit q9 q11
                                                    let q13 := Tropic.Step.one Mist.kit
                                                    let q14 : (Tropic.Basis Mist.kit) := { base := 21, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q6) fun h => q5) (Tropic.fork Mist.kit 2
                                                                                             (fun h => q4) (Tropic.fork Mist.kit 3 (fun h => q8) fun h => q9))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q12) fun h => q11)
                                                      (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit q4 q11) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit q8 (Real.log q13)) fun h => Real.log q13))) }
                                                    have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 0 q6 21 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 1 q5 21 rfl rfl) _ _
                                                      (Tropic.spot_intro Mist.kit q14 2 q4 21 rfl rfl) (Tropic.Op.subRow Mist.kit q4 q5)
                                                    have q16 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 1 q5 21 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 3 q8 21 rfl rfl) _ _
                                                      (Tropic.spot_intro Mist.kit q14 4 q9 21 rfl rfl) rfl
                                                    have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q15) _ q16
                                                    have q18 := Tropic.Lin.radd Mist.kit q14 q12 (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro Mist.kit q14 5 q12 21 rfl rfl) q11 (Tropic.Pack.spot (Nat.pow 21 6))
                                                      (Tropic.spot_intro Mist.kit q14 6 q11 21 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 21 4)) (Tropic.spot_intro Mist.kit q14 4 q9 21 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q11)
                                                    have q19 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 21 4)))) q18
                                                    have q20 := Tropic.spot_intro Mist.kit q14 7 (Tropic.Op.sub Mist.kit q4 q11) 21 rfl rfl
                                                    have q21 := Tropic.Lin.radd _ _ _ _ q20 _ _ (Tropic.spot_intro Mist.kit q14 6 q11 21 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 2 q4 21 rfl rfl) (Tropic.Op.subRow Mist.kit q4 q11)
                                                    have q22 := Tropic.spot_intro Mist.kit q14 9 (Real.log q13) 21 rfl rfl
                                                    have q23 := Tropic.spot_intro Mist.kit q14 8 (Tropic.Op.sub Mist.kit q8 (Real.log q13)) 21 rfl rfl
                                                    have q24 := Tropic.Lin.radd _ _ _ _ q23 _ _ q22 _ _ (Tropic.spot_intro Mist.kit q14 3 q8 21 rfl rfl) (Tropic.Op.subRow Mist.kit q8 (Real.log q13))
                                                    have q25 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q24)
                                                    have q26 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q17 _ q25)
                                                    have q33 := @Iff.mp (q7 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q13)) (Tropic.Op.leSub Mist.kit q7 q13) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
                                                    have q35 := fun (q32 : ¬Tropic.Good Mist.kit true false q13) => Mist.Rule.bridge_np q7 q13 true q33 q32 (@And.left _ _ (@Model.rho_basic _ w P))
                                                    have q36 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 q3)) (Tropic.Op.leSub Mist.kit q13 q3) (And.left (slack_basic E w))
                                                    have q38 := fun (q31 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q13 q3 true q36 q31 (Classical.byContradiction q35)
                                                    let q39 := Tropic.Op.mul Mist.kit q3 q2
                                                    have q41 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q39)) (Tropic.Op.leSub Mist.kit q7 q39) (@And.right _ _ (@delta_compare E w P))
                                                    have q57 := Tropic.Step.of_zero Mist.kit (Real.log q13) true Real.log_one
                                                    have q74 := fun (q1 : ¬q2 ≤ q3) => have q30 := (fun (q28 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) => have q29 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                                                      (Tropic.Op.sub Mist.kit q2 q3)) (Tropic.Op.leSub Mist.kit q2 q3) q28 :); (q1 q29 :) :); have q45 := (fun (q27 : Tropic.Good Mist.kit false false q3) =>
                                                      have q40 := (Tropic.Step.of_zero _ _ true (Tropic.Step.prod_left Mist.kit q3 q2 q39 rfl q27) :); have q42 := (Tropic.Step.prod_sign Mist.kit q3 q7 q10 (@Eq.refl ℝ q10) false true
                                                      (Classical.byContradiction q38) (Mist.Rule.bridge_nn q7 q39 true q41 q40) :); have q43 := (Mist.Rule.bridge_nn q2 q10 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q10) (@And.left _ _
                                                      (@delta_compare E w P))) q42 :); (Mist.Rule.bridge_pn q2 q3 false q30 (Classical.byContradiction q38) q43 :) :); have q50 := (fun (q46 : Tropic.Good Mist.kit false false q7) =>
                                                      have q47 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Classical.byContradiction q38) (Tropic.Step.of_zero Mist.kit q7 true q46) :); have q48 := (Mist.Rule.bridge_nn q2 q10 true
                                                      (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q10) (@And.left _ _ (@delta_compare E w P))) q47 :); (Mist.Rule.bridge_pn q2 q3 false q30 (Classical.byContradiction q38) q48 :) :);
                                                      have q51 := (Tropic.Step.prod_nz Mist.kit q3 q7 q10 rfl q45 q50 :); have q52 := (Tropic.Step.of_zero Mist.kit q12 false (Mist.Rule.log_mul _ _ _ rfl q51) :);
                                                      have q53 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro Mist.kit q14 5 q12 21 rfl rfl) q52 :); have q54 := (Tropic.Lin.plus _ _ _ _ _ q26 (Tropic.Pack.spot
                                                      (Nat.pow 21 5)) q53 :); have q55 := (Mist.Rule.bridge_pn q2 q3 false q30 (Classical.byContradiction q38) :); have q56 := (Mist.Rule.bridge_lr q2 q10 false (@Iff.mp _ _
                                                      (@Tropic.Op.leSub _ q2 q10) (@And.left _ _ (@delta_compare E w P))) q55 :); have q62 := (fun (q58 : Tropic.Good Mist.kit true true q7) =>
                                                      have q59 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ (Classical.byContradiction q38) q58 :); have q60 := (Mist.Rule.bridge_nn q2 q10 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q10)
                                                      (@And.left _ _ (@delta_compare E w P))) q59 :); (Mist.Rule.bridge_pn q2 q3 false q30 (Classical.byContradiction q38) q60 :) :); have q63 := (Tropic.Lin.ofGood _ _ true q6 true _ _ q23
                                                      (Mist.Rule.bridge_lr q7 q13 false q33 q62) :); have q64 := (Tropic.Lin.plus Mist.kit q14 true q6 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9)))
                                                      (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q22 q57) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q63 :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 21 7))) (Tropic.Lin.ofGood _ _ true q6 true _ _ q20 q56) _ q64 :); have q72 := (fun (q66 : Tropic.Good Mist.kit true true q3) => have q67 := (Tropic.Step.sign_zero _ _
                                                      (Classical.byContradiction q38) q66 :); have q68 := (Tropic.Step.of_zero _ _ true (Tropic.Step.prod_left Mist.kit q3 q2 q39 rfl q67) :);
                                                      have q69 := (Tropic.Step.prod_sign Mist.kit q3 q7 q10 (@Eq.refl ℝ q10) false true (Classical.byContradiction q38) (Mist.Rule.bridge_nn q7 q39 true q41 q68) :);
                                                      have q70 := (Mist.Rule.bridge_nn q2 q10 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q10) (@And.left _ _ (@delta_compare E w P))) q69 :); (Mist.Rule.bridge_pn q2 q3 false q30
                                                      (Classical.byContradiction q38) q70 :) :); (Tropic.Lin.finish Mist.kit q14 true q6 true (Tropic.Pack.spot (Nat.pow 21 0)) (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                    (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 1)) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 5))
                                                                                                    (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.spot (Nat.pow 21 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                    (Nat.pow 21 3))))))) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))
                                                                                                    (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))))
                                                                                                    (Tropic.Lin.plus _ _ _ _ _ q54 _ q65) 0 (@Tropic.checked _ q14 _ 21 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q30 q72) :)
                                                    exact Classical.byContradiction q74)

lemma delta_good {p : Nat.Primes} (e : ℂ ≃+* Cp p) (h : E.Good p) (P) :
    E.delta (.fin e) P = E.rho (.fin e) P := by (set_option backward.isDefEq.respectTransparency false in
                                                 let q2 := E.delta (World.fin e) P
                                                 let q3 := Model.rho E.toModel (World.fin e) P
                                                 let q4 := Tropic.Step.one Mist.kit
                                                 let q5 := Real.log q2
                                                 let q6 := Real.log q3
                                                 let q7 := Tropic.Op.sub Mist.kit q5 q6
                                                 let q8 := slack E (World.fin e)
                                                 let q9 := Real.log q8
                                                 let q10 := Tropic.Op.mul Mist.kit q8 q2
                                                 let q11 := Real.log q10
                                                 let q12 := Tropic.Op.mul Mist.kit q8 q3
                                                 let q13 := Real.log q12
                                                 let q14 : (Tropic.Basis Mist.kit) := { base := 19, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q7) (Tropic.fork Mist.kit 1 (fun h => q6) fun h =>
                                                                                          q5)) (Tropic.fork Mist.kit 3 (fun h => q9) (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit q9 q5)))
                                                                                          (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 q5) q11) (Tropic.fork Mist.kit 7 (fun h =>
                                                   q11) fun h => Tropic.Op.sub Mist.kit q6 q11)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.add Mist.kit q9 q6) fun h => Tropic.Op.sub Mist.kit
                                                   (Tropic.Op.add Mist.kit q9 q6) q13) (Tropic.fork Mist.kit 11 (fun h => q13) fun h => Tropic.Op.sub Mist.kit q5 q13))) }
                                                 have q15 := Tropic.spot_intro Mist.kit q14 4 (Real.log q4) 19 rfl rfl
                                                 have q16 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q14 3 q9 19 rfl rfl) _ _ q15 (Mist.Rule.eq_log _ q4 (slack_good _ e h))
                                                 have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 0 q7 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 1 q6 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 2 q5 19 rfl rfl)
                                                   (Tropic.Op.subRow Mist.kit q5 q6)
                                                 have q18 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzNeg _ _ _ q16)
                                                 have q19 := Tropic.spot_intro Mist.kit q14 6 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 q5) q11) 19 rfl rfl
                                                 have q20 := Tropic.spot_intro Mist.kit q14 5 (Tropic.Op.add Mist.kit q9 q5) 19 rfl rfl
                                                 have q21 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q9 q5) q11
                                                 have q22 := Tropic.Lin.radd _ _ _ _ q19 _ _ (Tropic.spot_intro Mist.kit q14 7 q11 19 rfl rfl) _ _ q20 q21
                                                 have q23 := Tropic.spot_intro Mist.kit q14 8 (Tropic.Op.sub Mist.kit q6 q11) 19 rfl rfl
                                                 have q24 := Tropic.Lin.radd _ _ _ _ q23 _ _ (Tropic.spot_intro Mist.kit q14 7 q11 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 1 q6 19 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q11)
                                                 have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) _ q24
                                                 have q26 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q14 q9 _ (Tropic.spot_intro Mist.kit q14 3 q9 19 rfl rfl) q5 _ (Tropic.spot_intro Mist.kit q14 2 q5 19 rfl rfl) _ _
                                                   (@Tropic.spot_intro _ q14 5 _ 19 rfl rfl) rfl) _ q25
                                                 have q27 := Tropic.Lin.ofZero _ _ true q7 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q26)
                                                 have q28 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
                                                 have q29 := Tropic.Lin.plus _ _ _ _ _ q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q15 q28)
                                                 have q32 := fun (q30 : Tropic.Good Mist.kit false false q8) => have q31 := (@Iff.mp (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ q4 true
                                                   (slack_good _ e h)) (Tropic.Step.of_zero Mist.kit q8 true q30) :); (Tropic.Step.pos_one _ q31 :)
                                                 let q35 := Tropic.Op.sub Mist.kit q2 q3
                                                 have q37 := Tropic.spot_intro Mist.kit q14 10 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 q6) q13) 19 rfl rfl
                                                 have q38 := Tropic.spot_intro Mist.kit q14 9 (Tropic.Op.add Mist.kit q9 q6) 19 rfl rfl
                                                 have q39 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q9 q6) q13
                                                 have q40 := Tropic.Lin.radd _ _ _ _ q37 _ _ (Tropic.spot_intro Mist.kit q14 11 q13 19 rfl rfl) _ _ q38 q39
                                                 have q41 := Tropic.spot_intro Mist.kit q14 12 (Tropic.Op.sub Mist.kit q5 q13) 19 rfl rfl
                                                 have q42 := Tropic.Lin.radd _ _ _ _ q41 _ _ (Tropic.spot_intro Mist.kit q14 11 q13 19 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 2 q5 19 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q13)
                                                 have q43 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q40) _ q42
                                                 have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q14 q9 _ (Tropic.spot_intro Mist.kit q14 3 q9 19 rfl rfl) q6 _ (Tropic.spot_intro Mist.kit q14 1 q6 19 rfl rfl) _ _
                                                   (@Tropic.spot_intro _ q14 9 _ 19 rfl rfl) rfl) _ q43
                                                 have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q14 _ (@Tropic.Lin.rzNeg _ q14 _ q17) _ (Tropic.Lin.rzNeg _ _ _ q16)) _ q44
                                                 have q46 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q7 _ q45) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q15 q28)
                                                 have q49 := @Iff.mp (q3 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q4)) (Tropic.Op.leSub Mist.kit q3 q4) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ P)))
                                                 have q51 := fun (q48 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q3 q4 true q49 q48 (@And.left _ _ (@Model.rho_basic _ _ P))
                                                 have q52 := @Iff.mpr (Tropic.Good Mist.kit true false q8) (Tropic.Good Mist.kit true false q4) (Mist.Rule.eq_sign _ q4 false (slack_good _ e h)) (Classical.byContradiction q51)
                                                 have q67 := fun (q36 : ¬Tropic.Good Mist.kit true true q35) => have q56 := (fun (q47 : Tropic.Good Mist.kit false false q3) => have q53 := (Tropic.Step.prod_sign _ _ _ q12 rfl _ _ q52
                                                   (Tropic.Step.of_zero Mist.kit q3 true q47) :); have q54 := (Mist.Rule.bridge_nn q2 q12 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q12) (@And.left _ _ (@delta_compare E _ P))) q53 :);
                                                   (Mist.Rule.bridge_pn q2 q3 false q36 (@And.left _ _ (@Model.rho_basic _ _ P)) q54 :) :); have q57 := (Tropic.Step.prod_nz Mist.kit q8 q3 q12 rfl q32 q56 :);
                                                   have q58 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 q6) q13) false (Mist.Rule.log_mul _ _ _ rfl q57) :);
                                                   have q59 := (Mist.Rule.bridge_pn q2 q3 false q36 (@And.left _ _ (@Model.rho_basic _ _ P)) :); have q60 := (Mist.Rule.bridge_lr q2 q12 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q12)
                                                   (@And.left _ _ (@delta_compare E _ P))) q59 :); have q61 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q37 q58) (Tropic.Pack.swap
                                                   (Tropic.Pack.spot (Nat.pow 19 12))) (Tropic.Lin.ofGood _ _ true q7 true _ _ q41 q60) :); have q65 := (fun (q62 : Tropic.Good Mist.kit true true q3) =>
                                                   have q63 := (Mist.Rule.bridge_nn q2 q12 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q2 q12) (@And.left _ _ (@delta_compare E _ P))) (Tropic.Step.prod_sign _ _ _ q12 rfl _ _ q52 q62) :);
                                                   (Mist.Rule.bridge_pn q2 q3 false q36 (@And.left _ _ (@Model.rho_basic _ _ P)) q63 :) :);
                                                   (Tropic.Lin.finish Mist.kit q14 true q7 true (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.spot_intro Mist.kit q14 0 q7 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 19 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 9))))) (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 12)) (Tropic.Pack.spot (Nat.pow 19 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 19 4)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 12))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q61) 0
                                                      (@Tropic.checked _ q14 _ 19 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q36 q65) :)
                                                 have q77 := fun (q75 : ¬Tropic.Good Mist.kit true false q10) => Mist.Rule.bridge_np q3 q10 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q3 q10) (@And.right _ _ (@delta_compare E _ P))) q75
                                                   (@And.left _ _ (@Model.rho_basic _ _ P))
                                                 have q83 := fun (q73 : ¬Tropic.Good Mist.kit true false q2) => have q78 := (Tropic.Step.prod_sign _ _ q2 q10 rfl _ true q52 (Tropic.Step.sign_cover _ _ q73) :);
                                                   have q79 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q77) q78 :); have q81 := (fun (q74 : ¬Tropic.Good Mist.kit false false q2) => Tropic.Step.prod_nz Mist.kit q8 q2 q10
                                                   (@Eq.refl ℝ q10) q32 q74 q79 :); have q82 := (Tropic.Step.of_zero Mist.kit q2 false (Classical.byContradiction q81) :); (q73 q82 :)
                                                 have q98 := fun (q1 : ¬q2 = q3) => have q70 := (fun (q34 : Tropic.Good Mist.kit true false q35) => have q68 := (Tropic.Step.sign_zero _ _ q34 (Classical.byContradiction q67) :);
                                                   have q69 := (@Iff.mpr _ (Tropic.Good Mist.kit false false q35) (Tropic.Op.eqSub Mist.kit q2 q3) q68 :); (q1 q69 :) :); have q85 := (fun (q33 : Tropic.Good Mist.kit false false q2) =>
                                                   have q71 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ q52 (Tropic.Step.of_zero Mist.kit q2 true q33) :); have q72 := (Mist.Rule.bridge_nn q3 q10 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q3 q10)
                                                   (@And.right _ _ (@delta_compare E _ P))) q71 :); (Mist.Rule.bridge_pn q2 q3 true q70 q72 (Classical.byContradiction q83) :) :);
                                                   have q86 := (Tropic.Step.prod_nz Mist.kit q8 q2 q10 rfl q32 q85 :); have q87 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q9 q5) q11) false
                                                   (Mist.Rule.log_mul _ _ _ rfl q86) :); have q90 := (fun (q88 : Tropic.Good Mist.kit true true q3) => Mist.Rule.bridge_pn q2 q3 true q70 q88 (Classical.byContradiction q83) :);
                                                   have q91 := (Mist.Rule.bridge_lr q3 q10 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q3 q10) (@And.right _ _ (@delta_compare E _ P))) q90 :); have q92 := (Tropic.Lin.plus _ _ _ _
                                                   (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Lin.ofGood _ _ _ q7 _ _ _ q19 q87) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))) (Tropic.Lin.ofGood _ _ true q7 true _ _ q23 q91) :);
                                                   have q96 := (fun (q93 : Tropic.Good Mist.kit true true q2) => have q94 := (Mist.Rule.bridge_nn q3 q10 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q3 q10) (@And.right _ _ (@delta_compare E _ P)))
                                                   (Tropic.Step.prod_sign _ _ _ q10 rfl _ _ q52 q93) :); (Mist.Rule.bridge_pn q2 q3 true q70 q94 (Classical.byContradiction q83) :) :);
                                                   (Tropic.Lin.finish Mist.kit q14 true q7 false (Tropic.Pack.spot (Nat.pow 19 0)) (@Tropic.spot_intro _ _ 0 _ 19 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 0)) (Tropic.Pack.spot (Nat.pow 19 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 2))))
                                                      (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 19 3)) (Tropic.Pack.spot (Nat.pow 19 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 5))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 19 8)) (Tropic.Pack.spot (Nat.pow 19 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 1))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 4))))
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 19 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 19 8))))) (Tropic.Lin.plus _ _ _ _ _ q29 _ q92) 0 (@Tropic.checked _ q14 _ 19 rfl rfl)
                                                      (Mist.Rule.bridge_sr q2 q3 false q70 q96) :)
                                                 exact Classical.byContradiction q98)

lemma delta_small [Mist.Ultra w.v] {P} (h : E.rho w P < 1) :
    E.delta w P = E.rho w P := by
  cases w with
  | inf g => exact (World.not_ultra g inferInstance).elim
  | fin e =>
    rcases eq_or_ne P 0 with rfl|hp
    · simp
    have x := E.rho_x (.fin e) hp
    have y := E.x_exact e P hp (.inr (by rw [←World.v_fin]; (set_option backward.isDefEq.respectTransparency false in
                                                             rename_i qi1 _
                                                             let q2 := DFunLike.coe (World.v (World.fin e)) (Theta.x E.T P)
                                                             let q3 := Model.rho E.toModel (World.fin e) P
                                                             let q4 := Tropic.Op.pow Mist.kit q3 2
                                                             let q5 := Tropic.Step.one Mist.kit
                                                             let q6 := Tropic.Op.sup Mist.kit q5 q2
                                                             let q7 := Real.log q6
                                                             let q8 := Tropic.Op.sub Mist.kit q7 (Real.log q5)
                                                             let q9 := Tropic.Op.mul Mist.kit q4 q6
                                                             let q10 := Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3)
                                                             let q11 := Real.log q2
                                                             let q12 := Tropic.Op.sub Mist.kit q7 q11
                                                             let q13 : (Tropic.Basis Mist.kit) := { base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) (Tropic.fork Mist.kit 1
                                                                                                      (fun h => Real.log q3) fun h => q8)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => q7) fun h =>
                                                                                                      Tropic.Op.add Mist.kit (Real.log q4) q7))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit
                                                               (Tropic.Op.add Mist.kit (Real.log q4) q7) (Real.log q9)) (Tropic.fork Mist.kit 7 (fun h => Real.log q9) fun h => q10)) (Tropic.fork Mist.kit 9 (fun h => q12)
                                                               (Tropic.fork Mist.kit 10 (fun h => q11) fun h => Tropic.Op.sub Mist.kit q11 (Real.log q5)))) }
                                                             have q14 := Tropic.spot_intro Mist.kit q13 0 (Real.log q4) 27 rfl rfl
                                                             have q15 := Tropic.spot_intro Mist.kit q13 1 (Real.log q3) 27 rfl rfl
                                                             have q16 := Tropic.Lin.rscale _ _ _ _ q14 _ _ q15 _ _ (Mist.Rule.log_pow q3 2)
                                                             have q17 := Tropic.spot_intro Mist.kit q13 3 (Real.log q5) 27 rfl rfl
                                                             have q18 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 2 q8 27 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro Mist.kit q13 4 q7 27 rfl rfl) (Tropic.Op.subRow Mist.kit q7
                                                               (Real.log q5))
                                                             have q19 := Tropic.Lin.rzPlus _ _ _ q18 _ (@Tropic.Lin.radd _ q13 _ _ q14 q7 _ (Tropic.spot_intro Mist.kit q13 4 q7 27 rfl rfl) _ _ (@Tropic.spot_intro _ q13 5 _ 27 rfl rfl) rfl)
                                                             have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q19
                                                             have q21 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q3)
                                                             have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 8 q10 27 rfl rfl) _ _ q15 _ _ q17 q21
                                                             have q23 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q22) 2
                                                             have q24 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q13 _ _ (@Tropic.spot_intro _ q13 7 _ 27 rfl rfl) _ _ q17 (@Mist.Rule.eq_log q9 q5 x)) _ q23
                                                             have q25 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q13 _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 6 _ 27 rfl rfl) _ _
                                                               (@Tropic.spot_intro _ q13 7 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ q13 5 _ 27 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q24
                                                             have q26 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q20 _ q25)
                                                             have q27 := Tropic.Step.of_zero Mist.kit (Real.log q5) true Real.log_one
                                                             have q28 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q17 q27) 2
                                                             let q30 := Tropic.Op.sub Mist.kit q6 q5
                                                             have q31 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 9 q12 27 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 10 q11 27 rfl rfl) _ _
                                                               (Tropic.spot_intro Mist.kit q13 4 q7 27 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q11)
                                                             have q32 := Tropic.Lin.rzPlus _ _ _ q31 _ (@Tropic.Lin.radd _ q13 _ _ q14 q7 _ (Tropic.spot_intro Mist.kit q13 4 q7 27 rfl rfl) _ _ (@Tropic.spot_intro _ q13 5 _ 27 rfl rfl) rfl)
                                                             have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q16) _ q32
                                                             have q34 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q25)
                                                             have q48 := fun (q46 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q3)) => @Iff.mp (q3 < 1) _ (Tropic.Op.ltNot Mist.kit q3 q5) h (@Iff.mpr _ _
                                                               (@Tropic.Op.leSub _ q5 q3) q46)
                                                             have q50 := Mist.Rule.bridge_nn q6 q2 false (Tropic.Op.maxY Mist.kit q5 q2) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                                                             have q54 := fun (q49 : ¬Tropic.Good Mist.kit true false q4) => have q51 := (Tropic.Step.prod_sign _ _ _ _ rfl true false (Tropic.Step.sign_cover _ _ q49) q50 :);
                                                               have q52 := (@Iff.mp (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q5) (Mist.Rule.eq_sign q9 q5 true x) q51 :);
                                                               (Mist.Rule.bridge_pn q5 q3 false q48 (@And.left _ _ (@Model.rho_basic _ _ P)) q52 :)
                                                             have q58 := fun (q45 : Tropic.Good Mist.kit true true q6) => have q55 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q54) q45 :); have q56 := (@Iff.mp
                                                               (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q5) (Mist.Rule.eq_sign q9 q5 true x) q55 :);
                                                               (Mist.Rule.bridge_pn q5 q3 false q48 (@And.left _ _ (@Model.rho_basic _ _ P)) q56 :)
                                                             have q62 := And.left (Model.rho_basic E.toModel (World.fin e) P)
                                                             have q64 := fun (q61 : Tropic.Good Mist.kit false false q9) => have q63 := (@Iff.mp (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q5)
                                                               (Mist.Rule.eq_sign q9 q5 true x) (Tropic.Step.of_zero _ _ true q61) :); (Mist.Rule.bridge_pn q5 q3 false q48 q62 q63 :)
                                                             have q65 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) q7) (Real.log q9)) false (Mist.Rule.log_mul _ _ _ rfl q64)
                                                             have q66 := Tropic.Lin.ofGood _ _ _ q10 _ _ _ (@Tropic.spot_intro _ q13 6 _ 27 rfl rfl) q65
                                                             have q76 := fun (q72 : Tropic.Good Mist.kit true true q3) => have q73 := (@Iff.mpr (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false q3)
                                                               (Tropic.Step.pow_zero_link Mist.kit q3 q4 1 rfl) (Tropic.Step.sign_zero Mist.kit q3 q62 q72) :); have q74 := (Tropic.Step.prod_left _ _ _ _ (@Eq.refl ℝ q9) q73 :);
                                                               have q75 := (@Iff.mp (Tropic.Good Mist.kit true true q9) (Tropic.Good Mist.kit true true q5) (Mist.Rule.eq_sign q9 q5 true x) (Tropic.Step.of_zero _ _ true q74) :);
                                                               (Mist.Rule.bridge_pn q5 q3 false q48 q62 q75 :)
                                                             have q89 := fun (q39 : Tropic.Good Mist.kit true true q2) => have q40 := (Tropic.Step.sign_zero Mist.kit q2 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q39 :);
                                                               have q41 := (Tropic.Step.of_zero Mist.kit q11 false (Mist.Rule.log_z _ q40) :); have q42 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _
                                                               (Tropic.spot_intro Mist.kit q13 10 q11 27 rfl rfl) q41 :); have q43 := (Tropic.Lin.plus _ _ _ _ _ (@Tropic.Lin.ofZero _ q13 _ q12 _ (@Tropic.Lin.rzPlus _ q13 _ q18 _
                                                               (@Tropic.Lin.rzNeg _ q13 _ q31))) (Tropic.Pack.spot (Nat.pow 27 10)) q42 :); have q69 := (Tropic.Step.of_zero Mist.kit q11 true (Mist.Rule.log_z _ q40) :);
                                                               have q70 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro Mist.kit q13 10 q11 27 rfl rfl) q69 :); have q71 := (Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 27 10))) q70 :); have q78 := (fun (q44 : ¬Tropic.Good Mist.kit false false q30) => have q59 := (Tropic.Step.of_zero _ _ true
                                                               (Tropic.Op.maxComp _ _ _ q44) :); have q60 := (Tropic.Lin.ofGood _ _ true q10 true _ _ (Tropic.spot_intro Mist.kit q13 9 q12 27 rfl rfl)
                                                               (Mist.Rule.bridge_lr q6 q2 false q59 q58) :); have q67 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q60 (Tropic.Pack.spot
                                                               (Nat.pow 27 6)) q66 :); have q68 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q17 q27) _ q67 :);
                                                               (Tropic.Lin.finish Mist.kit q13 true q10 true (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.spot_intro Mist.kit q13 8 q10 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                               (Tropic.Pack.spot (Nat.pow 27 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 27 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot
                                                               (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 27 3)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 27 3))))) 2)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q68) 1
                                                               (@Tropic.checked _ q13 _ 27 rfl rfl) (Mist.Rule.bridge_s q5 q3 false q48 q76) :) :); have q79 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q78) :);
                                                               have q80 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro Mist.kit q13 2 q8 27 rfl rfl) (Tropic.Step.of_zero Mist.kit q8 true q79) :);
                                                               have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q17 q27) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 27 2))) q80 :); have q87 := (fun (q82 : Tropic.Good Mist.kit true true q12) => have q83 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _
                                                               (Tropic.spot_intro Mist.kit q13 9 q12 27 rfl rfl) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q83 (Tropic.Pack.spot
                                                               (Nat.pow 27 6)) q66 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q17 q27) _ q84 :);
                                                               (Tropic.Lin.finish Mist.kit q13 true q10 true (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.spot_intro Mist.kit q13 8 q10 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                               (Tropic.Pack.spot (Nat.pow 27 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 27 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot
                                                               (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 27 3)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 27 3))))) 2)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q85) 1
                                                               (@Tropic.checked _ q13 _ 27 rfl rfl) (Mist.Rule.bridge_s q5 q3 false q48 q76) :) :);
                                                               (Tropic.Lin.finish Mist.kit q13 true q12 true (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.spot_intro Mist.kit q13 9 q12 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                  (Nat.pow 27 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 27 4)))))) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap
                                                                  (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Lin.plus _ _ _ _ _ q43 _ q81) 0 (@Tropic.checked _ q13 _ 27 rfl rfl) q87 :)
                                                             have q92 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q13 11 _ 27 rfl rfl) _ _ q17 _ _ (Tropic.spot_intro Mist.kit q13 10 q11 27 rfl rfl) (Tropic.Op.subRow Mist.kit q11
                                                               (Real.log q5))
                                                             have q109 := fun (q1 : ¬1 < q2) => have q37 := (fun (q36 : ¬Tropic.Op.le Mist.kit q2 q5) => q1 (@Iff.mpr _ _ (@Tropic.Op.ltNot _ q5 q2) q36) :); have q38 := (@Iff.mp _
                                                               (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q5)) (Tropic.Op.leSub Mist.kit q2 q5) (Classical.byContradiction q37) :);
                                                               have q90 := (Tropic.Lin.ofGood _ _ true q11 true _ _ (@Tropic.spot_intro _ q13 11 _ 27 rfl rfl) (Mist.Rule.bridge_lr q2 q5 false q38 q89) :);
                                                               have q91 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q17 q27) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 27 11))) q90 :); have q93 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q92) _ q91 :); have q95 := (fun (q35 : ¬Tropic.Good Mist.kit true true q11) =>
                                                               Tropic.Lin.finish Mist.kit q13 true q11 true (Tropic.Pack.spot (Nat.pow 27 10)) (Tropic.spot_intro Mist.kit q13 10 q11 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))))) q93 0 (@Tropic.checked _ q13 _ 27 rfl rfl) q35 :);
                                                               have q96 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro Mist.kit q13 10 q11 27 rfl rfl) (Classical.byContradiction q95) :); have q97 := (Tropic.Lin.plus _ _ _ _ _ q34
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10))) q96 :); have q103 := (fun (q29 : ¬Tropic.Good Mist.kit false false q30) => have q98 := (Tropic.Step.of_zero _ _ true
                                                               (Tropic.Op.maxComp _ _ _ q29) :); have q99 := (Tropic.Lin.ofGood _ _ true q10 true _ _ (Tropic.spot_intro Mist.kit q13 9 q12 27 rfl rfl)
                                                               (Mist.Rule.bridge_lr q6 q2 false q98 q58) :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) q99 (Tropic.Pack.spot
                                                               (Nat.pow 27 6)) q66 :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Lin.ofGood _ _ _ q10 _ _ _ q17 q27) _ q100 :);
                                                               (Tropic.Lin.finish Mist.kit q13 true q10 true (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.spot_intro Mist.kit q13 8 q10 27 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                               (Tropic.Pack.spot (Nat.pow 27 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10)))
                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 27 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot
                                                               (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                               (Nat.pow 27 3)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap
                                                               (Tropic.Pack.spot (Nat.pow 27 3))))) 2)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))
                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 9))) (Tropic.Pack.spot (Nat.pow 27 6))))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q101) 1
                                                               (@Tropic.checked _ q13 _ 27 rfl rfl) (Mist.Rule.bridge_s q5 q3 false q48 q76) :) :); have q104 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q103) :);
                                                               have q105 := (Tropic.Lin.ofGood _ _ _ q10 _ _ _ (Tropic.spot_intro Mist.kit q13 2 q8 27 rfl rfl) (Tropic.Step.of_zero Mist.kit q8 true q104) :);
                                                               have q106 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) q105 (Tropic.Pack.spot (Nat.pow 27 6)) q66 :); have q107 := (Tropic.Lin.plus _ _ _ _ _
                                                               (Tropic.Lin.plus _ _ _ _ _ q26 _ q28) _ q106 :); (Tropic.Lin.finish Mist.kit q13 true q10 true (Tropic.Pack.spot (Nat.pow 27 8)) (@Tropic.spot_intro _ _ 8 _ 27 rfl rfl)
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 27 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                                   (Nat.pow 27 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 2))
                                                                                                                   (Tropic.Pack.spot (Nat.pow 27 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 4)))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                                   (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))))
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 6)) (Tropic.Pack.spot
                                                                                                                   (Nat.pow 27 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                                   (Nat.pow 27 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 8)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                                   (Nat.pow 27 3))))) 2)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3))) 2)) (Tropic.Pack.plus
                                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 2))) (Tropic.Pack.spot (Nat.pow 27 6)))) q107 1
                                                                                                                   (@Tropic.checked _ q13 _ 27 rfl rfl) (Mist.Rule.bridge_s q5 q3 false q48 q76) :)
                                                             exact Classical.byContradiction q109)))
    rw [←World.v_fin] at y
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := E.delta (World.fin e) P
     let q3 := Model.rho E.toModel (World.fin e) P
     let q4 := Real.log q2
     let q5 := Real.log q3
     let q6 := Tropic.Op.sub Mist.kit q4 q5
     let q7 := Tropic.Op.pow Mist.kit q3 2
     let q8 := Tropic.Step.one Mist.kit
     let q9 := DFunLike.coe (World.v (World.fin e)) (Theta.x E.T P)
     let q10 := Tropic.Op.sup Mist.kit q8 q9
     let q11 := Real.log q10
     let q12 := Tropic.Op.mul Mist.kit q7 q10
     let q13 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) q11) (Real.log q12)
     let q14 := Tropic.Op.pow Mist.kit q2 2
     let q15 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q14) q11) (Real.log (Tropic.Op.mul Mist.kit q14 q10))
     let q16 : (Tropic.Basis Mist.kit) := { base := 33, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q6) (Tropic.fork Mist.kit 1 (fun h => q5) fun h => q4)) (Tropic.fork Mist.kit 3 (fun h =>
                                              Real.log q7) (Tropic.fork Mist.kit 4 (fun h => q11) fun h => Tropic.Op.add Mist.kit (Real.log q7) q11))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q13) (Tropic.fork Mist.kit 7
       (fun h => Real.log q12) fun h => Real.log q8)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Real.log q14) fun h => Tropic.Op.add Mist.kit (Real.log q14) q11) (Tropic.fork Mist.kit 11 (fun h => q15) fun h => Real.log
       (Tropic.Op.mul Mist.kit q14 q10)))) }
     have q17 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q16 0 q6 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q16 1 q5 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q16 2 q4 33 rfl rfl) (Tropic.Op.subRow Mist.kit q4 q5)
     have q18 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ q16 3 _ 33 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q16 1 q5 33 rfl rfl) _ _ (Mist.Rule.log_pow q3 2)
     have q19 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q17 2) _ q18
     have q20 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q16 _ (@Tropic.Lin.radd _ q16 _ _ (@Tropic.spot_intro _ q16 3 _ 33 rfl rfl) q11 _ (@Tropic.spot_intro _ q16 4 q11 33 rfl rfl) _ _
       (@Tropic.spot_intro _ q16 5 _ 33 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q16 q13 _ (@Tropic.spot_intro _ q16 6 q13 33 rfl rfl) _ _ (@Tropic.spot_intro _ q16 7 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q16 5 _ 33 rfl rfl)
       (@Tropic.Op.subRow _ _ _))
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q16 _ (@Tropic.Lin.req _ q16 _ _ (@Tropic.spot_intro _ q16 7 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q16 8 _ 33 rfl rfl) (@Mist.Rule.eq_log q12 q8 x))) _
       (@Tropic.Lin.rzNeg _ q16 _ (@Tropic.Lin.rscale _ q16 _ _ (@Tropic.spot_intro _ q16 9 _ 33 rfl rfl) q4 _ (Tropic.spot_intro Mist.kit q16 2 q4 33 rfl rfl) 1 2 (@Mist.Rule.log_pow q2 2)))
     have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q16 _ (@Tropic.Lin.radd _ q16 q15 _ (@Tropic.spot_intro _ q16 11 q15 33 rfl rfl) _ _ (@Tropic.spot_intro _ q16 12 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q16 10 _ 33 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.req _ q16 _ _ (@Tropic.spot_intro _ q16 12 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q16 8 _ 33 rfl rfl) (@Mist.Rule.eq_log _ q8 y))
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q16 _ _ (@Tropic.spot_intro _ q16 9 _ 33 rfl rfl) q11 _ (@Tropic.spot_intro _ q16 4 q11 33 rfl rfl) _ _ (@Tropic.spot_intro _ q16 10 _ 33 rfl rfl) rfl) _ q22
     have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q19 _ q20) _ (Tropic.Lin.rzPlus _ _ _ q21 _ q23)
     have q26 := Mist.Rule.bridge_nn q10 q9 false (Tropic.Op.maxY Mist.kit q8 q9) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q29 := fun (q25 : Tropic.Good Mist.kit false false q7) => have q27 := (Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q12) _ false (Tropic.Step.of_zero _ _ true q25) q26 :); have q28 := (@Iff.mp (Tropic.Good Mist.kit true true q12)
       (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign q12 q8 true x) q27 :); (Tropic.Step.pos_one _ q28 :)
     have q32 := fun (q30 : Tropic.Good Mist.kit false false q10) => Mist.Rule.bridge_np q10 q8 false (Tropic.Op.maxX Mist.kit q8 q9) (Tropic.Step.pos_one Mist.kit) (Tropic.Step.of_zero _ _ true q30)
     have q33 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q29 q32)
     have q34 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro Mist.kit q16 6 q13 33 rfl rfl) (Tropic.Step.of_zero Mist.kit q13 true q33)
     have q38 := @Iff.mp (q3 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q8)) (Tropic.Op.leSub Mist.kit q3 q8) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ _ P)))
     have q40 := fun (q37 : ¬Tropic.Good Mist.kit true false q8) => Mist.Rule.bridge_np q3 q8 true q38 q37 (@And.left _ _ (@Model.rho_basic _ _ P))
     have q42 := fun (q36 : ¬Tropic.Good Mist.kit true false (slack E (World.fin e))) => Mist.Rule.bridge_np q8 (slack E (World.fin e)) true (@Iff.mp _ _ (@Tropic.Op.leSub _ q8 _) (@And.left _ _ (@slack_basic E _))) q36
       (Classical.byContradiction q40)
     let q44 := Tropic.Op.mul Mist.kit (slack E (World.fin e)) q2
     have q46 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q44)) (Tropic.Op.leSub Mist.kit q3 q44) (@And.right _ _ (@delta_compare E _ P))
     have q51 := fun (q35 : Tropic.Good Mist.kit false false q14) => have q43 := (Tropic.Step.of_zero Mist.kit q2 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link _ q2 q14 1 rfl) q35) :); have q45 := (Tropic.Step.prod_sign _ _ _ q44 rfl _ _
       (Classical.byContradiction q42) q43 :); have q47 := (Tropic.Step.sign_zero Mist.kit q3 (@And.left _ _ (@Model.rho_basic _ _ P)) (Mist.Rule.bridge_nn q3 q44 true q46 q45) :); have q48 := (@Iff.mpr (Tropic.Good Mist.kit false false q7)
       (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q7 1 rfl) q47 :); have q49 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero _ _ true q48) q26 :); have q50 := (@Iff.mp
       (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign q12 q8 true x) q49 :); (Tropic.Step.pos_one _ q50 :)
     have q52 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q51 q32)
     have q53 := Tropic.Lin.ofGood _ _ _ q6 _ _ _ (Tropic.spot_intro Mist.kit q16 11 q15 33 rfl rfl) (Tropic.Step.of_zero Mist.kit q15 false q52)
     have q54 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 6))) q34 (Tropic.Pack.spot (Nat.pow 33 11)) q53
     have q55 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q24) _ q54
     let q57 := Tropic.Op.sub Mist.kit q2 q3
     have q64 := fun (q59 : Tropic.Good Mist.kit true true q3) => have q60 := (Tropic.Step.sign_zero Mist.kit q3 (@And.left _ _ (@Model.rho_basic _ _ P)) q59 :); have q61 := (@Iff.mpr (Tropic.Good Mist.kit false false q7)
       (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q7 1 rfl) q60 :); have q62 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero _ _ true q61) q26 :); have q63 := (@Iff.mp
       (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign q12 q8 true x) q62 :); (Tropic.Step.pos_one _ q63 :)
     have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q16 _ _ (@Tropic.spot_intro _ q16 3 _ 33 rfl rfl) q11 _ (@Tropic.spot_intro _ q16 4 q11 33 rfl rfl) _ _ (@Tropic.spot_intro _ q16 5 _ 33 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q16 _
       (@Tropic.Lin.radd _ q16 q13 _ (Tropic.spot_intro Mist.kit q16 6 q13 33 rfl rfl) _ _ (@Tropic.spot_intro _ q16 7 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q16 5 _ 33 rfl rfl) (@Tropic.Op.subRow _ _ _)))
     have q67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q16 _ (@Tropic.Lin.rzTimes _ q16 _ (@Tropic.Lin.rzNeg _ q16 _ q17) 2) _ (@Tropic.Lin.rzNeg _ q16 _ q18)) _ q66
     have q68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q16 q15 _ (Tropic.spot_intro Mist.kit q16 11 q15 33 rfl rfl) _ _ (@Tropic.spot_intro _ q16 12 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q16 10 _ 33 rfl rfl)
       (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.rzNeg _ q16 _ (@Tropic.Lin.req _ q16 _ _ (@Tropic.spot_intro _ q16 12 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q16 8 _ 33 rfl rfl) (@Mist.Rule.eq_log _ q8 y)))
     have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q16 _ (@Tropic.Lin.radd _ q16 _ _ (@Tropic.spot_intro _ q16 9 _ 33 rfl rfl) q11 _ (@Tropic.spot_intro _ q16 4 q11 33 rfl rfl) _ _
       (@Tropic.spot_intro _ q16 10 _ 33 rfl rfl) rfl)) _ q68
     have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q16 _ (@Tropic.Lin.req _ q16 _ _ (@Tropic.spot_intro _ q16 7 _ 33 rfl rfl) _ _ (@Tropic.spot_intro _ q16 8 _ 33 rfl rfl) (@Mist.Rule.eq_log q12 q8 x)) _
       (@Tropic.Lin.rscale _ q16 _ _ (@Tropic.spot_intro _ q16 9 _ 33 rfl rfl) q4 _ (Tropic.spot_intro Mist.kit q16 2 q4 33 rfl rfl) 1 2 (@Mist.Rule.log_pow q2 2))) _ q69
     have q71 := Tropic.Lin.ofZero _ _ true q6 _ (Tropic.Lin.rzPlus _ _ _ q67 _ q70)
     have q72 := Tropic.Lin.ofGood Mist.kit q16 true q6 false q13 (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.spot_intro Mist.kit q16 6 q13 33 rfl rfl) (Tropic.Step.of_zero Mist.kit q13 false q33)
     have q73 := Tropic.Lin.ofGood Mist.kit q16 true q6 true q15 (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.spot_intro Mist.kit q16 11 q15 33 rfl rfl) (Tropic.Step.of_zero Mist.kit q15 true q52)
     have q74 := Tropic.Lin.plus Mist.kit q16 true q6 (Tropic.Pack.spot (Nat.pow 33 6)) q72 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))) q73
     have q76 := fun (q65 : ¬Tropic.Good Mist.kit true true q6) => Tropic.Lin.finish Mist.kit q16 true q6 true (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.spot_intro Mist.kit q16 0 q6 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot
       (Nat.pow 33 2))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 3)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 1)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6))
       (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))
       (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 2)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot
       (Nat.pow 33 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))))))) (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 11))))) (Tropic.Lin.plus _ _ _ _ _ q71 _ q74) 1 (@Tropic.checked _ q16 _ 33 rfl rfl) q65
     have q78 := fun (q58 : ¬Tropic.Good Mist.kit true true q57) => Mist.Rule.bridge_s _ _ false q58 q64 (Classical.byContradiction q76)
     have q88 := fun (q82 : Tropic.Good Mist.kit true true q2) => have q83 := (Tropic.Step.prod_sign _ _ _ q44 rfl _ _ (Classical.byContradiction q42) q82 :); have q84 := (Tropic.Step.sign_zero Mist.kit q3 (@And.left _ _
       (@Model.rho_basic _ _ P)) (Mist.Rule.bridge_nn q3 q44 true q46 q83) :); have q85 := (@Iff.mpr (Tropic.Good Mist.kit false false q7) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q7 1 rfl) q84 :);
       have q86 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero _ _ true q85) q26 :); have q87 := (@Iff.mp (Tropic.Good Mist.kit true true q12) (Tropic.Good Mist.kit true true q8) (Mist.Rule.eq_sign q12 q8 true x) q86 :);
       (Tropic.Step.pos_one _ q87 :)
     have q90 := fun (q1 : ¬q2 = q3) => have q81 := (fun (q56 : Tropic.Good Mist.kit true false q57) => have q79 := (Tropic.Step.sign_zero _ _ q56 (Classical.byContradiction q78) :); have q80 := (@Iff.mpr _
       (Tropic.Good Mist.kit false false q57) (Tropic.Op.eqSub Mist.kit q2 q3) q79 :); (q1 q80 :) :);
       (Tropic.Lin.finish Mist.kit q16 true q6 false (Tropic.Pack.spot (Nat.pow 33 0)) (@Tropic.spot_intro _ _ 0 _ 33 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 0)) (Tropic.Pack.spot (Nat.pow 33 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 2)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 3)) 1)
          (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 1)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 3)) (Tropic.Pack.spot (Nat.pow 33 4)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 6)) (Tropic.Pack.spot (Nat.pow 33 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 5))))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
          (Tropic.Pack.spot (Nat.pow 33 9)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 33 2)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 9)) (Tropic.Pack.spot
          (Nat.pow 33 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 11)) (Tropic.Pack.spot (Nat.pow 33 12)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 10))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 33 12)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 33 8)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 33 6))) (Tropic.Pack.spot (Nat.pow 33 11)))) q55 1 (@Tropic.checked _ q16 _ 33 rfl rfl) (Mist.Rule.bridge_sr q2 q3 false q81 q88) :)
     exact Classical.byContradiction q90)

set_option maxHeartbeats 4000000 in
lemma chordal {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) :
    E.delta w P ^ 2 * E.delta w Q ^ 2 * w.v (E.T.x P - E.T.x Q) =
    E.delta w (P+Q) * E.delta w (P-Q) := by
  obtain ⟨z,rfl⟩ := pr_surjective P
  obtain ⟨u,rfl⟩ := pr_surjective Q
  have e := congrArg w.v (E.T.add_sigma' hp hq)
  rw [map_mul,map_mul,map_mul,map_pow,map_pow,metric,metric,metric,metric,map_add,map_sub,
    ←neg_sub (E.T.x (pr z))] at e
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe pr z
   let q3 := E.delta w q2
   let q4 := DFunLike.coe pr u
   let q5 := E.delta w q4
   let q6 := E.toModel
   let q7 := DFunLike.coe (World.v w) (Theta.x q6.T q2 - Theta.x q6.T q4)
   let q8 := q2 + q4
   let q9 := E.delta w q8
   let q10 := q2 - q4
   let q11 := E.delta w q10
   let q12 : ℝ := Tropic.Op.pow Mist.kit q3 2
   let q13 := Real.log q12
   let q14 : ℝ := Tropic.Op.pow Mist.kit q5 2
   let q15 := Real.log q14
   let q16 : ℝ := Tropic.Op.add Mist.kit q13 q15
   let q17 : ℝ := Tropic.Op.mul Mist.kit q12 q14
   let q18 := Real.log q17
   let q19 : ℝ := Tropic.Op.sub Mist.kit q16 q18
   let q20 : ℝ := Tropic.Op.add Mist.kit q18 (Real.log q7)
   let q21 : ℝ := Tropic.Op.mul Mist.kit q17 q7
   let q22 := Real.log q21
   let q23 : ℝ := Tropic.Op.sub Mist.kit q20 q22
   let q24 := Real.log q9
   let q25 := Real.log q11
   let q26 : ℝ := Tropic.Op.add Mist.kit q24 q25
   let q27 : ℝ := Tropic.Op.mul Mist.kit q9 q11
   let q28 := Real.log q27
   let q29 : ℝ := Tropic.Op.sub Mist.kit q26 q28
   let q30 : ℝ := Tropic.Op.sub Mist.kit q22 q28
   let q31 := Real.exp (E.logN w q8)
   let q32 : ℝ := Tropic.Op.add Mist.kit q24 (Real.log q31)
   let q33 : ℝ := Tropic.Op.mul Mist.kit q9 q31
   let q34 := Real.log q33
   let q35 : ℝ := Tropic.Op.sub Mist.kit q32 q34
   let q36 := Real.exp (E.logN w (q2 - q4))
   let q37 : ℝ := Tropic.Op.add Mist.kit q25 (Real.log q36)
   let q38 : ℝ := Tropic.Op.mul Mist.kit q11 q36
   let q39 := Real.log q38
   let q40 : ℝ := Tropic.Op.sub Mist.kit q37 q39
   let q41 : ℝ := Tropic.Op.mul Mist.kit q33 q38
   let q42 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q34 q39) (Real.log q41)
   let q43 := Real.exp (E.logN w q2)
   let q44 : ℝ := Tropic.Op.mul Mist.kit q3 q43
   let q45 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q43)) (Real.log q44)
   let q46 : ℝ := Tropic.Op.pow Mist.kit q44 2
   let q47 := Real.exp (E.logN w q4)
   let q48 : ℝ := Tropic.Op.mul Mist.kit q5 q47
   let q49 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q47)) (Real.log q48)
   let q50 : ℝ := Tropic.Op.pow Mist.kit q48 2
   let q51 : ℝ := Tropic.Op.add Mist.kit (Real.log q46) (Real.log q50)
   let q52 : ℝ := Tropic.Op.mul Mist.kit q46 q50
   let q53 := Real.log q52
   let q54 : ℝ := Tropic.Op.sub Mist.kit q51 q53
   let q55 := Theta.x q6.T q2 - Theta.x q6.T q4
   let q56 := -q55
   let q57 := DFunLike.coe (World.v w) q56
   let q58 : ℝ := Tropic.Op.mul Mist.kit q52 q57
   let q59 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q53 (Real.log q57)) (Real.log q58)
   let q60 : (Tropic.Basis Mist.kit) := { base := 131, env := Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q13) (Tropic.fork Mist.kit 1 (fun h =>
                                            Real.log q3) fun h => q15)) (Tropic.fork Mist.kit 3 (fun h => Real.log q5) (Tropic.fork Mist.kit 4 (fun h => q16) fun h => q19))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q18)
                                            (Tropic.fork Mist.kit 7 (fun h => Real.log q7) fun h => q20)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q23) fun h => q22) (Tropic.fork Mist.kit 11 (fun h => q24) fun h => q25))))
                                            (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13 (fun h => q26) (Tropic.fork Mist.kit 14 (fun h => q29) fun h => q28)) (Tropic.fork Mist.kit 16 (fun h => q30)
                                            (Tropic.fork Mist.kit 17 (fun h => Real.log q31) fun h => E.logN w q8))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => q32) (Tropic.fork Mist.kit 20 (fun h => q35) fun h => q34))
                                            (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Real.log q36) fun h => E.logN w (q2 - q4)) (Tropic.fork Mist.kit 24 (fun h => q37) fun h => q40))))) (Tropic.fork Mist.kit 38
     (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 28 (Tropic.fork Mist.kit 26 (fun h => q39) (Tropic.fork Mist.kit 27 (fun h => Tropic.Op.add Mist.kit q34 q39) fun h => q42)) (Tropic.fork Mist.kit 29 (fun h => Real.log q41)
     (Tropic.fork Mist.kit 30 (fun h => Real.log q43) fun h => E.logN w q2))) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log q43)) (Tropic.fork Mist.kit 33 (fun h => q45) fun h =>
     Real.log q44)) (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 35 (fun h => Real.log q46) fun h => Real.log q47) (Tropic.fork Mist.kit 37 (fun h => E.logN w q4) fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q47)))))
     (Tropic.fork Mist.kit 44 (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 39 (fun h => q49) (Tropic.fork Mist.kit 40 (fun h => Real.log q48) fun h => Real.log q50)) (Tropic.fork Mist.kit 42 (fun h => q51) (Tropic.fork Mist.kit 43
     (fun h => q54) fun h => q53))) (Tropic.fork Mist.kit 47 (Tropic.fork Mist.kit 45 (fun h => Real.log q57) (Tropic.fork Mist.kit 46 (fun h => Tropic.Op.add Mist.kit q53 (Real.log q57)) fun h => q59)) (Tropic.fork Mist.kit 49
     (Tropic.fork Mist.kit 48 (fun h => Real.log q58) fun h => Tropic.Op.add Mist.kit (E.logN w q8) (E.logN w (q2 - q4))) (Tropic.fork Mist.kit 50 (fun h => Tropic.Op.add Mist.kit (E.logN w q2) (E.logN w q4)) fun h => Tropic.Op.mul Mist.kit
     (Mist.Rule.nat 2) (Tropic.Op.add Mist.kit (E.logN w q2) (E.logN w q4))))))) }
   have q61 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q60 0 q13 131 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q60 2 q15 131 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q60 4 q16 131 rfl rfl) (@Eq.refl ℝ q16)
   have q62 := Tropic.Lin.radd Mist.kit q60 q19 (Tropic.Pack.spot (Nat.pow 131 5)) (Tropic.spot_intro Mist.kit q60 5 q19 131 rfl rfl) q18 (Tropic.Pack.spot (Nat.pow 131 6)) (Tropic.spot_intro Mist.kit q60 6 q18 131 rfl rfl) q16
     (Tropic.Pack.spot (Nat.pow 131 4)) (Tropic.spot_intro Mist.kit q60 4 q16 131 rfl rfl) (Tropic.Op.subRow Mist.kit q16 q18)
   have q63 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q61) _ q62
   have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 131 rfl rfl) 1 2 (@Mist.Rule.log_pow q3 2)) _ (@Tropic.Lin.rscale _ _ _ _
     (@Tropic.spot_intro _ _ 2 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 131 rfl rfl) 1 2 (@Mist.Rule.log_pow q5 2))) _ q63
   have q65 := Tropic.spot_intro Mist.kit q60 10 q22 131 rfl rfl
   have q66 := Tropic.Lin.radd Mist.kit q60 q23 (Tropic.Pack.spot (Nat.pow 131 9)) (Tropic.spot_intro Mist.kit q60 9 q23 131 rfl rfl) q22 (Tropic.Pack.spot (Nat.pow 131 10)) q65 q20 (Tropic.Pack.spot (Nat.pow 131 8))
     (Tropic.spot_intro Mist.kit q60 8 q20 131 rfl rfl) (Tropic.Op.subRow Mist.kit q20 q22)
   have q67 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q60 q18 _ (Tropic.spot_intro Mist.kit q60 6 q18 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 7 _ 131 rfl rfl) q20 _ (Tropic.spot_intro Mist.kit q60 8 q20 131 rfl rfl) rfl)
   have q68 := Tropic.spot_intro Mist.kit q60 11 q24 131 rfl rfl
   have q69 := Tropic.spot_intro Mist.kit q60 12 q25 131 rfl rfl
   have q70 := Tropic.spot_intro Mist.kit q60 13 q26 131 rfl rfl
   have q71 := Tropic.spot_intro Mist.kit q60 14 q29 131 rfl rfl
   have q72 := Tropic.spot_intro Mist.kit q60 15 q28 131 rfl rfl
   have q73 := Tropic.Lin.radd Mist.kit q60 q29 (Tropic.Pack.spot (Nat.pow 131 14)) q71 q28 (Tropic.Pack.spot (Nat.pow 131 15)) q72 q26 (Tropic.Pack.spot (Nat.pow 131 13)) q70 (Tropic.Op.subRow Mist.kit q26 q28)
   have q74 := Tropic.Lin.rzNeg Mist.kit q60 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 14)) (Tropic.Pack.spot (Nat.pow 131 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 13)))) q73
   have q75 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q68 _ _ q69 _ _ q70 rfl) _ q74
   have q76 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q67 _ q66) _ q75
   have q77 := Tropic.spot_intro Mist.kit q60 20 q35 131 rfl rfl
   have q78 := Tropic.spot_intro Mist.kit q60 21 q34 131 rfl rfl
   have q79 := Tropic.spot_intro Mist.kit q60 19 q32 131 rfl rfl
   have q80 := Tropic.Lin.radd Mist.kit q60 q35 (Tropic.Pack.spot (Nat.pow 131 20)) q77 q34 (Tropic.Pack.spot (Nat.pow 131 21)) q78 q32 (Tropic.Pack.spot (Nat.pow 131 19)) q79 (Tropic.Op.subRow Mist.kit q32 q34)
   have q81 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q60 q24 _ q68 _ _ (@Tropic.spot_intro _ q60 17 _ 131 rfl rfl) q32 _ q79 rfl)
   have q82 := Tropic.spot_intro Mist.kit q60 16 q30 131 rfl rfl
   have q83 := Tropic.Lin.radd _ _ _ _ q82 _ _ q72 _ _ q65 (Tropic.Op.subRow Mist.kit q22 q28)
   have q84 := Tropic.Lin.rzPlus _ _ _ q83 _ (@Tropic.Lin.req _ q60 _ _ (@Tropic.spot_intro _ q60 17 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 18 _ 131 rfl rfl) (@Real.log_exp _))
   have q85 := Tropic.Lin.rzPlus _ _ _ q84 _ (Tropic.Lin.rzPlus _ _ _ q81 _ q80)
   have q86 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q60 _ _ (@Tropic.spot_intro _ q60 22 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 23 _ 131 rfl rfl) (@Real.log_exp _)) _ (@Tropic.Lin.rzNeg _ q60 _
     (@Tropic.Lin.radd _ q60 q25 _ q69 _ _ (@Tropic.spot_intro _ q60 22 _ 131 rfl rfl) q37 _ (@Tropic.spot_intro _ q60 24 q37 131 rfl rfl) rfl))
   have q87 := Tropic.spot_intro Mist.kit q60 25 q40 131 rfl rfl
   have q88 := Tropic.spot_intro Mist.kit q60 26 q39 131 rfl rfl
   have q89 := Tropic.spot_intro Mist.kit q60 24 q37 131 rfl rfl
   have q90 := Tropic.Lin.radd Mist.kit q60 q40 (Tropic.Pack.spot (Nat.pow 131 25)) q87 q39 (Tropic.Pack.spot (Nat.pow 131 26)) q88 q37 (Tropic.Pack.spot (Nat.pow 131 24)) q89 (Tropic.Op.subRow Mist.kit q37 q39)
   have q91 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.radd _ q60 q34 _ q78 q39 _ q88 _ _ (@Tropic.spot_intro _ q60 27 _ 131 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q60 q42 _
     (@Tropic.spot_intro _ q60 28 q42 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 29 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 27 _ 131 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q92 := Tropic.Lin.rzPlus Mist.kit q60 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 25)) (Tropic.Pack.spot (Nat.pow 131 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 24)))) q90 (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 21)) (Tropic.Pack.spot (Nat.pow 131 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 27))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 131 28)) (Tropic.Pack.spot (Nat.pow 131 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 27))))) q91
   have q93 := Tropic.Lin.rzPlus _ _ _ q85 _ (Tropic.Lin.rzPlus _ _ _ q86 _ q92)
   have q94 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q64 _ q76) _ q93
   have q95 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.req _ q60 _ _ (@Tropic.spot_intro _ q60 30 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 31 _ 131 rfl rfl) (@Real.log_exp _))) 2
   have q96 := Tropic.Lin.rzPlus _ _ _ q95 _ (@Tropic.Lin.rzTimes _ q60 _ (@Tropic.Lin.radd _ q60 _ _ (@Tropic.spot_intro _ q60 1 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 30 _ 131 rfl rfl) _ _
     (@Tropic.spot_intro _ q60 32 _ 131 rfl rfl) rfl) 2)
   have q97 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.radd _ q60 q45 _ (@Tropic.spot_intro _ q60 33 q45 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 34 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 32 _ 131 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) 2
   have q98 := Tropic.Lin.rzPlus _ _ _ q97 _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.rscale _ q60 _ _ (@Tropic.spot_intro _ q60 35 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 34 _ 131 rfl rfl) 1 2 (@Mist.Rule.log_pow q44 2)))
   have q99 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.req _ q60 _ _ (@Tropic.spot_intro _ q60 36 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 37 _ 131 rfl rfl) (@Real.log_exp _))) 2
   have q100 := Tropic.Lin.rzPlus _ _ _ q99 _ (@Tropic.Lin.rzTimes _ q60 _ (@Tropic.Lin.radd _ q60 _ _ (@Tropic.spot_intro _ q60 3 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 36 _ 131 rfl rfl) _ _
     (@Tropic.spot_intro _ q60 38 _ 131 rfl rfl) rfl) 2)
   have q101 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.radd _ q60 q49 _ (@Tropic.spot_intro _ q60 39 q49 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 40 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 38 _ 131 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) 2
   have q102 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.rscale _ q60 _ _ (@Tropic.spot_intro _ q60 41 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 40 _ 131 rfl rfl) 1 2 (@Mist.Rule.log_pow q48 2))) _
     (@Tropic.Lin.radd _ q60 _ _ (@Tropic.spot_intro _ q60 35 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 41 _ 131 rfl rfl) q51 _ (@Tropic.spot_intro _ q60 42 q51 131 rfl rfl) rfl)
   have q103 := Tropic.Lin.rzPlus _ _ _ q100 _ (Tropic.Lin.rzPlus _ _ _ q101 _ q102)
   have q104 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q96 _ q98) _ q103
   have q105 := Tropic.spot_intro Mist.kit q60 43 q54 131 rfl rfl
   have q106 := Tropic.spot_intro Mist.kit q60 44 q53 131 rfl rfl
   have q107 := Tropic.spot_intro Mist.kit q60 42 q51 131 rfl rfl
   have q108 := Tropic.Lin.radd Mist.kit q60 q54 (Tropic.Pack.spot (Nat.pow 131 43)) q105 q53 (Tropic.Pack.spot (Nat.pow 131 44)) q106 q51 (Tropic.Pack.spot (Nat.pow 131 42)) q107 (Tropic.Op.subRow Mist.kit q51 q53)
   have q109 := Tropic.Lin.rzNeg Mist.kit q60 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 43)) (Tropic.Pack.spot (Nat.pow 131 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 42)))) q108
   have q110 := Tropic.Lin.radd _ _ _ _ q106 _ _ (@Tropic.spot_intro _ q60 45 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 46 _ 131 rfl rfl) rfl
   have q111 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.radd _ q60 q59 _ (@Tropic.spot_intro _ q60 47 q59 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 48 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 46 _ 131 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.req _ q60 _ _ (@Tropic.spot_intro _ q60 29 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 48 _ 131 rfl rfl) (@Mist.Rule.eq_log q41 q58 e)))
   have q112 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q109 _ q110) _ q111
   have q113 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.radd _ q60 _ _ (@Tropic.spot_intro _ q60 31 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 37 _ 131 rfl rfl) _ _
     (@Tropic.spot_intro _ q60 50 _ 131 rfl rfl) rfl)) 2
   have q114 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q60 _ _ (@Tropic.spot_intro _ q60 18 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 23 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 49 _ 131 rfl rfl) rfl) _ q113
   have q115 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q60 _ _ (@Tropic.spot_intro _ q60 45 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 7 _ 131 rfl rfl) (@Mist.Rule.eq_log q57 q7 (@Mist.Abs.neg _ _ _ q55)))
   have q116 := Tropic.Lin.rzPlus _ _ _ q115 _ (@Tropic.Lin.rzPlus _ q60 _ (@Tropic.Lin.rscale _ q60 _ _ (@Tropic.spot_intro _ q60 51 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 50 _ 131 rfl rfl) 1 2 (@Mist.Rule.scaleLeft _ _ 2 rfl)) _
     (@Tropic.Lin.req _ q60 _ _ (@Tropic.spot_intro _ q60 49 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 51 _ 131 rfl rfl) (@quadratic E w q2 q4)))
   have q117 := Tropic.Lin.rzPlus _ _ _ q112 _ (Tropic.Lin.rzPlus _ _ _ q114 _ q116)
   have q118 := Tropic.Lin.rzPlus _ _ _ q94 _ (Tropic.Lin.rzPlus _ _ _ q104 _ q117)
   let q122 : ℝ := Tropic.Op.sub Mist.kit q21 q27
   have q124 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.rscale _ q60 q13 _ (Tropic.spot_intro Mist.kit q60 0 q13 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 1 _ 131 rfl rfl) 1 2 (@Mist.Rule.log_pow q3 2))) _
     (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.rscale _ q60 q15 _ (Tropic.spot_intro Mist.kit q60 2 q15 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 3 _ 131 rfl rfl) 1 2 (@Mist.Rule.log_pow q5 2)))
   have q125 := Tropic.Lin.rzPlus _ _ _ q124 _ (@Tropic.Lin.rzPlus _ q60 _ q61 _ (@Tropic.Lin.rzNeg _ q60 _ q62))
   have q126 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q60 _ (@Tropic.Lin.radd _ q60 q18 _ (Tropic.spot_intro Mist.kit q60 6 q18 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 7 _ 131 rfl rfl) q20 _
     (Tropic.spot_intro Mist.kit q60 8 q20 131 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q60 _ q66)) _ (@Tropic.Lin.rzPlus _ q60 _ (@Tropic.Lin.rzNeg _ q60 _ (Tropic.Lin.radd _ _ _ _ q68 _ _ q69 _ _ q70 rfl)) _ q73)
   have q127 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q60 _ q83) _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.req _ q60 _ _ (@Tropic.spot_intro _ q60 17 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 18 _ 131 rfl rfl) (@Real.log_exp _)))
   have q128 := Tropic.Lin.rzPlus _ _ _ q127 _ (@Tropic.Lin.rzPlus _ q60 _ (@Tropic.Lin.radd _ q60 q24 _ q68 _ _ (@Tropic.spot_intro _ q60 17 _ 131 rfl rfl) q32 _ q79 rfl) _ (@Tropic.Lin.rzNeg _ q60 _ q80))
   have q129 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.req _ q60 _ _ (@Tropic.spot_intro _ q60 22 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 23 _ 131 rfl rfl) (@Real.log_exp _))) _
     (@Tropic.Lin.radd _ q60 q25 _ q69 _ _ (@Tropic.spot_intro _ q60 22 _ 131 rfl rfl) q37 _ q89 rfl)
   have q130 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q60 q34 _ q78 q39 _ q88 _ _ (@Tropic.spot_intro _ q60 27 _ 131 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.radd _ q60 q42 _
     (@Tropic.spot_intro _ q60 28 q42 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 29 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 27 _ 131 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q131 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q60 _ q90) _ q130
   have q132 := Tropic.Lin.rzPlus _ _ _ q128 _ (Tropic.Lin.rzPlus _ _ _ q129 _ q131)
   have q133 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q125 _ q126) _ q132
   have q134 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.radd _ q60 _ _ (@Tropic.spot_intro _ q60 1 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 30 _ 131 rfl rfl) _ _
     (@Tropic.spot_intro _ q60 32 _ 131 rfl rfl) rfl)) 2
   have q135 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q60 _ (@Tropic.Lin.req _ q60 _ _ (@Tropic.spot_intro _ q60 30 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 31 _ 131 rfl rfl) (@Real.log_exp _)) 2) _ q134
   have q136 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q60 _ (@Tropic.Lin.radd _ q60 q45 _ (@Tropic.spot_intro _ q60 33 q45 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 34 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 32 _ 131 rfl rfl)
     (@Tropic.Op.subRow _ _ _)) 2) _ (@Tropic.Lin.rscale _ q60 _ _ (@Tropic.spot_intro _ q60 35 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 34 _ 131 rfl rfl) 1 2 (@Mist.Rule.log_pow q44 2))
   have q137 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.radd _ q60 _ _ (@Tropic.spot_intro _ q60 3 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 36 _ 131 rfl rfl) _ _
     (@Tropic.spot_intro _ q60 38 _ 131 rfl rfl) rfl)) 2
   have q138 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q60 _ (@Tropic.Lin.req _ q60 _ _ (@Tropic.spot_intro _ q60 36 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 37 _ 131 rfl rfl) (@Real.log_exp _)) 2) _ q137
   have q139 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ q60 _ _ (@Tropic.spot_intro _ q60 41 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 40 _ 131 rfl rfl) 1 2 (@Mist.Rule.log_pow q48 2)) _ (@Tropic.Lin.rzNeg _ q60 _
     (@Tropic.Lin.radd _ q60 _ _ (@Tropic.spot_intro _ q60 35 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 41 _ 131 rfl rfl) q51 _ q107 rfl))
   have q140 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q60 _ (@Tropic.Lin.radd _ q60 q49 _ (@Tropic.spot_intro _ q60 39 q49 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 40 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 38 _ 131 rfl rfl)
     (@Tropic.Op.subRow _ _ _)) 2) _ q139
   have q141 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q135 _ q136) _ (Tropic.Lin.rzPlus _ _ _ q138 _ q140)
   have q142 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q60 _ q108 _ (@Tropic.Lin.rzNeg _ q60 _ q110)) _ (@Tropic.Lin.rzPlus _ q60 _ (@Tropic.Lin.radd _ q60 q59 _ (@Tropic.spot_intro _ q60 47 q59 131 rfl rfl) _ _
     (@Tropic.spot_intro _ q60 48 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 46 _ 131 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.req _ q60 _ _ (@Tropic.spot_intro _ q60 29 _ 131 rfl rfl) _ _
     (@Tropic.spot_intro _ q60 48 _ 131 rfl rfl) (@Mist.Rule.eq_log q41 q58 e)))
   have q143 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.radd _ q60 _ _ (@Tropic.spot_intro _ q60 18 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 23 _ 131 rfl rfl) _ _
     (@Tropic.spot_intro _ q60 49 _ 131 rfl rfl) rfl)) _ (@Tropic.Lin.rzTimes _ q60 _ (@Tropic.Lin.radd _ q60 _ _ (@Tropic.spot_intro _ q60 31 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 37 _ 131 rfl rfl) _ _
     (@Tropic.spot_intro _ q60 50 _ 131 rfl rfl) rfl) 2)
   have q144 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.rscale _ q60 _ _ (@Tropic.spot_intro _ q60 51 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 50 _ 131 rfl rfl) 1 2 (@Mist.Rule.scaleLeft _ _ 2 rfl))) _
     (@Tropic.Lin.rzNeg _ q60 _ (@Tropic.Lin.req _ q60 _ _ (@Tropic.spot_intro _ q60 49 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 51 _ 131 rfl rfl) (@quadratic E w q2 q4)))
   have q145 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q60 _ _ (@Tropic.spot_intro _ q60 45 _ 131 rfl rfl) _ _ (@Tropic.spot_intro _ q60 7 _ 131 rfl rfl) (@Mist.Rule.eq_log q57 q7 (@Mist.Abs.neg _ _ _ q55))) _ q144
   have q146 := Tropic.Lin.rzPlus _ _ _ q142 _ (Tropic.Lin.rzPlus _ _ _ q143 _ q145)
   have q147 := Tropic.Lin.rzPlus _ _ _ q133 _ (Tropic.Lin.rzPlus _ _ _ q141 _ q146)
   let q152 := slack E w
   let q153 : ℝ := Tropic.Step.one Mist.kit
   have q154 := @Iff.mp (1 ≤ q152) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q153 q152)) (Tropic.Op.leSub Mist.kit q153 q152) (And.left (slack_basic E w))
   have q156 := fun (q151 : Tropic.Good Mist.kit false false q152) => have q155 := (Mist.Rule.bridge_nn q153 q152 true q154 (Tropic.Step.of_zero Mist.kit q152 true q151) :); (Tropic.Step.pos_one _ q155 :)
   let q158 : ℝ := Tropic.Op.mul Mist.kit q152 q11
   let q159 := Model.rho q6 w q10
   have q160 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q159 q158)) (Tropic.Op.leSub Mist.kit q159 q158) (And.right (delta_compare E w q10))
   have q162 := fun (q157 : ¬Tropic.Good Mist.kit true false q158) => Mist.Rule.bridge_np q159 q158 true q160 q157 (And.left (Model.rho_basic q6 w q10))
   have q165 := @Iff.mp (q159 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q159 q153)) (Tropic.Op.leSub Mist.kit q159 q153) (@And.left _ _ (@And.right _ _ (Model.rho_basic q6 w q10)))
   have q167 := fun (q164 : ¬Tropic.Good Mist.kit true false q153) => Mist.Rule.bridge_np q159 q153 true q165 q164 (And.left (Model.rho_basic q6 w q10))
   have q169 := fun (q163 : ¬Tropic.Good Mist.kit true false q152) => Mist.Rule.bridge_np q153 q152 true q154 q163 (Classical.byContradiction q167)
   let q177 : ℝ := Tropic.Op.mul Mist.kit q152 q9
   let q178 := Model.rho q6 w q8
   have q179 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q178 q177)) (Tropic.Op.leSub Mist.kit q178 q177) (And.right (delta_compare E w q8))
   have q181 := fun (q176 : ¬Tropic.Good Mist.kit true false q177) => Mist.Rule.bridge_np q178 q177 true q179 q176 (And.left (Model.rho_basic q6 w q8))
   have q194 := fun (q149 : ¬Tropic.Good Mist.kit true false q27) => have q175 := (fun (q172 : Tropic.Good Mist.kit false false q9) => have q173 := (Tropic.Step.prod_left Mist.kit q9 q11 q27 rfl q172 :); (q149
     (Tropic.Step.of_zero Mist.kit q27 false q173) :) :); have q185 := (fun (q171 : ¬Tropic.Good Mist.kit true false q9) => have q182 := (Tropic.Step.prod_sign _ _ q9 q177 rfl _ true (Classical.byContradiction q169)
     (Tropic.Step.sign_cover _ _ q171) :); have q183 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q181) q182 :); (Tropic.Step.prod_nz Mist.kit q152 q9 q177 rfl q156 q175 q183 :) :); have q187 := (fun
     (q170 : Tropic.Good Mist.kit true false q11) => have q186 := (Tropic.Step.prod_sign _ _ _ q27 rfl _ _ (Classical.byContradiction q185) q170 :); (q149 q186 :) :); have q188 := (Tropic.Step.prod_sign _ _ q11 q158 rfl _ true
     (Classical.byContradiction q169) (Tropic.Step.sign_cover _ _ q187) :); have q189 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q162) q188 :); have q191 := (fun (q150 : ¬Tropic.Good Mist.kit false false q11) =>
     Tropic.Step.prod_nz Mist.kit q152 q11 q158 rfl q156 q150 q189 :); have q192 := (Tropic.Step.prod_right Mist.kit q9 q11 q27 rfl (Classical.byContradiction q191) :); (q149 (Tropic.Step.of_zero Mist.kit q27 false q192) :)
   have q196 := @Mist.Abs.neg ℂ Complex.instField (World.v w) q55
   have q197 := @Iff.mp (Tropic.Good Mist.kit true false q57) (Tropic.Good Mist.kit true false q7) (Mist.Rule.eq_sign q57 q7 false q196) (@And.left _ _ (@Mist.Abs.basic _ _ _ q56))
   have q211 := Tropic.Step.prod_sign _ _ _ _ rfl false false (Tropic.Step.pow_even Mist.kit q3 q12 1 rfl) (Tropic.Step.pow_even Mist.kit q5 q14 1 rfl)
   have q228 := fun (q226 : Tropic.Good Mist.kit false false q43) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q43 true q226)
   have q229 := Tropic.Step.pow_zero_link Mist.kit q44 q46 1 (@Eq.refl ℝ q46)
   have q242 := fun (q240 : Tropic.Good Mist.kit false false q47) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q47 true q240)
   have q243 := Tropic.Step.pow_zero_link Mist.kit q48 q50 1 (@Eq.refl ℝ q50)
   have q253 := Tropic.Step.prod_sign _ _ _ _ rfl false false (Tropic.Step.pow_even Mist.kit q44 q46 1 rfl) (Tropic.Step.pow_even Mist.kit q48 q50 1 rfl)
   have q254 := @Mist.Abs.basic ℂ Complex.instField (World.v w) q56
   have q255 := @And.left (0 ≤ DFunLike.coe (World.v w) q56) (DFunLike.coe (World.v w) q56 = 0 ↔ q56 = 0) q254
   have q256 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q58) false false q253 q255
   have q270 := fun (q268 : ¬Tropic.Good Mist.kit true false q31) => Mist.Rule.exp_pos _ (Tropic.Step.sign_cover _ _ q268)
   let q274 : ℝ := Tropic.Op.mul Mist.kit q152 q159
   have q276 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q11 q274)) (Tropic.Op.leSub Mist.kit q11 q274) (@And.left _ _ (delta_compare E w q10))
   have q279 := fun (q277 : ¬Tropic.Good Mist.kit true false q36) => Mist.Rule.exp_pos _ (Tropic.Step.sign_cover _ _ q277)
   have q297 := fun (q295 : Tropic.Good Mist.kit false false q36) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q36 true q295)
   have q300 := Tropic.spot_intro Mist.kit q60 28 q42 131 rfl rfl
   have q306 := Tropic.spot_intro Mist.kit q60 33 q45 131 rfl rfl
   have q313 := Tropic.spot_intro Mist.kit q60 39 q49 131 rfl rfl
   have q320 := Tropic.spot_intro Mist.kit q60 47 q59 131 rfl rfl
   have q332 := fun (q123 : ¬Tropic.Good Mist.kit true true q122) => have q200 := (fun (q148 : Tropic.Good Mist.kit false false q12) => have q195 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero Mist.kit q12 true q148)
     (Tropic.Step.pow_even Mist.kit q5 q14 1 rfl) :); have q198 := (Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q21) true _ q195 q197 :); (Mist.Rule.bridge_pn q21 q27 false q123 (Classical.byContradiction q194) q198 :) :); have q205 := (fun
     (q201 : Tropic.Good Mist.kit false false q14) => have q202 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit q3 q12 1 rfl) (Tropic.Step.of_zero Mist.kit q14 true q201) :);
     have q203 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q202 q197 :); (Mist.Rule.bridge_pn q21 q27 false q123 (Classical.byContradiction q194) q203 :) :); have q206 := (Tropic.Step.prod_nz Mist.kit q12 q14 q17
     (@Eq.refl ℝ q17) q200 q205 :); have q207 := (Tropic.Step.of_zero Mist.kit q19 false (Mist.Rule.log_mul _ _ _ rfl q206) :); have q208 := (Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro Mist.kit q60 5 q19 131 rfl rfl) q207 :);
     have q209 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q30 _ q147) (Tropic.Pack.spot (Nat.pow 131 5)) q208 :); have q214 := (fun (q210 : Tropic.Good Mist.kit false false q7) =>
     have q212 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q211 (Tropic.Step.of_zero Mist.kit q7 true q210) :); (Mist.Rule.bridge_pn q21 q27 false q123 (Classical.byContradiction q194) q212 :) :);
     have q215 := (Tropic.Step.prod_nz Mist.kit q17 q7 q21 (@Eq.refl ℝ q21) q206 q214 :); have q216 := (Tropic.Step.of_zero Mist.kit q23 false (Mist.Rule.log_mul _ _ _ rfl q215) :); have q217 := (Tropic.Lin.ofGood _ _ _ q30 _ _ _
     (Tropic.spot_intro Mist.kit q60 9 q23 131 rfl rfl) q216 :); have q225 := (fun (q220 : Tropic.Good Mist.kit false false q3) => have q221 := (@Iff.mpr (Tropic.Good Mist.kit false false q12) (Tropic.Good Mist.kit false false q3)
     (Tropic.Step.pow_zero_link Mist.kit q3 q12 1 rfl) q220 :); have q222 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero Mist.kit q12 true q221) (Tropic.Step.pow_even Mist.kit q5 q14 1 rfl) :);
     have q223 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q222 q197 :); (Mist.Rule.bridge_pn q21 q27 false q123 (Classical.byContradiction q194) q223 :) :); have q232 := (fun (q219 : Tropic.Good Mist.kit false false q46) =>
     have q230 := (@Iff.mp (Tropic.Good Mist.kit false false q46) (Tropic.Good Mist.kit false false q44) q229 q219 :); (Tropic.Step.prod_nz Mist.kit q3 q43 q44 (@Eq.refl ℝ q44) q225 q228 q230 :) :); have q239 := (fun
     (q234 : Tropic.Good Mist.kit false false q5) => have q235 := (@Iff.mpr (Tropic.Good Mist.kit false false q14) (Tropic.Good Mist.kit false false q5) (Tropic.Step.pow_zero_link Mist.kit q5 q14 1 rfl) q234 :);
     have q236 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit q3 q12 1 rfl) (Tropic.Step.of_zero Mist.kit q14 true q235) :); have q237 := (Tropic.Step.prod_sign _ _ _ _ rfl true _ q236 q197 :);
     (Mist.Rule.bridge_pn q21 q27 false q123 (Classical.byContradiction q194) q237 :) :); have q246 := (fun (q233 : Tropic.Good Mist.kit false false q50) => have q244 := (@Iff.mp (Tropic.Good Mist.kit false false q50)
     (Tropic.Good Mist.kit false false q48) q243 q233 :); (Tropic.Step.prod_nz Mist.kit q5 q47 q48 (@Eq.refl ℝ q48) q239 q242 q244 :) :); have q247 := (Tropic.Step.prod_nz Mist.kit q46 q50 q52 (@Eq.refl ℝ q52) q232 q246 :);
     have q252 := (fun (q248 : Tropic.Good Mist.kit false false q57) => have q249 := (@Iff.mp (Tropic.Good Mist.kit true true q57) (Tropic.Good Mist.kit true true q7) (Mist.Rule.eq_sign _ _ true q196)
     (Tropic.Step.of_zero Mist.kit q57 true q248) :); have q250 := (Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q21) false _ q211 q249 :); (Mist.Rule.bridge_pn q21 q27 false q123 (Classical.byContradiction q194) q250 :) :); have q261 := (fun
     (q218 : Tropic.Good Mist.kit false false q9) => have q257 := (Tropic.Step.prod_left Mist.kit q9 q31 q33 rfl q218 :); have q258 := (Tropic.Step.prod_left Mist.kit q33 q38 q41 (@Eq.refl ℝ q41) q257 :); have q259 := (@Iff.mp
     (Tropic.Good Mist.kit true true q41) (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true e) (Tropic.Step.of_zero Mist.kit q41 true q258) :); (Tropic.Step.prod_nz Mist.kit q52 q57 q58 (@Eq.refl ℝ q58) q247 q252
     (Tropic.Step.sign_zero _ _ q256 q259) :) :); have q267 := (fun (q263 : ¬Tropic.Good Mist.kit true false q9) => have q264 := (Tropic.Step.prod_sign _ _ q9 q177 rfl _ true (Classical.byContradiction q169)
     (Tropic.Step.sign_cover _ _ q263) :); have q265 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q181) q264 :); (Tropic.Step.prod_nz Mist.kit q152 q9 q177 rfl q156 q261 q265 :) :);
     have q271 := (Tropic.Step.prod_sign _ _ _ q33 rfl _ _ (Classical.byContradiction q267) (Classical.byContradiction q270) :); have q284 := (fun (q262 : Tropic.Good Mist.kit false false q11) =>
     have q272 := (Tropic.Step.prod_right Mist.kit q152 q11 q158 rfl q262 :); have q273 := (Mist.Rule.bridge_nn q159 q158 true q160 (Tropic.Step.of_zero Mist.kit q158 true q272) :);
     have q275 := (Tropic.Step.prod_sign Mist.kit q152 q159 q274 (@Eq.refl ℝ q274) false true (Classical.byContradiction q169) q273 :); have q280 := (Tropic.Step.prod_sign Mist.kit q11 q36 q38 (@Eq.refl ℝ q38) true false
     (Mist.Rule.bridge_nn q11 q274 true q276 q275) (Classical.byContradiction q279) :); have q281 := (Tropic.Step.prod_sign _ _ _ _ rfl false true q271 q280 :); have q282 := (@Iff.mp (Tropic.Good Mist.kit true true q41)
     (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true e) q281 :); (Tropic.Step.prod_nz Mist.kit q52 q57 q58 (@Eq.refl ℝ q58) q247 q252 (Tropic.Step.sign_zero _ _ q256 q282) :) :);
     have q285 := (Tropic.Step.prod_nz Mist.kit q9 q11 q27 rfl q261 q284 :); have q286 := (Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q285) :); have q291 := (fun (q287 : Tropic.Good Mist.kit false false q33) =>
     have q288 := (Tropic.Step.prod_left Mist.kit q33 q38 q41 (@Eq.refl ℝ q41) q287 :); have q289 := (@Iff.mp (Tropic.Good Mist.kit true true q41) (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true e)
     (Tropic.Step.of_zero Mist.kit q41 true q288) :); (Tropic.Step.prod_nz Mist.kit q52 q57 q58 (@Eq.refl ℝ q58) q247 q252 (Tropic.Step.sign_zero _ _ q256 q289) :) :); have q292 := (Tropic.Step.of_zero Mist.kit q35 false
     (Mist.Rule.log_mul _ _ _ rfl q291) :); have q293 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 14))) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q71 q286) (Tropic.Pack.spot (Nat.pow 131 20))
     (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q77 q292) :); have q294 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 131 9)) q217 _ q293 :); have q298 := (Tropic.Step.prod_nz Mist.kit q11 q36 q38 rfl q284 q297 :);
     have q299 := (Tropic.Step.of_zero Mist.kit q40 false (Mist.Rule.log_mul _ _ _ rfl q298) :); have q304 := (fun (q301 : Tropic.Good Mist.kit false false q41) => have q302 := (@Iff.mp (Tropic.Good Mist.kit true true q41)
     (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true e) (Tropic.Step.of_zero Mist.kit q41 true q301) :); (Tropic.Step.prod_nz Mist.kit q52 q57 q58 (@Eq.refl ℝ q58) q247 q252 (Tropic.Step.sign_zero _ _ q256 q302) :) :);
     have q305 := (Tropic.Step.of_zero Mist.kit q42 false (Mist.Rule.log_mul _ _ _ rfl q304) :); have q307 := (Tropic.Step.prod_nz Mist.kit q3 q43 q44 rfl q225 q228 :); have q308 := (Tropic.Step.of_zero Mist.kit q45 true
     (Mist.Rule.log_mul _ _ _ rfl q307) :); have q309 := (Tropic.Lin.ofGood Mist.kit q60 true q30 true q45 (Tropic.Pack.spot (Nat.pow 131 33)) q306 q308 :); have q310 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 131 33))) q309 2 :); have q311 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 131 28)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q300 q305) _ q310 :); have q312 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 131 25))
     (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q87 q299) _ q311 :); have q314 := (Tropic.Step.prod_nz Mist.kit q5 q47 q48 rfl q239 q242 :); have q315 := (Tropic.Step.of_zero Mist.kit q49 true (Mist.Rule.log_mul _ _ _ rfl q314) :);
     have q316 := (Tropic.Lin.ofGood Mist.kit q60 true q30 true q49 (Tropic.Pack.spot (Nat.pow 131 39)) q313 q315 :); have q317 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 39))) q316 2 :);
     have q318 := (Tropic.Step.of_zero Mist.kit q54 true (Mist.Rule.log_mul _ _ _ rfl q247) :); have q319 := (Tropic.Lin.ofGood Mist.kit q60 true q30 true q54 (Tropic.Pack.spot (Nat.pow 131 43)) q105 q318 :);
     have q321 := (Tropic.Step.prod_nz Mist.kit q52 q57 q58 (@Eq.refl ℝ q58) q247 q252 :); have q322 := (Tropic.Step.of_zero Mist.kit q59 true (Mist.Rule.log_mul _ _ _ rfl q321) :);
     have q323 := (Tropic.Lin.ofGood Mist.kit q60 true q30 true q59 (Tropic.Pack.spot (Nat.pow 131 47)) q320 q322 :); have q324 := (Tropic.Lin.plus Mist.kit q60 true q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 43))) q319
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 47))) q323 :); have q325 := (Tropic.Lin.plus _ _ _ _ _ q312 _ (Tropic.Lin.plus _ _ _ _ _ q317 _ q324) :); have q326 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q209 _ q294) _ q325 :); have q330 := (fun (q327 : Tropic.Good Mist.kit true true q27) => have q328 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q194) q327 :);
     (Tropic.Step.prod_nz Mist.kit q9 q11 q27 rfl q261 q284 q328 :) :); (Tropic.Lin.finish Mist.kit q60 true q30 true (Tropic.Pack.spot (Nat.pow 131 16)) q82 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 0)) 1)
                                                                           (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 1)) 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                                           (Nat.pow 131 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 3)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 131 0)) (Tropic.Pack.spot (Nat.pow 131 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 5)) (Tropic.Pack.spot (Nat.pow 131 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 4))))))) (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 6)) (Tropic.Pack.spot (Nat.pow 131 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 131 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 9)) (Tropic.Pack.spot (Nat.pow 131 10))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 131 8)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 11)) (Tropic.Pack.spot
                                                                           (Nat.pow 131 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 14)) (Tropic.Pack.spot
                                                                           (Nat.pow 131 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 13))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 16)) (Tropic.Pack.spot (Nat.pow 131 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 10)))))
                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 11)) (Tropic.Pack.spot (Nat.pow 131 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 19)))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 20)) (Tropic.Pack.spot (Nat.pow 131 21))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 131 19))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 22)) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 131 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 12)) (Tropic.Pack.spot (Nat.pow 131 22))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 131 24))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 25)) (Tropic.Pack.spot
                                                                           (Nat.pow 131 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 24))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 21))
                                                                           (Tropic.Pack.spot (Nat.pow 131 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 27)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 131 28)) (Tropic.Pack.spot (Nat.pow 131 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 27)))))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 30)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                           (Nat.pow 131 31)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 1)) (Tropic.Pack.spot
                                                                           (Nat.pow 131 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 32))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                                           (Tropic.Pack.spot (Nat.pow 131 33)) (Tropic.Pack.spot (Nat.pow 131 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 32)))) 2) (Tropic.Pack.plus
                                                                           (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 35)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 34)) 2))))) (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 36)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 37)))) 2)
                                                                           (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 3)) (Tropic.Pack.spot (Nat.pow 131 36))) (Tropic.Pack.swap
                                                                           (Tropic.Pack.spot (Nat.pow 131 38))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 39))
                                                                           (Tropic.Pack.spot (Nat.pow 131 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 38)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                           (Tropic.Pack.spot (Nat.pow 131 41)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 40)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 35)) (Tropic.Pack.spot (Nat.pow 131 41))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 42)))))))))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 43)) (Tropic.Pack.spot (Nat.pow 131 44)))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 42)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 44)) (Tropic.Pack.spot
                                                                           (Nat.pow 131 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 46)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 131 47)) (Tropic.Pack.spot (Nat.pow 131 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 46)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 29))
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 48)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                           (Nat.pow 131 18)) (Tropic.Pack.spot (Nat.pow 131 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 49))))) (Tropic.Pack.times (Tropic.Pack.plus
                                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 31)) (Tropic.Pack.spot (Nat.pow 131 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 50)))) 2))
                                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 45)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 7)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 51)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 50)) 2))))
                                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 49)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 51))))))))))) (Tropic.Pack.spot
                                                                           (Nat.pow 131 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 9)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 14))) (Tropic.Pack.spot
                                                                           (Nat.pow 131 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 25)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 28)) (Tropic.Pack.times
                                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 33))) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 39))) 2)
                                                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 47))))))) q326 0
                                                                           (@Tropic.checked _ q60 _ 131 rfl rfl) (Mist.Rule.bridge_s q21 q27 false q123 q330) :)
   have q337 := Tropic.Step.prod_sign _ _ _ _ rfl false _ q211 q197
   have q342 := fun (q340 : Tropic.Good Mist.kit false false q31) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q31 true q340)
   have q361 := @Iff.mpr (Tropic.Good Mist.kit true false q41) (Tropic.Good Mist.kit true false q58) (Mist.Rule.eq_sign _ _ false e) q256
   have q446 := fun (q1 : (¬q3 ^ 2 * q5 ^ 2 * q7 = q9 * q11 :)) => have q335 := (fun (q121 : Tropic.Good Mist.kit true false q122) => have q333 := (Tropic.Step.sign_zero _ _ q121 (Classical.byContradiction q332) :); have q334 := (@Iff.mpr _
     (Tropic.Good Mist.kit false false q122) (Tropic.Op.eqSub Mist.kit q21 q27) q333 :); (q1 q334 :) :); have q339 := (fun (q120 : Tropic.Good Mist.kit false false q9) => have q336 := (Tropic.Step.prod_left Mist.kit q9 q11 q27 rfl q120 :);
     (Mist.Rule.bridge_pn q21 q27 true q335 (Tropic.Step.of_zero Mist.kit q27 true q336) q337 :) :); have q343 := (Tropic.Step.prod_nz Mist.kit q9 q31 q33 rfl q339 q342 :); have q349 := (fun (q345 : ¬Tropic.Good Mist.kit true false q9) =>
     have q346 := (Tropic.Step.prod_sign _ _ q9 q177 rfl _ true (Classical.byContradiction q169) (Tropic.Step.sign_cover _ _ q345) :); have q347 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q181) q346 :);
     (Tropic.Step.prod_nz Mist.kit q152 q9 q177 rfl q156 q339 q347 :) :); have q354 := (fun (q344 : Tropic.Good Mist.kit false false q11) => have q350 := (Tropic.Step.prod_right Mist.kit q152 q11 q158 rfl q344 :);
     have q351 := (Mist.Rule.bridge_nn q159 q158 true q160 (Tropic.Step.of_zero Mist.kit q158 true q350) :); have q352 := (Tropic.Step.prod_sign Mist.kit q152 q159 q274 (@Eq.refl ℝ q274) false true (Classical.byContradiction q169) q351 :);
     have q353 := (Tropic.Step.prod_sign Mist.kit q9 q11 q27 (@Eq.refl ℝ q27) false true (Classical.byContradiction q349) (Mist.Rule.bridge_nn q11 q274 true q276 q352) :); (Mist.Rule.bridge_pn q21 q27 true q335 q353 q337 :) :);
     have q355 := (Tropic.Step.prod_nz Mist.kit q11 q36 q38 rfl q354 q297 :); have q363 := (fun (q119 : Tropic.Good Mist.kit false false q12) => have q356 := (Tropic.Step.prod_left Mist.kit q3 q43 q44 rfl (@Iff.mp _ _
     (Tropic.Step.pow_zero_link Mist.kit q3 q12 1 rfl) q119) :); have q357 := (@Iff.mpr (Tropic.Good Mist.kit false false q46) (Tropic.Good Mist.kit false false q44) q229 q356 :); have q358 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false
     (Tropic.Step.of_zero Mist.kit q46 true q357) (Tropic.Step.pow_even Mist.kit q48 q50 1 rfl) :); have q359 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q358 q255 :); have q360 := (@Iff.mpr (Tropic.Good Mist.kit true true q41)
     (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true e) q359 :); (Tropic.Step.prod_nz _ _ _ _ rfl q343 q355 (Tropic.Step.sign_zero _ _ q361 q360) :) :); have q371 := (fun (q364 : Tropic.Good Mist.kit false false q14) =>
     have q365 := (Tropic.Step.prod_left Mist.kit q5 q47 q48 rfl (@Iff.mp _ _ (Tropic.Step.pow_zero_link Mist.kit q5 q14 1 rfl) q364) :); have q366 := (@Iff.mpr (Tropic.Good Mist.kit false false q50)
     (Tropic.Good Mist.kit false false q48) q243 q365 :); have q367 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit q44 q46 1 rfl) (Tropic.Step.of_zero Mist.kit q50 true q366) :);
     have q368 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q367 q255 :); have q369 := (@Iff.mpr (Tropic.Good Mist.kit true true q41) (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true e) q368 :);
     (Tropic.Step.prod_nz _ _ _ _ rfl q343 q355 (Tropic.Step.sign_zero _ _ q361 q369) :) :); have q372 := (Tropic.Step.prod_nz Mist.kit q12 q14 q17 (@Eq.refl ℝ q17) q363 q371 :); have q373 := (Tropic.Step.of_zero Mist.kit q19 true
     (Mist.Rule.log_mul _ _ _ rfl q372) :); have q374 := (Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro Mist.kit q60 5 q19 131 rfl rfl) q373 :); have q375 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q30 _ q118)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 5))) q374 :); have q381 := (fun (q376 : Tropic.Good Mist.kit false false q7) => have q377 := (@Iff.mpr (Tropic.Good Mist.kit true true q57) (Tropic.Good Mist.kit true true q7)
     (Mist.Rule.eq_sign _ _ true q196) (Tropic.Step.of_zero Mist.kit q7 true q376) :); have q378 := (Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q58) false _ q253 q377 :); have q379 := (@Iff.mpr (Tropic.Good Mist.kit true true q41)
     (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true e) q378 :); (Tropic.Step.prod_nz _ _ _ _ rfl q343 q355 (Tropic.Step.sign_zero _ _ q361 q379) :) :); have q382 := (Tropic.Step.prod_nz Mist.kit q17 q7 q21
     (@Eq.refl ℝ q21) q372 q381 :); have q383 := (Tropic.Step.of_zero Mist.kit q23 true (Mist.Rule.log_mul _ _ _ rfl q382) :); have q384 := (Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro Mist.kit q60 9 q23 131 rfl rfl) q383 :);
     have q387 := (fun (q385 : Tropic.Good Mist.kit false false q27) => Mist.Rule.bridge_pn q21 q27 true q335 (Tropic.Step.of_zero Mist.kit q27 true q385) q337 :); have q388 := (Tropic.Step.of_zero Mist.kit q29 false
     (Mist.Rule.log_mul _ _ _ rfl q387) :); have q389 := (Tropic.Step.of_zero Mist.kit q35 true (Mist.Rule.log_mul _ _ _ rfl q343) :); have q390 := (Tropic.Lin.ofGood Mist.kit q60 true q30 true q35 (Tropic.Pack.spot
     (Nat.pow 131 20)) q77 q389 :); have q391 := (Tropic.Lin.plus Mist.kit q60 true q30 (Tropic.Pack.spot (Nat.pow 131 14)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q71 q388) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 20))) q390 :);
     have q392 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 9))) q384 _ q391 :); have q393 := (Tropic.Step.of_zero Mist.kit q40 true (Mist.Rule.log_mul _ _ _ rfl q355) :);
     have q394 := (Tropic.Lin.ofGood Mist.kit q60 true q30 true q40 (Tropic.Pack.spot (Nat.pow 131 25)) q87 q393 :); have q395 := (Tropic.Step.prod_nz Mist.kit q33 q38 q41 (@Eq.refl ℝ q41) q343 q355 :);
     have q396 := (Tropic.Step.of_zero Mist.kit q42 true (Mist.Rule.log_mul _ _ _ rfl q395) :); have q397 := (Tropic.Lin.ofGood Mist.kit q60 true q30 true q42 (Tropic.Pack.spot (Nat.pow 131 28)) q300 q396 :); have q404 := (fun
     (q398 : Tropic.Good Mist.kit false false q44) => have q399 := (@Iff.mpr (Tropic.Good Mist.kit false false q46) (Tropic.Good Mist.kit false false q44) q229 q398 :); have q400 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false
     (Tropic.Step.of_zero Mist.kit q46 true q399) (Tropic.Step.pow_even Mist.kit q48 q50 1 rfl) :); have q401 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q400 q255 :); have q402 := (@Iff.mpr (Tropic.Good Mist.kit true true q41)
     (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true e) q401 :); (Tropic.Step.prod_nz _ _ _ _ rfl q343 q355 (Tropic.Step.sign_zero _ _ q361 q402) :) :); have q405 := (Tropic.Step.of_zero Mist.kit q45 false
     (Mist.Rule.log_mul _ _ _ rfl q404) :); have q406 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 131 33)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q306 q405) 2 :); have q407 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 131 28))) q397 _ q406 :); have q408 := (Tropic.Lin.plus Mist.kit q60 true q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 25))) q394 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 131 28))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 33)) 2)) q407 :); have q415 := (fun (q409 : Tropic.Good Mist.kit false false q48) => have q410 := (@Iff.mpr (Tropic.Good Mist.kit false false q50)
     (Tropic.Good Mist.kit false false q48) q243 q409 :); have q411 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit q44 q46 1 rfl) (Tropic.Step.of_zero Mist.kit q50 true q410) :);
     have q412 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q411 q255 :); have q413 := (@Iff.mpr (Tropic.Good Mist.kit true true q41) (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true e) q412 :);
     (Tropic.Step.prod_nz _ _ _ _ rfl q343 q355 (Tropic.Step.sign_zero _ _ q361 q413) :) :); have q416 := (Tropic.Step.of_zero Mist.kit q49 false (Mist.Rule.log_mul _ _ _ rfl q415) :); have q417 := (Tropic.Lin.times _ _ _ _
     (Tropic.Pack.spot (Nat.pow 131 39)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q313 q416) 2 :); have q423 := (fun (q418 : Tropic.Good Mist.kit false false q46) => have q419 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false
     (Tropic.Step.of_zero Mist.kit q46 true q418) (Tropic.Step.pow_even Mist.kit q48 q50 1 rfl) :); have q420 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q419 q255 :); have q421 := (@Iff.mpr (Tropic.Good Mist.kit true true q41)
     (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true e) q420 :); (Tropic.Step.prod_nz _ _ _ _ rfl q343 q355 (Tropic.Step.sign_zero _ _ q361 q421) :) :); have q429 := (fun (q424 : Tropic.Good Mist.kit false false q50) =>
     have q425 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit q44 q46 1 rfl) (Tropic.Step.of_zero Mist.kit q50 true q424) :); have q426 := (Tropic.Step.prod_sign _ _ _ _ rfl true false q425 q255 :);
     have q427 := (@Iff.mpr (Tropic.Good Mist.kit true true q41) (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true e) q426 :); (Tropic.Step.prod_nz _ _ _ _ rfl q343 q355 (Tropic.Step.sign_zero _ _ q361 q427) :) :);
     have q430 := (Tropic.Step.prod_nz Mist.kit q46 q50 q52 (@Eq.refl ℝ q52) q423 q429 :); have q431 := (Tropic.Step.of_zero Mist.kit q54 false (Mist.Rule.log_mul _ _ _ rfl q430) :); have q436 := (fun
     (q432 : Tropic.Good Mist.kit false false q57) => have q433 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q253 (Tropic.Step.of_zero Mist.kit q57 true q432) :); have q434 := (@Iff.mpr (Tropic.Good Mist.kit true true q41)
     (Tropic.Good Mist.kit true true q58) (Mist.Rule.eq_sign _ _ true e) q433 :); (Tropic.Step.prod_nz _ _ _ _ rfl q343 q355 (Tropic.Step.sign_zero _ _ q361 q434) :) :); have q437 := (Tropic.Step.prod_nz Mist.kit q52 q57 q58
     (@Eq.refl ℝ q58) q430 q436 :); have q438 := (Tropic.Step.of_zero Mist.kit q59 false (Mist.Rule.log_mul _ _ _ rfl q437) :); have q439 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 131 43))
     (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q105 q431) (Tropic.Pack.spot (Nat.pow 131 47)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q320 q438) :); have q440 := (Tropic.Lin.plus _ _ _ _ _ q408 _ (Tropic.Lin.plus _ _ _ _ _ q417 _ q439) :);
     have q441 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q375 _ q392) _ q440 :); have q444 := (fun (q442 : Tropic.Good Mist.kit true true q21) => Tropic.Step.prod_nz Mist.kit q17 q7 q21 (@Eq.refl ℝ q21) q372 q381
     (Tropic.Step.sign_zero _ _ q337 q442) :); (Tropic.Lin.finish Mist.kit q60 true q30 false (Tropic.Pack.spot (Nat.pow 131 16)) (@Tropic.spot_intro _ _ 16 _ 131 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 0)) 1) (Tropic.Pack.swap
                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                  (Nat.pow 131 3)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 0)) (Tropic.Pack.spot (Nat.pow 131 2))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 131 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 5)) (Tropic.Pack.spot (Nat.pow 131 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 131 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 6)) (Tropic.Pack.spot (Nat.pow 131 7)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 9)) (Tropic.Pack.spot (Nat.pow 131 10))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 131 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 11)) (Tropic.Pack.spot (Nat.pow 131 12))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 131 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 14)) (Tropic.Pack.spot (Nat.pow 131 15))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 131 13)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 16)) (Tropic.Pack.spot
                                                  (Nat.pow 131 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 10)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 17)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 18)))))
                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 11)) (Tropic.Pack.spot (Nat.pow 131 17))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 131 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 20)) (Tropic.Pack.spot (Nat.pow 131 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 19))))))
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 23)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 12)) (Tropic.Pack.spot (Nat.pow 131 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 24)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 25)) (Tropic.Pack.spot (Nat.pow 131 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 24)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 21)) (Tropic.Pack.spot (Nat.pow 131 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 27))))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 28)) (Tropic.Pack.spot (Nat.pow 131 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 27))))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 30)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 31))))) 2)
                                                  (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 1)) (Tropic.Pack.spot (Nat.pow 131 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 32)))) 2))
                                                  (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 33)) (Tropic.Pack.spot (Nat.pow 131 34))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 131 32))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 35)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                  (Nat.pow 131 34)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 36)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 131 37))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 3)) (Tropic.Pack.spot (Nat.pow 131 36))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 131 38)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 39)) (Tropic.Pack.spot (Nat.pow 131 40)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 38))))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 41)) 1) (Tropic.Pack.swap
                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 40)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 35)) (Tropic.Pack.spot (Nat.pow 131 41))) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 131 42)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 43))
                                                  (Tropic.Pack.spot (Nat.pow 131 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 42))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 44)) (Tropic.Pack.spot
                                                  (Nat.pow 131 45))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 46))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 47))
                                                  (Tropic.Pack.spot (Nat.pow 131 48))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 46))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 29)) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 131 48))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 18)) (Tropic.Pack.spot (Nat.pow 131 23)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 49)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 31)) (Tropic.Pack.spot
                                                  (Nat.pow 131 37))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 50))))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 45)) (Tropic.Pack.swap
                                                  (Tropic.Pack.spot (Nat.pow 131 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 51)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                                  (Nat.pow 131 50)) 2))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 49)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 51)))))))))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 131 5)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 14)) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 131 20)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 25))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 131 28)))
                                                  (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 33)) 2))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 131 39)) 2) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 131 43))
                                                  (Tropic.Pack.spot (Nat.pow 131 47)))))) q441 0 (@Tropic.checked _ q60 _ 131 rfl rfl) (Mist.Rule.bridge_sr q21 q27 false q335 q444) :)
   exact Classical.byContradiction q446)

lemma v_psi (z u) : w.v (E.T.psi z u) =
    E.delta w (pr u + pr z) * Real.exp (E.logN w (pr u + pr z)) := by
  rw [Theta.psi,map_mul,World.v_phase,mul_one,metric,map_add]

lemma v_coeff :
    w.v (E.a:ℂ) ≤ E.slack w ∧ w.v (E.b:ℂ) ≤ E.slack w := by
  cases w with
  | fin => (set_option backward.isDefEq.respectTransparency false in
            rename_i qi1 qi2
            let q2 := DFunLike.coe (World.v (World.fin qi2)) (Int.cast E.a)
            let q3 := slack E (World.fin qi2)
            let q4 := DFunLike.coe (World.v (World.fin qi2)) (Int.cast E.b)
            let q5 := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
            let q6 := Tropic.Step.one Mist.kit
            have q7 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
            let q8 := Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q3)
            let q9 : (Tropic.Basis Mist.kit) := { base := 15, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q2)
                                                    (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)) fun h => Real.log q6))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h =>
              Tropic.Op.sub Mist.kit (Real.log (World.loss (World.fin qi2) 2)) (Real.log q3)) fun h => Real.log (World.loss (World.fin qi2) 2)) (Tropic.fork Mist.kit 7 (fun h => q8) (Tropic.fork Mist.kit 8 (fun h => Real.log q4) fun h =>
              Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q6)))) }
            have q10 := Tropic.spot_intro Mist.kit q9 1 (Real.log q3) 15 rfl rfl
            have q11 := Tropic.spot_intro Mist.kit q9 2 (Real.log q2) 15 rfl rfl
            have q12 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
            have q13 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q9 0 q5 15 rfl rfl) _ _ q10 _ _ q11 q12
            have q14 := Tropic.spot_intro Mist.kit q9 4 (Real.log q6) 15 rfl rfl
            have q15 := Tropic.spot_intro Mist.kit q9 3 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q6)) 15 rfl rfl
            have q16 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q6)
            have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q13) _ (Tropic.Lin.radd _ _ _ _ q15 _ _ q14 _ _ q11 q16)
            have q18 := Tropic.spot_intro Mist.kit q9 6 (Real.log (World.loss (World.fin qi2) 2)) 15 rfl rfl
            have q19 := @World.loss_ultra _ (@World.instUltraComplexVFin qi1 qi2) 2
            have q20 := Tropic.Lin.req _ _ _ _ q18 _ _ q14 (Mist.Rule.eq_log _ q6 q19)
            have q21 := Tropic.Op.subRow Mist.kit (Real.log (World.loss (World.fin qi2) 2)) (Real.log q3)
            have q22 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q9 5 _ 15 rfl rfl) _ _ q10 _ _ q18 q21
            have q23 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q20)
            let q26 := Tropic.Op.sub Mist.kit q4 q3
            have q27 := Tropic.spot_intro Mist.kit q9 8 (Real.log q4) 15 rfl rfl
            have q28 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q3)
            have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q9 7 q8 15 rfl rfl) _ _ q10 _ _ q27 q28
            have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q29) _ q22
            have q31 := Tropic.spot_intro Mist.kit q9 9 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q6)) 15 rfl rfl
            have q32 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q6)
            have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q31 _ _ q14 _ _ q27 q32) _ q20
            have q34 := Tropic.Lin.ofZero _ _ true q8 _ (Tropic.Lin.rzPlus _ _ _ q30 _ q33)
            have q37 := fun (q35 : Tropic.Good Mist.kit true true (World.loss (World.fin qi2) 2)) => have q36 := (@Iff.mp (Tropic.Good Mist.kit true true (World.loss (World.fin qi2) 2)) (Tropic.Good Mist.kit true true q6)
              (Mist.Rule.eq_sign _ q6 true q19) q35 :); (Tropic.Step.pos_one _ q36 :)
            have q38 := Tropic.Op.leSub Mist.kit (World.loss (World.fin qi2) 2) q3
            have q39 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (World.loss (World.fin qi2) 2) q3)) q38 (@And.right _ _ (@slack_basic E _))
            have q40 := Mist.Rule.bridge_lr (World.loss (World.fin qi2) 2) q3 false q39 q37
            have q41 := Tropic.Lin.ofGood _ _ true q8 true _ _ (@Tropic.spot_intro _ q9 5 _ 15 rfl rfl) q40
            have q45 := fun (q43 : ¬Tropic.Good Mist.kit true false q6) => Mist.Rule.bridge_np q4 q6 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q4 q6) (@Mist.Ultra.int _ _ _ (@World.instUltraComplexVFin qi1 qi2) _)) q43 (@And.left _ _
              (@Mist.Abs.basic _ _ _ _))
            have q47 := fun (q42 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q6 q3 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q3) (@And.left _ _ (@slack_basic E _))) q42 (Classical.byContradiction q45)
            have q53 := fun (q51 : Tropic.Good Mist.kit true true q3) => have q52 := (Mist.Rule.bridge_nn q6 q3 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q6 q3) (@And.left _ _ (@slack_basic E _))) q51 :); (Tropic.Step.pos_one _ q52 :)
            have q55 := fun (q25 : ¬Tropic.Good Mist.kit true true q26) => have q48 := (Mist.Rule.bridge_pn q4 q3 false q25 (Classical.byContradiction q47) :); have q49 := (Mist.Rule.bridge_lr q4 q6 false (@Iff.mp _ _
              (@Tropic.Op.leSub _ q4 q6) (@Mist.Ultra.int _ _ _ (@World.instUltraComplexVFin qi1 qi2) _)) q48 :); have q50 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q41 (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 15 9))) (Tropic.Lin.ofGood _ _ true q8 true _ _ q31 q49) :);
              (Tropic.Lin.finish Mist.kit q9 true q8 true (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.spot_intro Mist.kit q9 7 q8 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 7)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5))
                 (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 9)) (Tropic.Pack.spot (Nat.pow 15 4)))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 8)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                 (Nat.pow 15 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 9))))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q50) 0 (@Tropic.checked _ q9 _ 15 rfl rfl) (Mist.Rule.bridge_s q4 q3 false q25 q53) :)
            have q56 := @Iff.mpr _ (Tropic.Good Mist.kit true true q26) (Tropic.Op.leSub Mist.kit q4 q3) (Classical.byContradiction q55)
            have q61 := Tropic.Lin.ofGood _ _ true q5 true _ _ (@Tropic.spot_intro _ q9 5 _ 15 rfl rfl) q40
            have q65 := fun (q1 : ¬(q2 ≤ q3 ∧ q4 ≤ q3)) => have q58 := (fun (q24 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) => have q57 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3))
              (Tropic.Op.leSub Mist.kit q2 q3) q24 :); (q1 (And.intro q57 q56) :) :); have q59 := (Mist.Rule.bridge_pn q2 q3 false q58 (Classical.byContradiction q47) :); have q60 := (Mist.Rule.bridge_lr q2 q6 false (@Iff.mp _ _
              (@Tropic.Op.leSub _ q2 q6) (@Mist.Ultra.int _ _ _ (@World.instUltraComplexVFin qi1 qi2) _)) q59 :); have q62 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))
              (Tropic.Lin.ofGood _ _ true q5 true _ _ q15 q60) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))) q61 :); have q63 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q5 _ q23) _ q62 :);
              (Tropic.Lin.finish Mist.kit q9 true q5 true (Tropic.Pack.spot (Nat.pow 15 0)) (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                 (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3)) (Tropic.Pack.spot
                 (Nat.pow 15 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 5)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap
                 (Tropic.Pack.spot (Nat.pow 15 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))
                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 5))))) q63 0 (@Tropic.checked _ q9 _ 15 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q58 q53) :)
            exact Classical.byContradiction q65)
  | inf =>
    rw [slack_inf]
    have h : |(E.a:ℝ)|+|(E.b:ℝ)| ≤ E.Cgeo := by
      simpa using Nat.cast_le (α := ℝ) |>.mpr E.coeff
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1
     let q2 := E.a
     let q3 := DFunLike.coe (World.v (World.inf qi1)) (Int.cast q2)
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q5 : ℝ := Nat.cast E.Cgeo
     let q6 := max 2 q5
     let q7 := DFunLike.coe (World.v (World.inf qi1)) (Int.cast E.b)
     let q8 := Tropic.Op.sup Mist.kit (Mist.Rule.nat (nat_lit 2)) q5
     let q9 := Tropic.Op.sup Mist.kit (@Int.cast Real Real.instIntCast q2) (Tropic.Op.neg Mist.kit (@Int.cast Real Real.instIntCast q2))
     let q10 := Tropic.Op.add Mist.kit q9 (Tropic.Op.sup Mist.kit (@Int.cast Real Real.instIntCast E.b) (Tropic.Op.neg Mist.kit (@Int.cast Real Real.instIntCast E.b)))
     let q11 := Tropic.Op.sub Mist.kit q3 q8
     let q12 := Tropic.Op.sub Mist.kit q10 q5
     let q13 := Tropic.Op.sub Mist.kit q7 q8
     let q14 := @Tropic.Basis.mk Mist.kit (nat_lit 21) (Tropic.fork Mist.kit (nat_lit 4) (Tropic.fork Mist.kit (nat_lit 1) (Tropic.fork Mist.kit (nat_lit 0) (fun (h : Nat) => q9) fun (h : Nat) => Tropic.Op.sup Mist.kit
       (@Int.cast Real Real.instIntCast E.b) (Tropic.Op.neg Mist.kit (@Int.cast Real Real.instIntCast E.b))) (Tropic.fork Mist.kit (nat_lit 2) (fun (h : Nat) => q10) (Tropic.fork Mist.kit (nat_lit 3) (fun (h : Nat) =>
       Tropic.Op.sub Mist.kit q8 q5) fun (h : Nat) => q5))) (Tropic.fork Mist.kit (nat_lit 7) (Tropic.fork Mist.kit (nat_lit 5) (fun (h : Nat) => q8) (Tropic.fork Mist.kit (nat_lit 6) (fun (h : Nat) => q11) fun (h : Nat) => q3))
       (Tropic.fork Mist.kit (nat_lit 8) (fun (h : Nat) => q12) (Tropic.fork Mist.kit (nat_lit 9) (fun (h : Nat) => q7) fun (h : Nat) => q13))))
     have q15 := Tropic.spot_intro Mist.kit q14 3 (Tropic.Op.sub Mist.kit q8 q5) 21 rfl rfl
     have q16 := Tropic.spot_intro Mist.kit q14 4 q5 21 (@Eq.refl ℝ q5) (@Eq.refl ℕ 21)
     have q17 := Tropic.Lin.radd _ _ _ _ q15 _ _ q16 _ _ (Tropic.spot_intro Mist.kit q14 5 q8 21 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q5)
     have q18 := Tropic.Lin.radd Mist.kit q14 q11 (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.spot_intro Mist.kit q14 6 q11 21 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 21 5)) (Tropic.spot_intro Mist.kit q14 5 q8 21 rfl rfl) q3 (Tropic.Pack.spot
       (Nat.pow 21 7)) (Tropic.spot_intro Mist.kit q14 7 q3 21 rfl rfl) (Tropic.Op.subRow Mist.kit q3 q8)
     have q19 := Tropic.Lin.rzNeg Mist.kit q14 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7)))) q18
     have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q17) _ q19
     have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 21 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 21 rfl rfl) rfl)) _ q20
     have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 8 q12 21 rfl rfl) _ _ q16 _ _ (Tropic.spot_intro Mist.kit q14 2 q10 21 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q5)
     have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q14 _ (@Tropic.Lin.req _ q14 q3 _ (Tropic.spot_intro Mist.kit q14 7 q3 21 rfl rfl) q9 _ (@Tropic.spot_intro _ q14 0 q9 21 rfl (@Eq.refl ℕ 21)) (@World.inf_int qi1 q2))) _
       (@Tropic.Lin.rzNeg _ q14 _ (@Tropic.Lin.req _ q14 q7 _ (@Tropic.spot_intro _ q14 9 q7 21 rfl (@Eq.refl ℕ 21)) _ _ (@Tropic.spot_intro _ q14 1 _ 21 rfl (@Eq.refl ℕ 21)) (@World.inf_int qi1 _)))
     have q24 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q22 _ q23)
     have q25 := Tropic.Lin.ofGood _ _ true q11 false _ _ q15 (Tropic.Op.maxY Mist.kit (Mist.Rule.nat 2) q5)
     have q26 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q24) (Tropic.Pack.spot (Nat.pow 21 3)) q25
     have q27 := Tropic.Lin.ofGood _ _ true q11 false _ _ (Tropic.spot_intro Mist.kit q14 9 q7 21 rfl rfl) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q28 := @Iff.mp (HAdd.hAdd (α := ℝ) |Int.cast q2| |Int.cast E.b| ≤ q5) (Tropic.Good Mist.kit true true q12) (Tropic.Op.leSub Mist.kit q10 q5) h
     have q29 := Tropic.Lin.ofGood _ _ _ q11 _ _ _ (Tropic.spot_intro Mist.kit q14 8 q12 21 rfl rfl) q28
     have q30 := Tropic.Lin.plus Mist.kit q14 true q11 (Tropic.Pack.spot (Nat.pow 21 9)) q27 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q29
     have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q14 _ (@Tropic.Lin.radd _ q14 q9 _ (@Tropic.spot_intro _ q14 0 q9 21 rfl (@Eq.refl ℕ 21)) _ _ (@Tropic.spot_intro _ q14 1 _ 21 rfl (@Eq.refl ℕ 21)) q10 _
       (Tropic.spot_intro Mist.kit q14 2 q10 21 rfl rfl) rfl)) _ (Tropic.Lin.rzNeg _ _ _ q17)
     have q34 := Tropic.Lin.rzPlus _ _ _ q22 _ (@Tropic.Lin.rzNeg _ q14 _ (@Tropic.Lin.req _ q14 q7 _ (Tropic.spot_intro Mist.kit q14 9 q7 21 rfl rfl) _ _ (@Tropic.spot_intro _ q14 1 _ 21 rfl (@Eq.refl ℕ 21)) (@World.inf_int qi1 _)))
     have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q14 10 q13 21 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 5 q8 21 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q14 9 q7 21 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q8)
     have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q35) _ q34
     have q37 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q33 _ q36)
     have q38 := Tropic.Lin.ofGood _ _ true q13 false _ _ q15 (Tropic.Op.maxY Mist.kit (Mist.Rule.nat 2) q5)
     have q39 := Tropic.Lin.plus _ _ _ _ _ q37 (Tropic.Pack.spot (Nat.pow 21 3)) q38
     have q40 := Mist.Rule.eq_sign _ q9 false (World.inf_int qi1 q2)
     have q41 := @Mist.Abs.basic ℂ Complex.instField (World.v (World.inf qi1)) (Int.cast q2)
     have q42 := @Iff.mp (Tropic.Good Mist.kit true false q3) (Tropic.Good Mist.kit true false q9) q40 (And.left q41)
     have q43 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro Mist.kit q14 0 q9 21 rfl rfl) q42
     have q44 := Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro Mist.kit q14 8 q12 21 rfl rfl) q28
     have q45 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 21 0)) q43 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))) q44
     have q47 := fun (q32 : ¬Tropic.Good Mist.kit true true q13) => Tropic.Lin.finish Mist.kit q14 true q13 true (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.spot_intro Mist.kit q14 10 q13 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.swap
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 21 10)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot
       (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 1)))))))) (Tropic.Pack.spot (Nat.pow 21 3)))
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q45) 0 (@Tropic.checked _ q14 _ 21 (@Eq.refl ℕ 21) rfl) q32
     have q48 := @Iff.mpr (q7 ≤ q6) (Tropic.Good Mist.kit true true q13) (Tropic.Op.leSub Mist.kit q7 q8) (Classical.byContradiction q47)
     have q52 := fun (q1 : ¬(q3 ≤ q6 ∧ q7 ≤ q6)) => have q50 := (fun (q31 : Tropic.Good Mist.kit true true q11) => have q49 := (@Iff.mpr (q3 ≤ q6) (Tropic.Good Mist.kit true true q11) (Tropic.Op.leSub Mist.kit q3 q8) q31 :); (q1
       (And.intro q49 q48) :) :); (Tropic.Lin.finish Mist.kit q14 true q11 true (Tropic.Pack.spot (Nat.pow 21 6)) (@Tropic.spot_intro _ _ 6 _ 21 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 0)) (Tropic.Pack.spot (Nat.pow 21 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2))))) (Tropic.Pack.plus
                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 3)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 5))))) (Tropic.Pack.swap
                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 6)) (Tropic.Pack.spot (Nat.pow 21 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 8)) (Tropic.Pack.spot (Nat.pow 21 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                     (Tropic.Pack.spot (Nat.pow 21 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                     (Nat.pow 21 1)))))))) (Tropic.Pack.spot (Nat.pow 21 3))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 21 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 21 8))))) (Tropic.Lin.plus _ _ _ _ _ q26 _ q30) 0
                                     (@Tropic.checked _ q14 _ 21 (@Eq.refl ℕ 21) rfl) q50 :)
     exact Classical.byContradiction q52)


set_option maxHeartbeats 4000000 in
lemma delta_xy (P) :
    E.delta w P ^ 2 * w.v (E.T.x P) ≤ E.slack w ∧
    E.delta w P ^ 3 * w.v (E.T.y P) ≤ E.slack w ^ 5 := by
  rcases eq_or_ne P 0 with rfl|hp
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := E.delta w 0
     let q3 := DFunLike.coe (World.v w) (Theta.x E.T 0)
     let q4 := slack E w
     let q5 := DFunLike.coe (World.v w) (Theta.y E.T 0)
     let q7 : ℝ := Tropic.Op.pow Mist.kit q2 2
     let q8 : ℝ := Tropic.Op.mul Mist.kit q7 q3
     let q9 : ℝ := Tropic.Op.sub Mist.kit q8 q4
     let q11 : ℝ := Tropic.Op.pow Mist.kit q2 3
     let q12 : ℝ := Tropic.Op.mul Mist.kit q11 q5
     let q13 : ℝ := Tropic.Op.pow Mist.kit q4 5
     let q14 : ℝ := Tropic.Op.sub Mist.kit q12 q13
     let q16 : ℝ := Tropic.Step.one Mist.kit
     have q17 := @Iff.mp (1 ≤ q4) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q16 q4)) (Tropic.Op.leSub Mist.kit q16 q4) (And.left (slack_basic E w))
     have q20 := fun (q15 : Tropic.Good Mist.kit true true q13) => have q18 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q4 q13 2 rfl true) q15 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q16 q4 true q17 q18) :)
     let q21 : ℝ := Tropic.Step.zero Mist.kit
     have q22 := Tropic.Step.of_zero Mist.kit q21 true (@Eq.refl ℝ q21)
     have q23 := @Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q21) (Mist.Rule.eq_sign _ q21 true (delta_zero E w)) q22
     have q24 := Iff.mpr (Tropic.Step.pow_odd Mist.kit q2 q11 1 rfl true) q23
     have q25 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Theta.y E.T 0)
     have q26 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q12) _ false q24 (And.left q25)
     have q27 := fun (q10 : Tropic.Good Mist.kit true false q14) => Mist.Rule.bridge_np q12 q13 false q10 q20 q26
     have q28 := @Iff.mpr _ (Tropic.Good Mist.kit true true q14) (Tropic.Op.leSub Mist.kit q12 q13) (Tropic.Step.sign_cover _ _ q27)
     let q33 := Model.rho E.toModel w 0
     have q34 := @Iff.mp (q33 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q33 q16)) (Tropic.Op.leSub Mist.kit q33 q16) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
     have q36 := fun (q32 : ¬Tropic.Good Mist.kit true false q16) => Mist.Rule.bridge_np q33 q16 true q34 q32 (@And.left _ _ (@Model.rho_basic _ w _))
     have q38 := fun (q31 : ¬Tropic.Good Mist.kit true false q4) => Mist.Rule.bridge_np q16 q4 true q17 q31 (Classical.byContradiction q36)
     have q39 := Mist.Rule.eq_sign _ q21 false (Model.rho_zero E.toModel w)
     have q40 := @Iff.mp (Tropic.Good Mist.kit true false q33) (Tropic.Good Mist.kit true false q21) q39 (@And.left _ _ (@Model.rho_basic _ w _))
     have q41 := @Iff.mpr (Tropic.Good Mist.kit true false q2) (Tropic.Good Mist.kit true false q21) (Mist.Rule.eq_sign _ q21 false (delta_zero E w)) q40
     have q42 := Iff.mpr (Tropic.Step.pow_odd Mist.kit q2 q11 1 rfl false) q41
     have q43 := @Iff.mp (Tropic.Good Mist.kit false false q11) (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q11 2 rfl) (Tropic.Step.sign_zero _ _ q42 q24)
     have q44 := @Iff.mpr (Tropic.Good Mist.kit false false q7) (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q7 1 rfl) q43
     have q45 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Theta.x E.T 0)
     have q46 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q8) _ false (Tropic.Step.of_zero Mist.kit q7 true q44) (And.left q45)
     have q48 := fun (q1 : (¬(q2 ^ 2 * q3 ≤ q4 ∧ q2 ^ 3 * q5 ≤ q4 ^ 5) :)) => have q30 := (fun (q6 : Tropic.Good Mist.kit true true q9) => have q29 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q9) (Tropic.Op.leSub Mist.kit q8 q4) q6 :);
       (q1 (And.intro q29 q28) :) :); (Mist.Rule.bridge_pn q8 q4 false q30 (Classical.byContradiction q38) q46 :)
     exact Classical.byContradiction q48)
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := E.delta w P
   let q3 := E.toModel
   let q4 := Theta.x q3.T P
   let q5 := DFunLike.coe (World.v w) q4
   let q6 := slack E w
   let q7 := DFunLike.coe (World.v w) (Theta.y q3.T P)
   let q8 : ℝ := Tropic.Op.pow Mist.kit q2 2
   let q9 := Real.log q5
   let q10 : ℝ := Tropic.Op.add Mist.kit (Real.log q8) q9
   let q11 : ℝ := Tropic.Op.mul Mist.kit q8 q5
   let q12 := Real.log q11
   let q13 : ℝ := Tropic.Op.sub Mist.kit q10 q12
   let q14 := Real.log q6
   let q15 : ℝ := Tropic.Op.sub Mist.kit q12 q14
   let q16 : ℝ := Tropic.Step.one Mist.kit
   let q17 : ℝ := Tropic.Op.sup Mist.kit q16 q5
   let q18 := Real.log q17
   let q19 : ℝ := Tropic.Op.add Mist.kit (Real.log q8) q18
   let q20 : ℝ := Tropic.Op.mul Mist.kit q8 q17
   let q21 := Real.log q20
   let q22 : ℝ := Tropic.Op.sub Mist.kit q19 q21
   let q23 : ℝ := Tropic.Op.pow Mist.kit q2 3
   let q24 : ℝ := Tropic.Op.add Mist.kit (Real.log q23) (Real.log q7)
   let q25 : ℝ := Tropic.Op.mul Mist.kit q23 q7
   let q26 := Real.log q25
   let q27 : ℝ := Tropic.Op.sub Mist.kit q24 q26
   let q28 : ℝ := Tropic.Op.pow Mist.kit q6 5
   let q29 := Real.log q28
   let q30 : ℝ := Tropic.Op.sub Mist.kit q26 q29
   let q31 : ℝ := Tropic.Op.add Mist.kit q14 q21
   let q32 : ℝ := Tropic.Op.mul Mist.kit q6 q20
   let q33 := Real.log q32
   let q34 : ℝ := Tropic.Op.sub Mist.kit q31 q33
   let q35 := DFunLike.coe (World.v w) (Theta.y q3.T P ^ 2)
   let q36 := q4 ^ 3
   let q37 := Int.cast q3.a * q4
   let q38 := q36 + q37
   let q39 := DFunLike.coe (World.v w) (q38 + Int.cast q3.b)
   let q40 := Real.log q39
   let q41 := DFunLike.coe (World.v w) (Int.cast q3.a)
   let q42 := Real.log q41
   have q43 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q44 := World.loss w 2
   let q45 := Real.log q44
   let q46 : ℝ := Tropic.Op.pow Mist.kit q7 2
   let q47 := DFunLike.coe (World.v w) q38
   let q48 := DFunLike.coe (World.v w) (Int.cast q3.b)
   let q49 : ℝ := Tropic.Op.sup Mist.kit q47 q48
   let q50 := Real.log q49
   let q51 := Real.log q47
   let q52 : ℝ := Tropic.Op.sub Mist.kit q50 q51
   let q53 : ℝ := Tropic.Op.add Mist.kit q45 q50
   let q54 : ℝ := Tropic.Op.mul Mist.kit q44 q49
   let q55 := Real.log q54
   let q56 : ℝ := Tropic.Op.sub Mist.kit q53 q55
   let q57 := DFunLike.coe (World.v w) q36
   let q58 := DFunLike.coe (World.v w) q37
   let q59 : ℝ := Tropic.Op.sup Mist.kit q57 q58
   let q60 := Real.log q59
   let q61 := Real.log q58
   let q62 : ℝ := Tropic.Op.sub Mist.kit q60 q61
   let q63 : ℝ := Tropic.Op.add Mist.kit q45 q60
   let q64 : ℝ := Tropic.Op.mul Mist.kit q44 q59
   let q65 := Real.log q64
   let q66 : ℝ := Tropic.Op.sub Mist.kit q63 q65
   let q67 : ℝ := Tropic.Op.mul Mist.kit q41 q5
   let q68 := Real.log q57
   let q69 : ℝ := Tropic.Op.sub Mist.kit q60 q68
   let q70 : ℝ := Tropic.Op.pow Mist.kit q5 3
   let q71 := Real.log q48
   let q72 : (Tropic.Basis Mist.kit) := { base := 375, env := Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q8) (Tropic.fork Mist.kit 1 (fun h =>
                                            q9) fun h => q10)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q13) fun h => q12) (Tropic.fork Mist.kit 5 (fun h => q15) fun h => q14))) (Tropic.fork Mist.kit 9
                                            (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit q18 q9) (Tropic.fork Mist.kit 8 (fun h => q18) fun h => q19)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q22) fun h =>
                                            q21) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.sub Mist.kit q21 q14) fun h => Real.log q2)))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 14 (fun h => Real.log q23)
                                            (Tropic.fork Mist.kit 15 (fun h => Real.log q7) fun h => q24)) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => q27) fun h => q26) (Tropic.fork Mist.kit 19 (fun h => q29) fun h =>
                                            q30))) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.sub Mist.kit q18 (Real.log q16)) (Tropic.fork Mist.kit 22 (fun h => Real.log q16) fun h => q31))
                                            (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q34) fun h => q33) (Tropic.fork Mist.kit 26 (fun h => Tropic.Op.sub Mist.kit (Real.log q16) q33) fun h => Real.log q35)))))
                                            (Tropic.fork Mist.kit 41 (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 30 (Tropic.fork Mist.kit 28 (fun h => q40) (Tropic.fork Mist.kit 29 (fun h => Tropic.Op.sub Mist.kit q42 q14) fun h => q42))
     (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.sub Mist.kit q45 q14) fun h => q45) (Tropic.fork Mist.kit 33 (fun h => Real.log q46) fun h => q52))) (Tropic.fork Mist.kit 37 (Tropic.fork Mist.kit 35 (fun h => q51)
     (Tropic.fork Mist.kit 36 (fun h => q50) fun h => q53)) (Tropic.fork Mist.kit 39 (Tropic.fork Mist.kit 38 (fun h => q56) fun h => q55) (Tropic.fork Mist.kit 40 (fun h => Tropic.Op.sub Mist.kit q40 q55) fun h => q62))))
     (Tropic.fork Mist.kit 48 (Tropic.fork Mist.kit 44 (Tropic.fork Mist.kit 42 (fun h => q61) (Tropic.fork Mist.kit 43 (fun h => q60) fun h => q63)) (Tropic.fork Mist.kit 46 (Tropic.fork Mist.kit 45 (fun h => q66) fun h => q65)
     (Tropic.fork Mist.kit 47 (fun h => Tropic.Op.sub Mist.kit q51 q65) fun h => Tropic.Op.add Mist.kit q42 q9))) (Tropic.fork Mist.kit 52 (Tropic.fork Mist.kit 50 (Tropic.fork Mist.kit 49 (fun h => Tropic.Op.sub Mist.kit
     (Tropic.Op.add Mist.kit q42 q9) (Real.log q67)) fun h => Real.log q67) (Tropic.fork Mist.kit 51 (fun h => q69) fun h => q68)) (Tropic.fork Mist.kit 54 (Tropic.fork Mist.kit 53 (fun h => Real.log q70) fun h =>
     Tropic.Op.sub Mist.kit q50 q71) (Tropic.fork Mist.kit 55 (fun h => q71) fun h => Tropic.Op.sub Mist.kit q71 q14))))) }
   have q73 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q72 3 q13 375 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q72 4 q12 375 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q72 2 q10 375 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q12)
   have q74 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q72 5 q15 375 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q72 6 q14 375 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q72 4 q12 375 rfl rfl) (Tropic.Op.subRow Mist.kit q12 q14)
   have q75 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q73) _ (Tropic.Lin.rzNeg _ _ _ q74)
   have q76 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 375 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 375 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 375 rfl rfl) rfl) _ q75
   have q77 := Tropic.spot_intro Mist.kit q72 7 (Tropic.Op.sub Mist.kit q18 q9) 375 rfl rfl
   have q78 := Tropic.Lin.radd _ _ _ _ q77 _ _ (Tropic.spot_intro Mist.kit q72 1 q9 375 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q72 8 q18 375 rfl rfl) (Tropic.Op.subRow Mist.kit q18 q9)
   have q79 := Tropic.spot_intro Mist.kit q72 0 (Real.log q8) 375 rfl rfl
   have q80 := Tropic.Lin.radd _ _ _ _ q79 _ _ (Tropic.spot_intro Mist.kit q72 8 q18 375 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q72 9 q19 375 rfl rfl) rfl
   have q81 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q78) _ (Tropic.Lin.rzNeg _ _ _ q80)
   have q82 := Tropic.spot_intro Mist.kit q72 10 q22 375 rfl rfl
   have q83 := Tropic.spot_intro Mist.kit q72 11 q21 375 rfl rfl
   have q84 := Tropic.Lin.radd _ _ _ _ q82 _ _ q83 _ _ (Tropic.spot_intro Mist.kit q72 9 q19 375 rfl rfl) (Tropic.Op.subRow Mist.kit q19 q21)
   have q85 := Tropic.spot_intro Mist.kit q72 12 (Tropic.Op.sub Mist.kit q21 q14) 375 rfl rfl
   have q86 := Tropic.Lin.radd _ _ _ _ q85 _ _ (Tropic.spot_intro Mist.kit q72 6 q14 375 rfl rfl) _ _ q83 (Tropic.Op.subRow Mist.kit q21 q14)
   have q87 := Tropic.Lin.rzPlus _ _ _ q81 _ (Tropic.Lin.rzPlus _ _ _ q84 _ q86)
   have q88 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q76 _ q87)
   let q92 := Model.rho q3 w P
   have q93 := @Iff.mp (q92 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q92 q16)) (Tropic.Op.leSub Mist.kit q92 q16) (@And.left _ _ (@And.right _ _ (@Model.rho_basic q3 w P)))
   have q95 := fun (q91 : ¬Tropic.Good Mist.kit true false q16) => Mist.Rule.bridge_np q92 q16 true q93 q91 (@And.left _ _ (@Model.rho_basic q3 w P))
   have q96 := @Iff.mp (1 ≤ q6) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q16 q6)) (Tropic.Op.leSub Mist.kit q16 q6) (And.left (slack_basic E w))
   have q98 := fun (q90 : ¬Tropic.Good Mist.kit true false q6) => Mist.Rule.bridge_np q16 q6 true q96 q90 (Classical.byContradiction q95)
   have q99 := @Mist.Abs.pow ℂ Complex.instField (World.v w) q4 3
   have q100 := @Mist.Abs.basic ℂ Complex.instField (World.v w) q36
   have q101 := @Iff.mp (Tropic.Good Mist.kit true false q57) (Tropic.Good Mist.kit true false q70) (Mist.Rule.eq_sign _ _ false q99) (And.left q100)
   have q102 := Iff.mp (Tropic.Step.pow_odd Mist.kit q5 q70 1 rfl false) q101
   have q103 := Mist.Rule.bridge_nn q17 q5 false (Tropic.Op.maxY Mist.kit q16 q5) q102
   let q106 := q2 ^ 2 * max 1 q5
   have q107 := @Iff.mp (1 ≤ q6 * q106) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q16 q32)) (Tropic.Op.leSub Mist.kit q16 q32) (@And.right _ _ (@delta_x E w P hp))
   have q109 := fun (q89 : Tropic.Good Mist.kit false false q8) => have q104 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero Mist.kit q8 true q89) q103 :); have q105 := (Tropic.Step.prod_sign _ _ _ q32 rfl _ true
     (Classical.byContradiction q98) q104 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q16 q32 true q107 q105) :)
   let q112 : ℝ := Tropic.Op.sub Mist.kit q11 q6
   let q114 : ℝ := Tropic.Op.sub Mist.kit q25 q28
   have q115 := Tropic.spot_intro Mist.kit q72 20 q30 375 rfl rfl
   have q116 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q72 _ (@Tropic.Lin.rscale _ q72 _ _ (@Tropic.spot_intro _ q72 14 _ 375 rfl rfl) _ _ (@Tropic.spot_intro _ q72 13 _ 375 rfl rfl) 1 3 (@Mist.Rule.log_pow q2 3))) 2
   have q117 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q72 _ (@Tropic.Lin.rscale _ q72 _ _ q79 _ _ (@Tropic.spot_intro _ q72 13 _ 375 rfl rfl) 1 2 (@Mist.Rule.log_pow q2 2)) 3) _ q116
   have q118 := Tropic.spot_intro Mist.kit q72 17 q27 375 rfl rfl
   have q119 := Tropic.spot_intro Mist.kit q72 18 q26 375 rfl rfl
   have q120 := Tropic.spot_intro Mist.kit q72 16 q24 375 rfl rfl
   have q121 := Tropic.Lin.radd Mist.kit q72 q27 (Tropic.Pack.spot (Nat.pow 375 17)) q118 q26 (Tropic.Pack.spot (Nat.pow 375 18)) q119 q24 (Tropic.Pack.spot (Nat.pow 375 16)) q120 (Tropic.Op.subRow Mist.kit q24 q26)
   have q122 := Tropic.Lin.rzNeg Mist.kit q72 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 17)) (Tropic.Pack.spot (Nat.pow 375 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 16)))) q121
   have q123 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q72 _ (@Tropic.Lin.radd _ q72 _ _ (@Tropic.spot_intro _ q72 14 _ 375 rfl rfl) _ _ (@Tropic.spot_intro _ q72 15 _ 375 rfl rfl) q24 _
     (@Tropic.spot_intro _ q72 16 q24 375 rfl rfl) rfl) 2) _ (Tropic.Lin.rzTimes _ _ _ q122 2)
   have q124 := Tropic.spot_intro Mist.kit q72 19 q29 375 rfl rfl
   have q125 := Tropic.Lin.radd _ _ _ _ q115 _ _ q124 _ _ q119 (Tropic.Op.subRow Mist.kit q26 q29)
   have q126 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q125) 2
   have q127 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q72 _ (@Tropic.Lin.rscale _ q72 q29 _ (@Tropic.spot_intro _ q72 19 q29 375 rfl rfl) q14 _ (Tropic.spot_intro Mist.kit q72 6 q14 375 rfl rfl) 1 5
     (@Mist.Rule.log_pow q6 5)) 2) _ q126
   have q128 := Tropic.spot_intro Mist.kit q72 22 (Real.log q16) 375 rfl rfl
   have q129 := Tropic.spot_intro Mist.kit q72 21 (Tropic.Op.sub Mist.kit q18 (Real.log q16)) 375 rfl rfl
   have q130 := Tropic.Lin.radd _ _ _ _ q129 _ _ q128 _ _ (Tropic.spot_intro Mist.kit q72 8 q18 375 rfl rfl) (Tropic.Op.subRow Mist.kit q18 (Real.log q16))
   have q131 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q130) 3
   have q132 := Tropic.Lin.rzPlus _ _ _ q131 _ (@Tropic.Lin.rzPlus _ q72 _ (@Tropic.Lin.rzTimes _ q72 _ (Tropic.Lin.rzNeg _ _ _ q80) 3) _ (@Tropic.Lin.rzTimes _ q72 _ q84 3))
   have q133 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q117 _ q123) _ (Tropic.Lin.rzPlus _ _ _ q127 _ q132)
   have q134 := Tropic.spot_intro Mist.kit q72 28 q40 375 rfl rfl
   have q135 := @congrArg _ ℝ _ _ (DFunLike.coe (World.v w)) (Model.on q3 hp)
   have q136 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q72 27 _ 375 rfl rfl) _ _ q134 (Mist.Rule.eq_log _ _ q135)
   have q137 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q72 _ q86 3) _ (Tropic.Lin.rzNeg _ _ _ q136)
   have q138 := Tropic.spot_intro Mist.kit q72 55 q71 375 rfl rfl
   have q139 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q72 56 _ 375 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q72 6 q14 375 rfl rfl) _ _ q138 (Tropic.Op.subRow Mist.kit q71 q14)
   have q140 := Tropic.spot_intro Mist.kit q72 32 q45 375 rfl rfl
   have q141 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q72 31 _ 375 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q72 6 q14 375 rfl rfl) _ _ q140 (Tropic.Op.subRow Mist.kit q45 q14)
   have q142 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ q72 33 _ 375 rfl rfl) _ _ (@Tropic.spot_intro _ q72 15 _ 375 rfl rfl) _ _ (Mist.Rule.log_pow q7 2)
   have q143 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q139 6) _ (Tropic.Lin.rzPlus _ _ _ q141 _ q142)
   have q144 := @Mist.Abs.pow ℂ Complex.instField (World.v w) (Theta.y q3.T P) 2
   have q145 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q72 27 _ 375 rfl rfl) _ _ (@Tropic.spot_intro _ q72 33 _ 375 rfl rfl) (Mist.Rule.eq_log _ _ q144)
   have q146 := Tropic.spot_intro Mist.kit q72 36 q50 375 rfl rfl
   have q147 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q72 54 _ 375 rfl rfl) _ _ q138 _ _ q146 (Tropic.Op.subRow Mist.kit q50 q71)
   have q148 := Tropic.spot_intro Mist.kit q72 37 q53 375 rfl rfl
   have q149 := Tropic.Lin.radd _ _ _ _ q140 _ _ q146 _ _ q148 rfl
   have q150 := Tropic.spot_intro Mist.kit q72 38 q56 375 rfl rfl
   have q151 := Tropic.spot_intro Mist.kit q72 39 q55 375 rfl rfl
   have q152 := Tropic.Lin.radd _ _ _ _ q150 _ _ q151 _ _ q148 (Tropic.Op.subRow Mist.kit q53 q55)
   have q153 := Tropic.spot_intro Mist.kit q72 40 (Tropic.Op.sub Mist.kit q40 q55) 375 rfl rfl
   have q154 := Tropic.Lin.radd _ _ _ _ q153 _ _ q151 _ _ q134 (Tropic.Op.subRow Mist.kit q40 q55)
   have q155 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q152) _ q154
   have q156 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q145 _ q147) _ (Tropic.Lin.rzPlus _ _ _ q149 _ q155)
   have q157 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q137 _ q143) _ q156
   have q158 := Tropic.Lin.ofZero _ _ true q30 _ (Tropic.Lin.rzPlus _ _ _ q133 _ q157)
   have q165 := fun (q159 : Tropic.Good Mist.kit false false q23) => have q160 := (@Iff.mp (Tropic.Good Mist.kit false false q23) (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q23 2 rfl) q159 :);
     have q161 := (@Iff.mpr (Tropic.Good Mist.kit false false q8) (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q8 1 rfl) q160 :); have q162 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false
     (Tropic.Step.of_zero Mist.kit q8 true q161) q103 :); have q163 := (Tropic.Step.prod_sign _ _ _ q32 rfl _ true (Classical.byContradiction q98) q162 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q16 q32 true q107 q163) :)
   have q171 := @Iff.mp (q106 ≤ q6) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q20 q6)) (Tropic.Op.leSub Mist.kit q20 q6) (@And.left _ _ (@delta_x E w P hp))
   have q174 := fun (q168 : Tropic.Good Mist.kit false false q6) => have q169 := (@Iff.mpr (Tropic.Good Mist.kit false false q28) (Tropic.Good Mist.kit false false q6) (Tropic.Step.pow_zero_link Mist.kit q6 q28 4 rfl) q168 :);
     have q170 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q6 q28 2 rfl true) (Tropic.Step.of_zero Mist.kit q28 true q169) :); have q172 := (Tropic.Step.prod_sign Mist.kit q6 q20 q32 (@Eq.refl ℝ q32) false true (Classical.byContradiction q98)
     (Mist.Rule.bridge_nn q20 q6 true q171 q170) :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q16 q32 true q107 q172) :)
   have q180 := fun (q175 : Tropic.Good Mist.kit false false q2) => have q176 := (@Iff.mpr (Tropic.Good Mist.kit false false q8) (Tropic.Good Mist.kit false false q2) (Tropic.Step.pow_zero_link Mist.kit q2 q8 1 rfl) q175 :);
     have q177 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero Mist.kit q8 true q176) q103 :); have q178 := (Tropic.Step.prod_sign _ _ _ q32 rfl _ true (Classical.byContradiction q98) q177 :);
     (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q16 q32 true q107 q178) :)
   let q182 : ℝ := Tropic.Op.mul Mist.kit q6 q2
   have q183 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q92 q182)) (Tropic.Op.leSub Mist.kit q92 q182) (@And.right _ _ (@delta_compare E w P))
   have q185 := fun (q181 : ¬Tropic.Good Mist.kit true false q182) => Mist.Rule.bridge_np q92 q182 true q183 q181 (And.left (Model.rho_basic q3 w P))
   have q190 := fun (q167 : ¬Tropic.Good Mist.kit true false q23) => have q186 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q2 q23 1 rfl true) (Tropic.Step.sign_cover _ _ q167) :); have q187 := (Tropic.Step.prod_sign _ _ _ q182
     (@Eq.refl ℝ q182) _ _ (Classical.byContradiction q98) q186 :); have q188 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q185) q187 :); (Tropic.Step.prod_nz Mist.kit q6 q2 q182 rfl q174 q180 q188 :)
   have q192 := Iff.mpr (Tropic.Step.pow_odd Mist.kit q6 q28 2 rfl false) (Classical.byContradiction q98)
   have q197 := Tropic.Step.of_zero Mist.kit (Real.log q16) false Real.log_one
   have q198 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 375 22)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q128 q197) 3
   have q200 := Mist.Rule.bridge_l q17 q16 false (Tropic.Op.maxX Mist.kit q16 q5) (Tropic.Step.pos_one Mist.kit)
   have q201 := Tropic.Lin.ofGood _ _ true q30 false _ _ q129 q200
   have q202 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 375 21)) q201 3
   have q205 := fun (q203 : Tropic.Good Mist.kit false false q17) => Mist.Rule.bridge_np q17 q16 false (Tropic.Op.maxX Mist.kit q16 q5) (Tropic.Step.pos_one Mist.kit) (Tropic.Step.of_zero Mist.kit q17 true q203)
   have q206 := Tropic.Step.prod_nz Mist.kit q8 q17 q20 (@Eq.refl ℝ q20) q109 q205
   have q207 := Tropic.Step.of_zero Mist.kit q22 true (Mist.Rule.log_mul _ _ _ rfl q206)
   have q208 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 10))) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q82 q207) 3
   have q212 := fun (q209 : Tropic.Good Mist.kit true true q20) => have q210 := (Tropic.Step.prod_sign _ _ _ q32 rfl _ _ (Classical.byContradiction q98) q209 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q16 q32 true q107 q210) :)
   have q213 := Tropic.Lin.ofGood _ _ true q30 true _ _ q85 (Mist.Rule.bridge_lr q20 q6 false q171 q212)
   have q214 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 12))) q213 3
   have q215 := Tropic.Lin.plus _ _ _ _ _ q202 _ (Tropic.Lin.plus _ _ _ _ _ q208 _ q214)
   have q217 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q122 2) _ (@Tropic.Lin.rzTimes _ q72 _ (@Tropic.Lin.rscale _ q72 q29 _ q124 q14 _ (Tropic.spot_intro Mist.kit q72 6 q14 375 rfl rfl) 1 5 (@Mist.Rule.log_pow q6 5)) 2)
   have q218 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q72 _ (@Tropic.Lin.radd _ q72 _ _ (@Tropic.spot_intro _ q72 14 _ 375 rfl rfl) _ _ (@Tropic.spot_intro _ q72 15 _ 375 rfl rfl) q24 _ q120 rfl) 2) _ q217
   have q219 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q72 _ q126 _ q131) _ (@Tropic.Lin.rzPlus _ q72 _ (@Tropic.Lin.rzTimes _ q72 _ (Tropic.Lin.rzNeg _ _ _ q80) 3) _ (@Tropic.Lin.rzPlus _ q72 _ (@Tropic.Lin.rzTimes _ q72 _ q84 3) _
     (@Tropic.Lin.rzTimes _ q72 _ q86 6)))
   have q220 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q117 _ q218) _ q219
   have q221 := Tropic.spot_intro Mist.kit q72 24 q34 375 rfl rfl
   have q222 := Tropic.spot_intro Mist.kit q72 25 q33 375 rfl rfl
   have q223 := Tropic.spot_intro Mist.kit q72 23 q31 375 rfl rfl
   have q224 := Tropic.Lin.radd _ _ _ _ q221 _ _ q222 _ _ q223 (Tropic.Op.subRow Mist.kit q31 q33)
   have q225 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q224) 3
   have q226 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q72 _ (@Tropic.Lin.radd _ q72 q14 _ (Tropic.spot_intro Mist.kit q72 6 q14 375 rfl rfl) q21 _ q83 q31 _ (@Tropic.spot_intro _ q72 23 q31 375 rfl rfl) rfl) 3) _ q225
   have q227 := Tropic.spot_intro Mist.kit q72 26 (Tropic.Op.sub Mist.kit (Real.log q16) q33) 375 rfl rfl
   have q228 := Tropic.Lin.radd _ _ _ _ q227 _ _ q222 _ _ q128 (Tropic.Op.subRow Mist.kit (Real.log q16) q33)
   have q229 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q136) _ q141
   have q230 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q228 3) _ q229
   have q231 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q226 _ q230) _ (@Tropic.Lin.rzPlus _ q72 _ (@Tropic.Lin.rzPlus _ q72 _ q142 _ (Tropic.Lin.rzPlus _ _ _ q145 _ q147)) _ (Tropic.Lin.rzPlus _ _ _ q149 _ q155))
   have q232 := Tropic.Lin.ofZero _ _ true q30 _ (Tropic.Lin.rzPlus _ _ _ q220 _ q231)
   have q233 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 375 22)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q128 q197) 6
   have q235 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 12))) q213 6
   have q236 := Tropic.Lin.plus _ _ _ _ _ q202 _ (Tropic.Lin.plus _ _ _ _ _ q208 _ q235)
   have q237 := Tropic.Step.prod_nz Mist.kit q6 q20 q32 rfl q174 q206
   have q238 := Tropic.Step.of_zero Mist.kit q34 false (Mist.Rule.log_mul _ _ _ rfl q237)
   have q239 := Tropic.Lin.ofGood Mist.kit q72 true q30 false q34 (Tropic.Pack.spot (Nat.pow 375 24)) q221 q238
   have q240 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 375 24)) q239 3
   have q241 := Mist.Rule.bridge_lr q16 q32 false q107 (Tropic.Step.pos_one Mist.kit)
   have q242 := Tropic.Lin.ofGood _ _ true q30 true _ _ q227 q241
   have q243 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 26))) q242 3
   have q247 := @Iff.mpr (Tropic.Good Mist.kit true false q35) (Tropic.Good Mist.kit true false q39) (Mist.Rule.eq_sign _ _ false q135) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q248 := @Iff.mp (Tropic.Good Mist.kit true false q35) (Tropic.Good Mist.kit true false q46) (Mist.Rule.eq_sign _ _ false q144) q247
   have q249 := Mist.Rule.bridge_nn q49 q48 false (Tropic.Op.maxY Mist.kit q47 q48) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q251 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q39 q54)) (Tropic.Op.leSub Mist.kit q39 q54) (World.v_add w q38 (Int.cast q3.b))
   have q257 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q44 q6)) (Tropic.Op.leSub Mist.kit q44 q6) (And.right (slack_basic E w))
   have q260 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q72 _ (@Tropic.Lin.rscale _ q72 _ _ (@Tropic.spot_intro _ q72 14 _ 375 rfl rfl) _ _ (@Tropic.spot_intro _ q72 13 _ 375 rfl rfl) 1 3 (@Mist.Rule.log_pow q2 3))) 4
   have q261 := Tropic.Lin.rzPlus _ _ _ q260 _ (@Tropic.Lin.rzTimes _ q72 _ (@Tropic.Lin.radd _ q72 _ _ (@Tropic.spot_intro _ q72 14 _ 375 rfl rfl) _ _ (@Tropic.spot_intro _ q72 15 _ 375 rfl rfl) q24 _ q120 rfl) 4)
   have q262 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q72 _ (@Tropic.Lin.rscale _ q72 _ _ q79 _ _ (@Tropic.spot_intro _ q72 13 _ 375 rfl rfl) 1 2 (@Mist.Rule.log_pow q2 2)) 6) _ q261
   have q263 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q72 _ (@Tropic.Lin.rscale _ q72 q29 _ q124 q14 _ (Tropic.spot_intro Mist.kit q72 6 q14 375 rfl rfl) 1 5 (@Mist.Rule.log_pow q6 5)) 4) _ (@Tropic.Lin.rzTimes _ q72 _
     (Tropic.Lin.rzNeg _ _ _ q125) 4)
   have q264 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q72 _ q122 4) _ q263
   have q265 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q72 _ (@Tropic.Lin.rzTimes _ q72 _ q86 11) _ (@Tropic.Lin.rzTimes _ q72 _ (@Tropic.Lin.radd _ q72 q14 _
     (Tropic.spot_intro Mist.kit q72 6 q14 375 rfl rfl) q21 _ q83 q31 _ q223 rfl) 5)) _ (@Tropic.Lin.rzPlus _ q72 _ (@Tropic.Lin.rzTimes _ q72 _ (Tropic.Lin.rzNeg _ _ _ q224) 5) _ (@Tropic.Lin.rzTimes _ q72 _ q228 5))
   have q266 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q72 _ (@Tropic.Lin.rzTimes _ q72 _ (Tropic.Lin.rzNeg _ _ _ q78) 6) _ (@Tropic.Lin.rzPlus _ q72 _ (@Tropic.Lin.rzTimes _ q72 _ (Tropic.Lin.rzNeg _ _ _ q80) 6) _
     (@Tropic.Lin.rzTimes _ q72 _ q84 6))) _ q265
   have q267 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q262 _ q264) _ q266
   have q268 := Tropic.spot_intro Mist.kit q72 34 q52 375 rfl rfl
   have q269 := Tropic.spot_intro Mist.kit q72 35 q51 375 rfl rfl
   have q270 := Tropic.Lin.radd Mist.kit q72 q52 (Tropic.Pack.spot (Nat.pow 375 34)) q268 q51 (Tropic.Pack.spot (Nat.pow 375 35)) q269 q50 (Tropic.Pack.spot (Nat.pow 375 36)) q146 (Tropic.Op.subRow Mist.kit q50 q51)
   have q271 := Tropic.Lin.rzTimes Mist.kit q72 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 34)) (Tropic.Pack.spot (Nat.pow 375 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 36)))) q270 2
   have q272 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q145 2) _ q271
   have q273 := Tropic.Lin.rzPlus _ _ _ q272 _ (@Tropic.Lin.rzPlus _ q72 _ (@Tropic.Lin.rzTimes _ q72 _ q149 2) _ (@Tropic.Lin.rzTimes _ q72 _ (Tropic.Lin.rzNeg _ _ _ q152) 2))
   have q274 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q72 _ (@Tropic.Lin.rzTimes _ q72 _ (Tropic.Lin.rzNeg _ _ _ q136) 2) _ (@Tropic.Lin.rzPlus _ q72 _ (@Tropic.Lin.rzTimes _ q72 _ q141 4) _
     (@Tropic.Lin.rzTimes _ q72 _ q142 2))) _ q273
   have q275 := Tropic.spot_intro Mist.kit q72 51 q69 375 rfl rfl
   have q276 := Tropic.spot_intro Mist.kit q72 52 q68 375 rfl rfl
   have q277 := Tropic.spot_intro Mist.kit q72 43 q60 375 rfl rfl
   have q278 := Tropic.Lin.radd Mist.kit q72 q69 (Tropic.Pack.spot (Nat.pow 375 51)) q275 q68 (Tropic.Pack.spot (Nat.pow 375 52)) q276 q60 (Tropic.Pack.spot (Nat.pow 375 43)) q277 (Tropic.Op.subRow Mist.kit q60 q68)
   have q279 := Tropic.Lin.rzTimes Mist.kit q72 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 51)) (Tropic.Pack.spot (Nat.pow 375 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 43)))) q278 2
   have q280 := Tropic.spot_intro Mist.kit q72 44 q63 375 rfl rfl
   have q281 := Tropic.Lin.radd _ _ _ _ q140 _ _ q277 _ _ q280 rfl
   have q282 := Tropic.Lin.rzPlus _ _ _ q279 _ (Tropic.Lin.rzTimes _ _ _ q281 2)
   have q283 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q72 _ q154 2) _ q282
   have q284 := Tropic.spot_intro Mist.kit q72 45 q66 375 rfl rfl
   have q285 := Tropic.spot_intro Mist.kit q72 46 q65 375 rfl rfl
   have q286 := Tropic.Lin.radd _ _ _ _ q284 _ _ q285 _ _ q280 (Tropic.Op.subRow Mist.kit q63 q65)
   have q287 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q286) 2
   have q288 := Tropic.spot_intro Mist.kit q72 47 (Tropic.Op.sub Mist.kit q51 q65) 375 rfl rfl
   have q289 := Tropic.Lin.radd _ _ _ _ q288 _ _ q285 _ _ q269 (Tropic.Op.subRow Mist.kit q51 q65)
   have q290 := Tropic.Lin.rzPlus _ _ _ q287 _ (Tropic.Lin.rzTimes _ _ _ q289 2)
   have q291 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q72 _ (@Tropic.Lin.rscale _ q72 _ _ (@Tropic.spot_intro _ q72 53 _ 375 rfl rfl) q9 _ (Tropic.spot_intro Mist.kit q72 1 q9 375 rfl rfl) 1 3 (@Mist.Rule.log_pow q5 3))) 2
   have q292 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q72 _ (@Tropic.Lin.req _ q72 q68 _ q276 _ _ (@Tropic.spot_intro _ q72 53 _ 375 rfl rfl) (@Mist.Rule.eq_log q57 q70 q99))) 2
   have q293 := Tropic.Lin.rzPlus _ _ _ q290 _ (Tropic.Lin.rzPlus _ _ _ q291 _ q292)
   have q294 := Tropic.Lin.rzPlus _ _ _ q274 _ (Tropic.Lin.rzPlus _ _ _ q283 _ q293)
   have q295 := Tropic.Lin.ofZero _ _ true q30 _ (Tropic.Lin.rzPlus _ _ _ q267 _ q294)
   have q297 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 375 22)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q128 q197) 5
   have q308 := Tropic.Lin.rzPlus _ _ _ q116 _ (@Tropic.Lin.rzTimes _ q72 _ (@Tropic.Lin.radd _ q72 _ _ (@Tropic.spot_intro _ q72 14 _ 375 rfl rfl) _ _ (@Tropic.spot_intro _ q72 15 _ 375 rfl rfl) q24 _ q120 rfl) 2)
   have q309 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q72 _ (@Tropic.Lin.rscale _ q72 _ _ q79 _ _ (@Tropic.spot_intro _ q72 13 _ 375 rfl rfl) 1 2 (@Mist.Rule.log_pow q2 2)) 3) _ q308
   have q310 := Tropic.Lin.rzPlus _ _ _ q309 _ (@Tropic.Lin.rzPlus _ q72 _ q217 _ (@Tropic.Lin.rzPlus _ q72 _ q126 _ (@Tropic.Lin.rzTimes _ q72 _ (Tropic.Lin.rzNeg _ _ _ q130) 2)))
   have q311 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q72 _ (@Tropic.Lin.rzTimes _ q72 _ (@Tropic.Lin.radd _ q72 q14 _ (Tropic.spot_intro Mist.kit q72 6 q14 375 rfl rfl) q21 _ q83 q31 _ q223 rfl) 2) _ (@Tropic.Lin.rzTimes _ q72 _
     (Tropic.Lin.rzNeg _ _ _ q224) 2)) _ (@Tropic.Lin.rzPlus _ q72 _ (@Tropic.Lin.rzTimes _ q72 _ q228 2) _ (Tropic.Lin.rzNeg _ _ _ q136))
   have q312 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q72 _ (@Tropic.Lin.rzPlus _ q72 _ (Tropic.Lin.rzNeg _ _ _ q78) _ (@Tropic.Lin.rzTimes _ q72 _ (Tropic.Lin.rzNeg _ _ _ q80) 3)) _ (@Tropic.Lin.rzPlus _ q72 _
     (@Tropic.Lin.rzTimes _ q72 _ q84 3) _ (@Tropic.Lin.rzTimes _ q72 _ q86 5))) _ q311
   have q313 := Tropic.spot_intro Mist.kit q72 30 q42 375 rfl rfl
   have q314 := Tropic.spot_intro Mist.kit q72 29 (Tropic.Op.sub Mist.kit q42 q14) 375 rfl rfl
   have q315 := Tropic.Lin.radd _ _ _ _ q314 _ _ (Tropic.spot_intro Mist.kit q72 6 q14 375 rfl rfl) _ _ q313 (Tropic.Op.subRow Mist.kit q42 q14)
   have q316 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q72 _ q141 2) _ q142
   have q317 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q72 _ q145 _ q270) _ (@Tropic.Lin.rzPlus _ q72 _ q149 _ (Tropic.Lin.rzNeg _ _ _ q152))
   have q318 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q315 _ q316) _ q317
   have q319 := Tropic.spot_intro Mist.kit q72 41 q62 375 rfl rfl
   have q320 := Tropic.spot_intro Mist.kit q72 42 q61 375 rfl rfl
   have q321 := Tropic.Lin.radd Mist.kit q72 q62 (Tropic.Pack.spot (Nat.pow 375 41)) q319 q61 (Tropic.Pack.spot (Nat.pow 375 42)) q320 q60 (Tropic.Pack.spot (Nat.pow 375 43)) q277 (Tropic.Op.subRow Mist.kit q60 q61)
   have q322 := Tropic.Lin.rzPlus Mist.kit q72 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 40)) (Tropic.Pack.spot (Nat.pow 375 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 28)))) q154 (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 41)) (Tropic.Pack.spot (Nat.pow 375 42))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 43)))) q321
   have q323 := Tropic.Lin.rzPlus _ _ _ q281 _ (Tropic.Lin.rzNeg _ _ _ q286)
   have q324 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q72 q61 _ q320 _ _ (@Tropic.spot_intro _ q72 50 _ 375 rfl rfl) (@Mist.Rule.eq_log q58 q67 (@Mist.Abs.mul _ _ _ _ q4)))
   have q325 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q72 _ (@Tropic.Lin.radd _ q72 _ _ (@Tropic.spot_intro _ q72 49 _ 375 rfl rfl) _ _ (@Tropic.spot_intro _ q72 50 _ 375 rfl rfl) _ _ (@Tropic.spot_intro _ q72 48 _ 375 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q324
   have q326 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q72 _ q289 _ (@Tropic.Lin.radd _ q72 q42 _ q313 q9 _ (Tropic.spot_intro Mist.kit q72 1 q9 375 rfl rfl) _ _ (@Tropic.spot_intro _ q72 48 _ 375 rfl rfl) rfl)) _ q325
   have q327 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q322 _ q323) _ q326
   have q328 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q310 _ q312) _ (Tropic.Lin.rzPlus _ _ _ q318 _ q327)
   have q330 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 375 22)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q128 q197) 4
   have q331 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 375 21)) q201 2
   have q334 := @Mist.Abs.mul ℂ Complex.instField (World.v w) (Int.cast q3.a) q4
   have q339 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q47 q64)) (Tropic.Op.leSub Mist.kit q47 q64) (World.v_add w q36 q37)
   have q350 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 12))) q213 5
   have q351 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 375 24)) q239 2
   have q352 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 26))) q242 2
   have q353 := Tropic.Lin.plus _ _ _ _ _ q350 _ (Tropic.Lin.plus _ _ _ _ _ q351 _ q352)
   have q366 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q41 q6)) (Tropic.Op.leSub Mist.kit q41 q6) (@And.left _ _ (@v_coeff E w))
   have q452 := fun (q448 : Tropic.Good Mist.kit true true q28) => have q449 := (Mist.Rule.bridge_nn q20 q6 true q171 (@Iff.mp _ _ (Tropic.Step.pow_odd Mist.kit q6 q28 2 rfl true) q448) :);
     have q450 := (Tropic.Step.prod_sign Mist.kit q6 q20 q32 (@Eq.refl ℝ q32) false true (Classical.byContradiction q98) q449 :); (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q16 q32 true q107 q450) :)
   have q468 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 10))) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q82 q207) 6
   have q469 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 12))) q213 11
   have q470 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 375 24)) q239 5
   have q479 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 26))) q242 5
   have q506 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q48 q6)) (Tropic.Op.leSub Mist.kit q48 q6) (@And.right _ _ (@v_coeff E w))
   have q514 := fun (q113 : ¬Tropic.Good Mist.kit true true q114) => have q193 := (fun (q166 : Tropic.Good Mist.kit false false q7) => have q191 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q190)
     (Tropic.Step.of_zero Mist.kit q7 true q166) :); (Mist.Rule.bridge_pn q25 q28 false q113 q192 q191 :) :); have q194 := (Tropic.Step.prod_nz Mist.kit q23 q7 q25 (@Eq.refl ℝ q25) q165 q193 :);
     have q195 := (Tropic.Step.of_zero Mist.kit q27 false (Mist.Rule.log_mul _ _ _ rfl q194) :); have q196 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 375 17)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q118 q195) 2 :);
     have q199 := (Tropic.Lin.plus _ _ _ _ _ q158 _ (Tropic.Lin.plus _ _ _ _ _ q196 _ q198) :); have q234 := (Tropic.Lin.plus _ _ _ _ _ q232 _ (Tropic.Lin.plus _ _ _ _ _ q196 _ q233) :); have q256 := (fun
     (q246 : Tropic.Good Mist.kit true true q44) => have q250 := (Tropic.Step.prod_sign Mist.kit q44 q49 q54 (@Eq.refl ℝ q54) true false q246 q249 :); have q252 := (@Iff.mpr (Tropic.Good Mist.kit true true q35)
     (Tropic.Good Mist.kit true true q39) (Mist.Rule.eq_sign _ _ true q135) (Mist.Rule.bridge_nn q39 q54 true q251 q250) :); have q253 := (@Iff.mp (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q46)
     (Mist.Rule.eq_sign _ _ true q144) q252 :); have q254 := (@Iff.mp (Tropic.Good Mist.kit false false q46) (Tropic.Good Mist.kit false false q7) (Tropic.Step.pow_zero_link Mist.kit q7 q46 1 rfl) (Tropic.Step.sign_zero _ _ q248 q253) :);
     have q255 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q190) (Tropic.Step.of_zero Mist.kit q7 true q254) :); (Mist.Rule.bridge_pn q25 q28 false q113 q192 q255 :) :);
     have q258 := (Tropic.Lin.ofGood _ _ true q30 true _ _ (@Tropic.spot_intro _ q72 31 _ 375 rfl rfl) (Mist.Rule.bridge_lr q44 q6 false q257 q256) :); have q296 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 375 17))
     (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q118 q195) 4 :); have q298 := (Tropic.Lin.plus _ _ _ _ _ q295 _ (Tropic.Lin.plus _ _ _ _ _ q296 _ q297) :); have q306 := (fun (q300 : ¬Tropic.Good Mist.kit true false q44) =>
     have q301 := (Tropic.Step.prod_sign Mist.kit q44 q49 q54 rfl true false (Tropic.Step.sign_cover _ _ q300) q249 :); have q302 := (@Iff.mpr (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q39)
     (Mist.Rule.eq_sign _ _ true q135) (Mist.Rule.bridge_nn q39 q54 true q251 q301) :); have q303 := (@Iff.mp (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q46) (Mist.Rule.eq_sign _ _ true q144) q302 :);
     have q304 := (@Iff.mp (Tropic.Good Mist.kit false false q46) (Tropic.Good Mist.kit false false q7) (Tropic.Step.pow_zero_link Mist.kit q7 q46 1 rfl) (Tropic.Step.sign_zero _ _ q248 q303) :);
     have q305 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q190) (Tropic.Step.of_zero Mist.kit q7 true q304) :); (Mist.Rule.bridge_pn q25 q28 false q113 q192 q305 :) :); have q329 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q30 _ q328) _ q196 :); have q332 := (Tropic.Lin.plus _ _ _ _ _ q329 _ (Tropic.Lin.plus _ _ _ _ _ q330 _ q331) :); have q368 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 375 31))) q258 2 :); have q378 := (fun (q372 : Tropic.Good Mist.kit false false q44) => have q373 := (Tropic.Step.prod_sign Mist.kit q44 q49 q54 (@Eq.refl ℝ q54) true false (Tropic.Step.of_zero Mist.kit q44 true q372) q249 :);
     have q374 := (@Iff.mpr (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q39) (Mist.Rule.eq_sign _ _ true q135) (Mist.Rule.bridge_nn q39 q54 true q251 q373) :); have q375 := (@Iff.mp
     (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q46) (Mist.Rule.eq_sign _ _ true q144) q374 :); have q376 := (@Iff.mp (Tropic.Good Mist.kit false false q46) (Tropic.Good Mist.kit false false q7)
     (Tropic.Step.pow_zero_link Mist.kit q7 q46 1 rfl) (Tropic.Step.sign_zero _ _ q248 q375) :); have q377 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q190) (Tropic.Step.of_zero Mist.kit q7 true q376) :);
     (Mist.Rule.bridge_pn q25 q28 false q113 q192 q377 :) :); have q385 := (fun (q379 : Tropic.Good Mist.kit false false q49) => have q380 := (Tropic.Step.prod_sign _ _ _ q54 rfl _ _ (Classical.byContradiction q306)
     (Tropic.Step.of_zero Mist.kit q49 true q379) :); have q381 := (@Iff.mpr (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q39) (Mist.Rule.eq_sign _ _ true q135) (Mist.Rule.bridge_nn q39 q54 true q251 q380) :);
     have q382 := (@Iff.mp (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q46) (Mist.Rule.eq_sign _ _ true q144) q381 :); have q383 := (@Iff.mp (Tropic.Good Mist.kit false false q46)
     (Tropic.Good Mist.kit false false q7) (Tropic.Step.pow_zero_link Mist.kit q7 q46 1 rfl) (Tropic.Step.sign_zero _ _ q248 q382) :); have q384 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q190)
     (Tropic.Step.of_zero Mist.kit q7 true q383) :); (Mist.Rule.bridge_pn q25 q28 false q113 q192 q384 :) :); have q386 := (Tropic.Step.prod_nz Mist.kit q44 q49 q54 rfl q378 q385 :); have q387 := (Tropic.Step.of_zero Mist.kit q56 false
     (Mist.Rule.log_mul _ _ _ rfl q386) :); have q393 := (fun (q389 : Tropic.Good Mist.kit true true q39) => have q390 := (Tropic.Step.sign_zero _ _ q248 (@Iff.mp _ _ (Mist.Rule.eq_sign _ _ true q144) (@Iff.mpr _ _
     (Mist.Rule.eq_sign _ _ true q135) q389)) :); have q391 := (@Iff.mp (Tropic.Good Mist.kit false false q46) (Tropic.Good Mist.kit false false q7) (Tropic.Step.pow_zero_link Mist.kit q7 q46 1 rfl) q390 :);
     have q392 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q190) (Tropic.Step.of_zero Mist.kit q7 true q391) :); (Mist.Rule.bridge_pn q25 q28 false q113 q192 q392 :) :);
     have q394 := (Tropic.Lin.ofGood _ _ true q30 true _ _ q153 (Mist.Rule.bridge_lr q39 q54 false q251 q393) :); have q472 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 40))) q394 2 :);
     have q480 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 31))) q258 4 :); have q482 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 375 38)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q150 q387) 2 :);
     have q486 := (fun (q259 : Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q49 q47)) => have q370 := (Tropic.Step.of_zero Mist.kit q52 true (Mist.Rule.bridge_eq _ _ q259) :);
     have q371 := (Tropic.Lin.ofGood Mist.kit q72 true q30 true q52 (Tropic.Pack.spot (Nat.pow 375 34)) q268 q370 :); have q388 := (Tropic.Lin.plus Mist.kit q72 true q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 34))) q371
     (Tropic.Pack.spot (Nat.pow 375 38)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q150 q387) :); have q406 := (fun (q398 : Tropic.Good Mist.kit false false q59) => have q399 := (Tropic.Step.prod_sign _ _ _ q64 rfl _ _
     (Classical.byContradiction q306) (Tropic.Step.of_zero Mist.kit q59 true q398) :); have q400 := (Mist.Rule.bridge_nn q49 q47 true (Tropic.Step.of_zero _ _ true q259) (Mist.Rule.bridge_nn q47 q64 true q339 q399) :);
     have q401 := (Tropic.Step.prod_sign Mist.kit q44 q49 q54 (@Eq.refl ℝ q54) false true (Classical.byContradiction q306) q400 :); have q402 := (@Iff.mpr (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q39)
     (Mist.Rule.eq_sign _ _ true q135) (Mist.Rule.bridge_nn q39 q54 true q251 q401) :); have q403 := (@Iff.mp (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q46) (Mist.Rule.eq_sign _ _ true q144) q402 :);
     have q404 := (@Iff.mp (Tropic.Good Mist.kit false false q46) (Tropic.Good Mist.kit false false q7) (Tropic.Step.pow_zero_link Mist.kit q7 q46 1 rfl) (Tropic.Step.sign_zero _ _ q248 q403) :);
     have q405 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q190) (Tropic.Step.of_zero Mist.kit q7 true q404) :); (Mist.Rule.bridge_pn q25 q28 false q113 q192 q405 :) :);
     have q407 := (Tropic.Step.prod_nz Mist.kit q44 q59 q64 rfl q378 q406 :); have q408 := (Tropic.Step.of_zero Mist.kit q66 false (Mist.Rule.log_mul _ _ _ rfl q407) :); have q416 := (fun (q409 : Tropic.Good Mist.kit true true q47) =>
     have q410 := (Mist.Rule.bridge_nn q49 q47 true (Tropic.Step.of_zero _ _ true q259) q409 :); have q411 := (Tropic.Step.prod_sign Mist.kit q44 q49 q54 (@Eq.refl ℝ q54) false true (Classical.byContradiction q306) q410 :);
     have q412 := (@Iff.mpr (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q39) (Mist.Rule.eq_sign _ _ true q135) (Mist.Rule.bridge_nn q39 q54 true q251 q411) :); have q413 := (@Iff.mp
     (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q46) (Mist.Rule.eq_sign _ _ true q144) q412 :); have q414 := (@Iff.mp (Tropic.Good Mist.kit false false q46) (Tropic.Good Mist.kit false false q7)
     (Tropic.Step.pow_zero_link Mist.kit q7 q46 1 rfl) (Tropic.Step.sign_zero _ _ q248 q413) :); have q415 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q190) (Tropic.Step.of_zero Mist.kit q7 true q414) :);
     (Mist.Rule.bridge_pn q25 q28 false q113 q192 q415 :) :); have q417 := (Tropic.Lin.ofGood _ _ true q30 true _ _ q288 (Mist.Rule.bridge_lr q47 q64 false q339 q416) :); have q454 := (fun (q307 : ¬Tropic.Good Mist.kit false false
     (Tropic.Op.sub Mist.kit q59 q57)) => have q337 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q57 q58 q307) :); have q346 := (fun (q333 : Tropic.Good Mist.kit true true q5) =>
     have q335 := (Tropic.Step.prod_sign _ q41 _ q67 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q333 :); have q336 := (@Iff.mpr (Tropic.Good Mist.kit true true q58) (Tropic.Good Mist.kit true true q67)
     (Mist.Rule.eq_sign _ _ true q334) q335 :); have q338 := (Tropic.Step.prod_sign Mist.kit q44 q59 q64 (@Eq.refl ℝ q64) false true (Classical.byContradiction q306) (Mist.Rule.bridge_nn q59 q58 true q337 q336) :);
     have q340 := (Mist.Rule.bridge_nn q49 q47 true (Tropic.Step.of_zero _ _ true q259) (Mist.Rule.bridge_nn q47 q64 true q339 q338) :); have q341 := (Tropic.Step.prod_sign Mist.kit q44 q49 q54 (@Eq.refl ℝ q54) false true
     (Classical.byContradiction q306) q340 :); have q342 := (@Iff.mpr (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q39) (Mist.Rule.eq_sign _ _ true q135) (Mist.Rule.bridge_nn q39 q54 true q251 q341) :);
     have q343 := (@Iff.mp (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q46) (Mist.Rule.eq_sign _ _ true q144) q342 :); have q344 := (@Iff.mp (Tropic.Good Mist.kit false false q46)
     (Tropic.Good Mist.kit false false q7) (Tropic.Step.pow_zero_link Mist.kit q7 q46 1 rfl) (Tropic.Step.sign_zero _ _ q248 q343) :); have q345 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q190)
     (Tropic.Step.of_zero Mist.kit q7 true q344) :); (Mist.Rule.bridge_pn q25 q28 false q113 q192 q345 :) :); have q347 := (Mist.Rule.bridge_l q17 q5 false (Tropic.Op.maxY Mist.kit q16 q5) q346 :);
     have q348 := (Tropic.Lin.ofGood _ _ true q30 false _ _ q77 q347 :); have q349 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 375 7)) q348 _ q208 :); have q354 := (Tropic.Lin.plus _ _ _ _ _ q332 _
     (Tropic.Lin.plus _ _ _ _ _ q349 _ q353) :); have q365 := (fun (q355 : Tropic.Good Mist.kit true true q41) => have q356 := (Tropic.Step.prod_sign _ _ _ q67 rfl _ _ q355 q102 :); have q357 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q58) (Tropic.Good Mist.kit true true q67) (Mist.Rule.eq_sign _ _ true q334) q356 :); have q358 := (Tropic.Step.prod_sign Mist.kit q44 q59 q64 (@Eq.refl ℝ q64) false true (Classical.byContradiction q306)
     (Mist.Rule.bridge_nn q59 q58 true q337 q357) :); have q359 := (Mist.Rule.bridge_nn q49 q47 true (Tropic.Step.of_zero _ _ true q259) (Mist.Rule.bridge_nn q47 q64 true q339 q358) :);
     have q360 := (Tropic.Step.prod_sign Mist.kit q44 q49 q54 (@Eq.refl ℝ q54) false true (Classical.byContradiction q306) q359 :); have q361 := (@Iff.mpr (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q39)
     (Mist.Rule.eq_sign _ _ true q135) (Mist.Rule.bridge_nn q39 q54 true q251 q360) :); have q362 := (@Iff.mp (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q46) (Mist.Rule.eq_sign _ _ true q144) q361 :);
     have q363 := (@Iff.mp (Tropic.Good Mist.kit false false q46) (Tropic.Good Mist.kit false false q7) (Tropic.Step.pow_zero_link Mist.kit q7 q46 1 rfl) (Tropic.Step.sign_zero _ _ q248 q362) :);
     have q364 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q190) (Tropic.Step.of_zero Mist.kit q7 true q363) :); (Mist.Rule.bridge_pn q25 q28 false q113 q192 q364 :) :);
     have q367 := (Tropic.Lin.ofGood _ _ true q30 true _ _ q314 (Mist.Rule.bridge_lr q41 q6 false q366 q365) :); have q369 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 29))) q367 _ q368 :);
     have q395 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q57 q58 q307) :); have q396 := (Tropic.Lin.ofGood Mist.kit q72 true q30 true q62 (Tropic.Pack.spot (Nat.pow 375 41)) q319
     (Tropic.Step.of_zero Mist.kit q62 true q395) :); have q397 := (Tropic.Lin.plus Mist.kit q72 true q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 40))) q394 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 41))) q396 :);
     have q428 := (fun (q418 : Tropic.Good Mist.kit false false q41) => have q419 := (Tropic.Step.prod_sign _ _ _ q67 rfl _ _ (Tropic.Step.of_zero Mist.kit q41 true q418) q102 :); have q420 := (@Iff.mpr (Tropic.Good Mist.kit true true q58)
     (Tropic.Good Mist.kit true true q67) (Mist.Rule.eq_sign _ _ true q334) q419 :); have q421 := (Tropic.Step.prod_sign Mist.kit q44 q59 q64 (@Eq.refl ℝ q64) false true (Classical.byContradiction q306)
     (Mist.Rule.bridge_nn q59 q58 true q337 q420) :); have q422 := (Mist.Rule.bridge_nn q49 q47 true (Tropic.Step.of_zero _ _ true q259) (Mist.Rule.bridge_nn q47 q64 true q339 q421) :);
     have q423 := (Tropic.Step.prod_sign Mist.kit q44 q49 q54 (@Eq.refl ℝ q54) false true (Classical.byContradiction q306) q422 :); have q424 := (@Iff.mpr (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q39)
     (Mist.Rule.eq_sign _ _ true q135) (Mist.Rule.bridge_nn q39 q54 true q251 q423) :); have q425 := (@Iff.mp (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q46) (Mist.Rule.eq_sign _ _ true q144) q424 :);
     have q426 := (@Iff.mp (Tropic.Good Mist.kit false false q46) (Tropic.Good Mist.kit false false q7) (Tropic.Step.pow_zero_link Mist.kit q7 q46 1 rfl) (Tropic.Step.sign_zero _ _ q248 q425) :);
     have q427 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q190) (Tropic.Step.of_zero Mist.kit q7 true q426) :); (Mist.Rule.bridge_pn q25 q28 false q113 q192 q427 :) :); have q441 := (fun
     (q429 : Tropic.Good Mist.kit false false q5) => have q430 := (@Iff.mpr (Tropic.Good Mist.kit false false q70) (Tropic.Good Mist.kit false false q5) (Tropic.Step.pow_zero_link Mist.kit q5 q70 2 rfl) q429 :); have q431 := (@Iff.mp
     (Tropic.Good Mist.kit true true q70) (Tropic.Good Mist.kit true true q5) (Tropic.Step.pow_odd Mist.kit q5 q70 1 rfl true) (Tropic.Step.of_zero Mist.kit q70 true q430) :); have q432 := (Tropic.Step.prod_sign _ q41 _ q67 rfl false _
     (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q431 :); have q433 := (@Iff.mpr (Tropic.Good Mist.kit true true q58) (Tropic.Good Mist.kit true true q67) (Mist.Rule.eq_sign _ _ true q334) q432 :);
     have q434 := (Tropic.Step.prod_sign Mist.kit q44 q59 q64 (@Eq.refl ℝ q64) false true (Classical.byContradiction q306) (Mist.Rule.bridge_nn q59 q58 true q337 q433) :); have q435 := (Mist.Rule.bridge_nn q49 q47 true
     (Tropic.Step.of_zero _ _ true q259) (Mist.Rule.bridge_nn q47 q64 true q339 q434) :); have q436 := (Tropic.Step.prod_sign Mist.kit q44 q49 q54 (@Eq.refl ℝ q54) false true (Classical.byContradiction q306) q435 :); have q437 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q39) (Mist.Rule.eq_sign _ _ true q135) (Mist.Rule.bridge_nn q39 q54 true q251 q436) :); have q438 := (@Iff.mp (Tropic.Good Mist.kit true true q35)
     (Tropic.Good Mist.kit true true q46) (Mist.Rule.eq_sign _ _ true q144) q437 :); have q439 := (@Iff.mp (Tropic.Good Mist.kit false false q46) (Tropic.Good Mist.kit false false q7) (Tropic.Step.pow_zero_link Mist.kit q7 q46 1 rfl)
     (Tropic.Step.sign_zero _ _ q248 q438) :); have q440 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q190) (Tropic.Step.of_zero Mist.kit q7 true q439) :); (Mist.Rule.bridge_pn q25 q28 false q113 q192 q440 :) :);
     have q442 := (Tropic.Step.prod_nz Mist.kit q41 q5 q67 rfl q428 q441 :); have q443 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q42 q9) (Real.log q67)) false (Mist.Rule.log_mul _ _ _ rfl q442) :);
     have q444 := (Tropic.Lin.ofGood _ _ _ q30 _ _ _ (@Tropic.spot_intro _ q72 49 _ 375 rfl rfl) q443 :); have q445 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 47))) q417 (Tropic.Pack.spot
     (Nat.pow 375 49)) q444 :); have q446 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 375 45)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q284 q408) _ q445 :); have q447 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q369 _ q388) _ (Tropic.Lin.plus _ _ _ _ _ q397 _ q446) :); (Tropic.Lin.finish Mist.kit q72 true q30 true (Tropic.Pack.spot (Nat.pow 375 20)) q115 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 375 13)) 2))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 375 13)) 3)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 14)) (Tropic.Pack.spot (Nat.pow 375 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 16)))) 2))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 17)) (Tropic.Pack.spot (Nat.pow 375 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 16))))) 2)
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 6)) 5))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 20)) (Tropic.Pack.spot (Nat.pow 375 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 18))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 21)) (Tropic.Pack.spot (Nat.pow 375 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 8))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 7)) (Tropic.Pack.spot (Nat.pow 375 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 8))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 375 0)) (Tropic.Pack.spot (Nat.pow 375 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 9))))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 375 10)) (Tropic.Pack.spot (Nat.pow 375 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 9)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 12)) (Tropic.Pack.spot
     (Nat.pow 375 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 11)))) 5))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 6)) (Tropic.Pack.spot
     (Nat.pow 375 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 23)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 24)) (Tropic.Pack.spot (Nat.pow 375 25)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 23))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 26)) (Tropic.Pack.spot (Nat.pow 375 25))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 375 22)))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 28))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 29)) (Tropic.Pack.spot (Nat.pow 375 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 30)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 31)) (Tropic.Pack.spot (Nat.pow 375 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 32)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 33)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 15)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 33))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 34)) (Tropic.Pack.spot (Nat.pow 375 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 36))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 375 32)) (Tropic.Pack.spot (Nat.pow 375 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 37)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 38))
     (Tropic.Pack.spot (Nat.pow 375 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 37)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 40))
     (Tropic.Pack.spot (Nat.pow 375 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 28)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 41)) (Tropic.Pack.spot (Nat.pow 375 42))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 375 43))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 32)) (Tropic.Pack.spot (Nat.pow 375 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 44))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 45)) (Tropic.Pack.spot (Nat.pow 375 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 44))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 47)) (Tropic.Pack.spot (Nat.pow 375 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 35)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 375 30)) (Tropic.Pack.spot (Nat.pow 375 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 48))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 49))
     (Tropic.Pack.spot (Nat.pow 375 50))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 48))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 42)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 50))))))))))
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 17)) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 22)) 4) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 21)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 375 7)) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 10))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 12))) 5) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 24)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 26))) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 375 29))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 31))) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 34))) (Tropic.Pack.spot (Nat.pow 375 38)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 40))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 41)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 45)) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 375 47))) (Tropic.Pack.spot (Nat.pow 375 49))))))) (Tropic.Lin.plus _ _ _ _ _ q354 _ q447) 1 (@Tropic.checked _ q72 _ 375 rfl rfl) (Mist.Rule.bridge_s q25 q28 false q113 q452) :) :);
     have q455 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q454) :); have q464 := (fun (q299 : Tropic.Good Mist.kit true true q5) => have q456 := (Mist.Rule.bridge_nn q59 q57 true q455 (@Iff.mpr _ _
     (@Mist.Rule.eq_sign q57 q70 _ q99) (@Iff.mpr _ _ (Tropic.Step.pow_odd Mist.kit q5 q70 1 rfl true) q299)) :); have q457 := (Tropic.Step.prod_sign Mist.kit q44 q59 q64 (@Eq.refl ℝ q64) false true (Classical.byContradiction q306) q456 :);
     have q458 := (Mist.Rule.bridge_nn q49 q47 true (Tropic.Step.of_zero _ _ true q259) (Mist.Rule.bridge_nn q47 q64 true q339 q457) :); have q459 := (Tropic.Step.prod_sign Mist.kit q44 q49 q54 (@Eq.refl ℝ q54) false true
     (Classical.byContradiction q306) q458 :); have q460 := (@Iff.mpr (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q39) (Mist.Rule.eq_sign _ _ true q135) (Mist.Rule.bridge_nn q39 q54 true q251 q459) :);
     have q461 := (@Iff.mp (Tropic.Good Mist.kit true true q35) (Tropic.Good Mist.kit true true q46) (Mist.Rule.eq_sign _ _ true q144) q460 :); have q462 := (@Iff.mp (Tropic.Good Mist.kit false false q46)
     (Tropic.Good Mist.kit false false q7) (Tropic.Step.pow_zero_link Mist.kit q7 q46 1 rfl) (Tropic.Step.sign_zero _ _ q248 q461) :); have q463 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ (Classical.byContradiction q190)
     (Tropic.Step.of_zero Mist.kit q7 true q462) :); (Mist.Rule.bridge_pn q25 q28 false q113 q192 q463 :) :); have q465 := (Mist.Rule.bridge_l q17 q5 false (Tropic.Op.maxY Mist.kit q16 q5) q464 :);
     have q466 := (Tropic.Lin.ofGood _ _ true q30 false _ _ q77 q465 :); have q467 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 375 7)) q466 6 :); have q471 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q467 _ q468) _
     (Tropic.Lin.plus _ _ _ _ _ q469 _ q470) :); have q473 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q454) :); have q474 := (Tropic.Lin.ofGood Mist.kit q72 true q30 true q69 (Tropic.Pack.spot (Nat.pow 375 51)) q275
     (Tropic.Step.of_zero Mist.kit q69 true q473) :); have q475 := (Tropic.Lin.times Mist.kit q72 true q30 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 51))) q474 2 :); have q476 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 375 45)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q284 q408) 2 :); have q477 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 47))) q417 2 :); have q478 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q472 _ q475) _ (Tropic.Lin.plus _ _ _ _ _ q476 _ q477) :); have q481 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 34))) q371 2 :); have q483 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q479 _ q480) _ (Tropic.Lin.plus _ _ _ _ _ q481 _ q482) :); have q484 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q298 _ q471) _ (Tropic.Lin.plus _ _ _ _ _ q483 _ q478) :);
     (Tropic.Lin.finish Mist.kit q72 true q30 true (Tropic.Pack.spot (Nat.pow 375 20)) q115 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 13)) 2))) 6) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 13)) 3)))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 14))
     (Tropic.Pack.spot (Nat.pow 375 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 16)))) 4))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 17))
     (Tropic.Pack.spot (Nat.pow 375 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 16))))) 4) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 19)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 6)) 5))) 4) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 20)) (Tropic.Pack.spot (Nat.pow 375 19))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 375 18))))) 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 7)) (Tropic.Pack.spot (Nat.pow 375 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 8))))) 6) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 0)) (Tropic.Pack.spot (Nat.pow 375 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 9))))) 6) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 10)) (Tropic.Pack.spot (Nat.pow 375 11))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 375 9)))) 6))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 12)) (Tropic.Pack.spot (Nat.pow 375 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 375 11)))) 11) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 6)) (Tropic.Pack.spot (Nat.pow 375 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 23)))) 5)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 24)) (Tropic.Pack.spot (Nat.pow 375 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 23))))) 5) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 26)) (Tropic.Pack.spot (Nat.pow 375 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 22)))) 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 28))))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 375 31)) (Tropic.Pack.spot (Nat.pow 375 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 32)))) 4) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 33)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 15)) 2))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 27)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 375 33)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 34)) (Tropic.Pack.spot (Nat.pow 375 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 36)))) 2)) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 32)) (Tropic.Pack.spot (Nat.pow 375 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 37)))) 2) (Tropic.Pack.times (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 38)) (Tropic.Pack.spot (Nat.pow 375 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 37))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 40)) (Tropic.Pack.spot (Nat.pow 375 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 28)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 51)) (Tropic.Pack.spot (Nat.pow 375 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 43)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 375 32)) (Tropic.Pack.spot (Nat.pow 375 43))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 44)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 375 45)) (Tropic.Pack.spot (Nat.pow 375 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 44))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 47))
     (Tropic.Pack.spot (Nat.pow 375 46))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 35)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 53)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 1)) 3)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 52)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 375 53))))) 2)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 17)) 4) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 22)) 5))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 375 7)) 6) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 10))) 6)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 12))) 11) (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 375 24)) 5)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 26))) 5) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 375 31))) 4)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 34))) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 38)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 40))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 51))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 45)) 2) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 47))) 2))))) q484 3 (@Tropic.checked _ q72 _ 375 rfl rfl) (Mist.Rule.bridge_s q25 q28 false q113 q452) :) :); have q487 := (Mist.Rule.bridge_eq _ _
     (Tropic.Op.maxComp Mist.kit q47 q48 q486) :); have q488 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q50 q71) true q487 :); have q489 := (Tropic.Lin.ofGood _ _ _ q30 _ _ _
     (@Tropic.spot_intro _ q72 54 _ 375 rfl rfl) q488 :); have q490 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 31))) q258 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 54))) q489 :);
     have q491 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 375 38)) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q150 q387) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 40))) q394 :); have q495 := (fun
     (q216 : ¬Tropic.Good Mist.kit true false q71) => have q244 := (Tropic.Lin.ofGood _ _ true q30 true _ _ q138 (Tropic.Step.sign_cover _ _ q216) :); have q245 := (Tropic.Lin.plus _ _ _ _ _ q243 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 375 55))) q244 :); have q492 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q240 _ q245) _ (Tropic.Lin.plus _ _ _ _ _ q490 _ q491) :); have q493 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q234 _ q236) _ q492 :); (Tropic.Lin.finish Mist.kit q72 true q30 true (Tropic.Pack.spot (Nat.pow 375 20)) q115 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 13)) 2))) 3) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 13)) 3)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 14)) (Tropic.Pack.spot (Nat.pow 375 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 16)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 17)) (Tropic.Pack.spot (Nat.pow 375 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 16))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 375 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 6)) 5))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 375 20)) (Tropic.Pack.spot (Nat.pow 375 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 18))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 21))
     (Tropic.Pack.spot (Nat.pow 375 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 8))))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 0))
     (Tropic.Pack.spot (Nat.pow 375 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 9))))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 10)) (Tropic.Pack.spot
     (Nat.pow 375 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 9)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 12)) (Tropic.Pack.spot (Nat.pow 375 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 375 11)))) 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 6)) (Tropic.Pack.spot (Nat.pow 375 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 23)))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 24)) (Tropic.Pack.spot (Nat.pow 375 25))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 375 23))))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 26)) (Tropic.Pack.spot (Nat.pow 375 25))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 375 22)))) 3) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 375 31)) (Tropic.Pack.spot (Nat.pow 375 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 32))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 33)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 15)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 33)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 54)) (Tropic.Pack.spot (Nat.pow 375 55))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 36)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 375 32)) (Tropic.Pack.spot (Nat.pow 375 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 37)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 38))
     (Tropic.Pack.spot (Nat.pow 375 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 37))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 40)) (Tropic.Pack.spot (Nat.pow 375 39))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 375 28))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 17)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 22)) 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 375 21)) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 10))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 12))) 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 24)) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 26))) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 55))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 54)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 38)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 375 40))))))) q493 1 (@Tropic.checked _ q72 _ 375 rfl rfl) (Mist.Rule.bridge_s q25 q28 false q113 q452) :) :); have q496 := (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q138 (Classical.byContradiction q495) :);
     have q497 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 375 55)) q496 5 :); have q505 := (fun (q498 : Tropic.Good Mist.kit true true q48) => have q499 := (Tropic.Step.sign_zero Mist.kit q48 (@And.left _ _
     (@Mist.Abs.basic _ _ _ _)) q498 :); have q500 := (Tropic.Step.of_zero Mist.kit q71 true (Mist.Rule.log_z _ q499) :); have q501 := (Tropic.Lin.plus _ _ _ _ _ q243 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 55)))
     (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q138 q500) :); have q502 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q240 _ q501) _ (Tropic.Lin.plus _ _ _ _ _ q490 _ q491) :); have q503 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q234 _ q236) _ q502 :); (Tropic.Lin.finish Mist.kit q72 true q30 true (Tropic.Pack.spot (Nat.pow 375 20)) q115 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 13)) 2))) 3) (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 13)) 3)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 14)) (Tropic.Pack.spot (Nat.pow 375 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 16)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 17)) (Tropic.Pack.spot (Nat.pow 375 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 16))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 375 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 6)) 5))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 375 20)) (Tropic.Pack.spot (Nat.pow 375 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 18))))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 21))
     (Tropic.Pack.spot (Nat.pow 375 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 8))))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 0))
     (Tropic.Pack.spot (Nat.pow 375 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 9))))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 10)) (Tropic.Pack.spot
     (Nat.pow 375 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 9)))) 3) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 12)) (Tropic.Pack.spot (Nat.pow 375 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 375 11)))) 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 6)) (Tropic.Pack.spot (Nat.pow 375 11)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 23)))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 24)) (Tropic.Pack.spot (Nat.pow 375 25))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 375 23))))) 3)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 26)) (Tropic.Pack.spot (Nat.pow 375 25))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 375 22)))) 3) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 28))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 375 31)) (Tropic.Pack.spot (Nat.pow 375 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 32))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 33)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 15)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 33)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 54)) (Tropic.Pack.spot (Nat.pow 375 55))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 36)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 375 32)) (Tropic.Pack.spot (Nat.pow 375 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 37)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 38))
     (Tropic.Pack.spot (Nat.pow 375 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 37))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 40)) (Tropic.Pack.spot (Nat.pow 375 39))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 375 28))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 17)) 2) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 22)) 6))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 375 21)) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 10))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 12))) 6)))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 24)) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 26))) 3) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 55))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 54)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 38)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 375 40))))))) q503 1 (@Tropic.checked _ q72 _ 375 rfl rfl) (Mist.Rule.bridge_s q25 q28 false q113 q452) :) :); have q507 := (Tropic.Lin.ofGood _ _ true q30 true _ _ (@Tropic.spot_intro _ q72 56 _ 375 rfl rfl)
     (Mist.Rule.bridge_lr q48 q6 false q506 q505) :); have q508 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 56))) q507 6 :); have q509 := (Tropic.Lin.plus _ _ _ _ _ q508 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 375 31))) q258 :); have q510 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 54))) q489 _ q491 :); have q511 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q497 _ q509) _ q510 :);
     have q512 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q199 _ q215) _ q511 :); (Tropic.Lin.finish Mist.kit q72 true q30 true (Tropic.Pack.spot (Nat.pow 375 20)) q115 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                   (Tropic.Pack.spot (Nat.pow 375 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 13)) 2))) 3) (Tropic.Pack.times
                                                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 14)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                                                                   (Tropic.Pack.spot (Nat.pow 375 13)) 3)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                   (Nat.pow 375 14)) (Tropic.Pack.spot (Nat.pow 375 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 16)))) 2) (Tropic.Pack.times
                                                                                                   (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 17)) (Tropic.Pack.spot (Nat.pow 375 18)))
                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 16))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 19)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 6)) 5))) 2)
                                                                                                   (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 20)) (Tropic.Pack.spot
                                                                                                   (Nat.pow 375 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 18))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 21)) (Tropic.Pack.spot (Nat.pow 375 22))) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 375 8))))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.spot (Nat.pow 375 0)) (Tropic.Pack.spot (Nat.pow 375 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 9))))) 3)
                                                                                                   (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 10)) (Tropic.Pack.spot (Nat.pow 375 11)))
                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 9)))) 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 12)) (Tropic.Pack.spot (Nat.pow 375 6))) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 375 11)))) 3) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 27)) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 375 28)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                   (Nat.pow 375 56)) (Tropic.Pack.spot (Nat.pow 375 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 55)))) 6) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 31)) (Tropic.Pack.spot (Nat.pow 375 6))) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 375 32)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 33)) 1) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 15)) 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                   (Nat.pow 375 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 33)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                   (Nat.pow 375 54)) (Tropic.Pack.spot (Nat.pow 375 55))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 36))))) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 32)) (Tropic.Pack.spot (Nat.pow 375 36))) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 375 37)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                                                   (Nat.pow 375 38)) (Tropic.Pack.spot (Nat.pow 375 39))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 37))))) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 40)) (Tropic.Pack.spot (Nat.pow 375 39))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                                                   (Nat.pow 375 28))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 17)) 2) (Tropic.Pack.times (Tropic.Pack.spot
                                                                                                   (Nat.pow 375 22)) 3))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 21)) 3) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 10))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 12))) 3))))
                                                                                                   (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 375 55)) 5) (Tropic.Pack.plus (Tropic.Pack.times
                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 56))) 6) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 31))))) (Tropic.Pack.plus
                                                                                                   (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 54))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 38)) (Tropic.Pack.swap
                                                                                                   (Tropic.Pack.spot (Nat.pow 375 40))))))) q512 1 (@Tropic.checked _ q72 _ 375 rfl rfl) (Mist.Rule.bridge_s q25 q28 false q113 q452) :)
   have q515 := @Iff.mpr _ (Tropic.Good Mist.kit true true q114) (Tropic.Op.leSub Mist.kit q25 q28) (Classical.byContradiction q514)
   have q533 := Tropic.Lin.ofGood _ _ true q15 true _ _ q85 (Mist.Rule.bridge_lr q20 q6 false q171 q212)
   have q534 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 10))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q82 q207) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 12))) q533
   have q539 := fun (q536 : Tropic.Good Mist.kit true true q6) => have q537 := (Tropic.Step.prod_sign Mist.kit q6 q20 q32 (@Eq.refl ℝ q32) false true (Classical.byContradiction q98) (Mist.Rule.bridge_nn q20 q6 true q171 q536) :);
     (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q16 q32 true q107 q537) :)
   have q541 := fun (q1 : (¬(q2 ^ 2 * q5 ≤ q6 ∧ q2 ^ 3 * q7 ≤ q6 ^ 5) :)) => have q517 := (fun (q111 : Tropic.Good Mist.kit true true q112) => have q516 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q112)
     (Tropic.Op.leSub Mist.kit q11 q6) q111 :); (q1 (And.intro q516 q515) :) :); have q522 := (fun (q110 : Tropic.Good Mist.kit false false q5) => have q518 := (@Iff.mpr (Tropic.Good Mist.kit false false q70)
     (Tropic.Good Mist.kit false false q5) (Tropic.Step.pow_zero_link Mist.kit q5 q70 2 rfl) q110 :); have q519 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q5 q70 1 rfl true) (Tropic.Step.of_zero Mist.kit q70 true q518) :);
     have q520 := (Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q11) false _ (Tropic.Step.pow_even Mist.kit q2 q8 1 rfl) q519 :); (Mist.Rule.bridge_pn q11 q6 false q517 (Classical.byContradiction q98) q520 :) :);
     have q523 := (Tropic.Step.prod_nz Mist.kit q8 q5 q11 (@Eq.refl ℝ q11) q109 q522 :); have q524 := (Tropic.Step.of_zero Mist.kit q13 false (Mist.Rule.log_mul _ _ _ rfl q523) :); have q525 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _
     (Tropic.spot_intro Mist.kit q72 3 q13 375 rfl rfl) q524 :); have q526 := (Tropic.Lin.plus _ _ _ _ _ q88 (Tropic.Pack.spot (Nat.pow 375 3)) q525 :); have q530 := (fun (q527 : Tropic.Good Mist.kit true true q5) =>
     have q528 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit q2 q8 1 rfl) q527 :); (Mist.Rule.bridge_pn q11 q6 false q517 (Classical.byContradiction q98) q528 :) :);
     have q531 := (Mist.Rule.bridge_l q17 q5 false (Tropic.Op.maxY Mist.kit q16 q5) q530 :); have q532 := (Tropic.Lin.ofGood _ _ true q15 false _ _ q77 q531 :); have q535 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
     (Nat.pow 375 7)) q532 _ q534 :); (Tropic.Lin.finish Mist.kit q72 true q15 true (Tropic.Pack.spot (Nat.pow 375 5)) (@Tropic.spot_intro _ _ 5 _ 375 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 0)) (Tropic.Pack.spot (Nat.pow 375 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 3)) (Tropic.Pack.spot (Nat.pow 375 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 2))))) (Tropic.Pack.swap (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 5)) (Tropic.Pack.spot (Nat.pow 375 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 4))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 7)) (Tropic.Pack.spot (Nat.pow 375 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 8))))) (Tropic.Pack.swap
                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 0)) (Tropic.Pack.spot (Nat.pow 375 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 375 10)) (Tropic.Pack.spot (Nat.pow 375 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 375 12)) (Tropic.Pack.spot (Nat.pow 375 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 11))))))) (Tropic.Pack.spot (Nat.pow 375 3))) (Tropic.Pack.plus (Tropic.Pack.spot
                                         (Nat.pow 375 7)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 375 12)))))) (Tropic.Lin.plus _ _ _ _ _ q526 _ q535) 0
                                         (@Tropic.checked _ q72 _ 375 rfl rfl) (Mist.Rule.bridge_s q11 q6 false q517 q539) :)
   exact Classical.byContradiction q541)

lemma slope_three {P Q} (hp : P ≠ 0) (hq : Q ≠ 0) (hne : P+Q ≠ 0)
    {r} (p : 0 ≤ r) (a : r ≤ E.delta w P) (b : r ≤ E.delta w Q)
    (c : r ≤ E.delta w (P+Q)) :
    w.v (E.T.slope P Q) * r ≤ E.slack w ^ 2 := by
  have e : E.T.slope P Q ^ 2 = E.T.x (P+Q) + E.T.x P + E.T.x Q := by
    rw [(E.chord hp hq hne).sum]; ring
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := E.T
   let q3 := Theta.slope q2 P Q
   let q4 := DFunLike.coe (World.v w) q3
   let q5 := slack E w
   let q6 := Tropic.Op.add Mist.kit (Real.log q4) (Real.log r)
   let q7 := Tropic.Op.mul Mist.kit q4 r
   let q8 := Real.log q7
   let q9 := Tropic.Op.sub Mist.kit q6 q8
   let q10 := Tropic.Op.pow Mist.kit q5 2
   let q11 := Real.log q10
   let q12 := Real.log q5
   let q13 := Tropic.Op.sub Mist.kit q8 q11
   let q14 := DFunLike.coe (World.v w) (q3 ^ 2)
   let q15 := Theta.x q2 (P + Q)
   let q16 := q15 + Theta.x q2 P
   let q17 := DFunLike.coe (World.v w) (q16 + Theta.x q2 Q)
   let q18 := Real.log q17
   let q19 := E.delta w P
   let q20 := Tropic.Op.pow Mist.kit q19 2
   let q21 := Real.log q19
   let q22 := DFunLike.coe (World.v w) (Theta.x q2 P)
   let q23 := Real.log q22
   let q24 := Tropic.Op.add Mist.kit (Real.log q20) q23
   let q25 := Tropic.Op.mul Mist.kit q20 q22
   let q26 := Real.log q25
   let q27 := Tropic.Op.sub Mist.kit q24 q26
   let q28 := Tropic.Step.one Mist.kit
   have q29 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q30 := World.loss w 2
   let q31 := Real.log q30
   let q32 := Tropic.Op.pow Mist.kit q4 2
   let q33 := DFunLike.coe (World.v w) q16
   let q34 := DFunLike.coe (World.v w) (Theta.x q2 Q)
   let q35 := Tropic.Op.sup Mist.kit q33 q34
   let q36 := Real.log q35
   let q37 := Real.log q33
   let q38 := Tropic.Op.sub Mist.kit q36 q37
   let q39 := Tropic.Op.add Mist.kit q31 q36
   let q40 := Tropic.Op.mul Mist.kit q30 q35
   let q41 := Real.log q40
   let q42 := Tropic.Op.sub Mist.kit q39 q41
   let q43 := DFunLike.coe (World.v w) q15
   let q44 := Tropic.Op.sup Mist.kit q43 q22
   let q45 := Real.log q44
   let q46 := Tropic.Op.add Mist.kit q31 q45
   let q47 := Tropic.Op.mul Mist.kit q30 q44
   let q48 := Real.log q47
   let q49 := Tropic.Op.sub Mist.kit q46 q48
   let q50 := Model.rho E.toModel w P
   let q51 := Real.log q50
   let q52 := Tropic.Op.add Mist.kit q12 q51
   let q53 := Tropic.Op.mul Mist.kit q5 q50
   let q54 := Real.log q53
   let q55 := Tropic.Op.sub Mist.kit q52 q54
   let q56 := E.delta w Q
   let q57 := Tropic.Op.pow Mist.kit q56 2
   let q58 := Real.log q34
   let q59 := Tropic.Op.add Mist.kit (Real.log q57) q58
   let q60 := Tropic.Op.mul Mist.kit q57 q34
   let q61 := Real.log q60
   let q62 := Tropic.Op.sub Mist.kit q59 q61
   let q63 := Tropic.Op.sub Mist.kit q36 q58
   let q64 := E.delta w (P + Q)
   let q65 := Tropic.Op.pow Mist.kit q64 2
   let q66 := Real.log q43
   let q67 := Tropic.Op.add Mist.kit (Real.log q65) q66
   let q68 := Tropic.Op.mul Mist.kit q65 q43
   let q69 := Real.log q68
   let q70 := Tropic.Op.sub Mist.kit q67 q69
   let q71 := Tropic.Op.sub Mist.kit q45 q66
   let q72 : (Tropic.Basis Mist.kit) := { base := 115, env := Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) (Tropic.fork Mist.kit 1 (fun h =>
                                            Real.log r) fun h => q6)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q9) fun h => q8) (Tropic.fork Mist.kit 5 (fun h => q11) fun h => q12))) (Tropic.fork Mist.kit 10
                                            (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 7 (fun h => q13) fun h => Real.log q14) (Tropic.fork Mist.kit 9 (fun h => q18) fun h => Real.log q20)) (Tropic.fork Mist.kit 12
                                            (Tropic.fork Mist.kit 11 (fun h => q21) fun h => q23) (Tropic.fork Mist.kit 13 (fun h => q24) fun h => q27)))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 15 (fun h =>
                                            q26) (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.sub Mist.kit q26 q12) fun h => Tropic.Op.sub Mist.kit (Real.log r) q21)) (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 18 (fun h =>
                                            Tropic.Op.sub Mist.kit (Real.log q28) q12) fun h => Real.log q28) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit q31 q12) fun h => q31))) (Tropic.fork Mist.kit 25
                                            (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22 (fun h => Real.log q32) fun h => q38) (Tropic.fork Mist.kit 24 (fun h => q37) fun h => q36)) (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 26
                                            (fun h => q39) fun h => q42) (Tropic.fork Mist.kit 28 (fun h => q41) fun h => Tropic.Op.sub Mist.kit q18 q41))))) (Tropic.fork Mist.kit 44 (Tropic.fork Mist.kit 36 (Tropic.fork Mist.kit 32
     (Tropic.fork Mist.kit 30 (fun h => Tropic.Op.sub Mist.kit q45 q23) (Tropic.fork Mist.kit 31 (fun h => q45) fun h => q46)) (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 33 (fun h => q49) fun h => q48) (Tropic.fork Mist.kit 35 (fun h =>
     Tropic.Op.sub Mist.kit q37 q48) fun h => q51))) (Tropic.fork Mist.kit 40 (Tropic.fork Mist.kit 38 (Tropic.fork Mist.kit 37 (fun h => q52) fun h => q55) (Tropic.fork Mist.kit 39 (fun h => q54) fun h => Tropic.Op.sub Mist.kit q21 q54))
     (Tropic.fork Mist.kit 42 (Tropic.fork Mist.kit 41 (fun h => Tropic.Op.sub Mist.kit q51 (Real.log q28)) fun h => Real.log q57) (Tropic.fork Mist.kit 43 (fun h => Real.log q56) fun h => q58)))) (Tropic.fork Mist.kit 51
     (Tropic.fork Mist.kit 47 (Tropic.fork Mist.kit 45 (fun h => q59) (Tropic.fork Mist.kit 46 (fun h => q62) fun h => q61)) (Tropic.fork Mist.kit 49 (Tropic.fork Mist.kit 48 (fun h => Tropic.Op.sub Mist.kit q61 q12) fun h =>
     Tropic.Op.sub Mist.kit (Real.log r) (Real.log q56)) (Tropic.fork Mist.kit 50 (fun h => q63) fun h => Real.log q65))) (Tropic.fork Mist.kit 55 (Tropic.fork Mist.kit 53 (Tropic.fork Mist.kit 52 (fun h => Real.log q64) fun h => q66)
     (Tropic.fork Mist.kit 54 (fun h => q67) fun h => q70)) (Tropic.fork Mist.kit 57 (Tropic.fork Mist.kit 56 (fun h => q69) fun h => Tropic.Op.sub Mist.kit q69 q12) (Tropic.fork Mist.kit 58 (fun h => Tropic.Op.sub Mist.kit (Real.log r)
     (Real.log q64)) fun h => q71))))) }
   have q73 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q72 3 q9 115 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q72 4 q8 115 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q72 2 q6 115 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
   have q74 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q73) 2
   have q75 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 115 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 115 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 115 rfl rfl) rfl) 2) _ q74
   have q76 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q72 7 q13 115 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q72 5 q11 115 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q72 4 q8 115 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q11)
   have q77 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q76) 2
   have q78 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q72 _ _ (@Tropic.spot_intro _ q72 8 _ 115 rfl rfl) q18 _ (@Tropic.spot_intro _ q72 9 q18 115 rfl rfl) (@Mist.Rule.eq_log q14 q17 (@congrArg _ ℝ _ _ _ e)))
   have q79 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q72 _ (@Tropic.Lin.rscale _ q72 q11 _ (@Tropic.spot_intro _ q72 5 q11 115 rfl rfl) q12 _ (@Tropic.spot_intro _ q72 6 q12 115 rfl rfl) 1 2 (@Mist.Rule.log_pow q5 2)) 2) _
     (Tropic.Lin.rzPlus _ _ _ q77 _ q78)
   have q80 := Tropic.spot_intro Mist.kit q72 10 (Real.log q20) 115 rfl rfl
   have q81 := Tropic.spot_intro Mist.kit q72 11 q21 115 rfl rfl
   have q82 := Tropic.Lin.rscale _ _ _ _ q80 _ _ q81 _ _ (Mist.Rule.log_pow q19 2)
   have q83 := Tropic.spot_intro Mist.kit q72 14 q27 115 rfl rfl
   have q84 := Tropic.spot_intro Mist.kit q72 15 q26 115 rfl rfl
   have q85 := Tropic.spot_intro Mist.kit q72 13 q24 115 rfl rfl
   have q86 := Tropic.Lin.radd _ _ _ _ q83 _ _ q84 _ _ q85 (Tropic.Op.subRow Mist.kit q24 q26)
   have q87 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q72 _ (@Tropic.Lin.radd _ q72 _ _ q80 q23 _ (@Tropic.spot_intro _ q72 12 q23 115 rfl rfl) q24 _ (@Tropic.spot_intro _ q72 13 q24 115 rfl rfl) rfl)) _ q86
   have q88 := Tropic.spot_intro Mist.kit q72 17 (Tropic.Op.sub Mist.kit (Real.log r) q21) 115 rfl rfl
   have q89 := Tropic.spot_intro Mist.kit q72 1 (Real.log r) 115 rfl rfl
   have q90 := Tropic.Lin.radd _ _ _ _ q88 _ _ q81 _ _ q89 (Tropic.Op.subRow Mist.kit (Real.log r) q21)
   have q91 := Tropic.spot_intro Mist.kit q72 19 (Real.log q28) 115 rfl rfl
   have q92 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q72 18 _ 115 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q72 6 q12 115 rfl rfl) _ _ q91 (Tropic.Op.subRow Mist.kit (Real.log q28) q12)
   have q93 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q90 2) _ q92
   have q94 := Tropic.spot_intro Mist.kit q72 16 (Tropic.Op.sub Mist.kit q26 q12) 115 rfl rfl
   have q95 := Tropic.Lin.radd _ _ _ _ q94 _ _ (Tropic.spot_intro Mist.kit q72 6 q12 115 rfl rfl) _ _ q84 (Tropic.Op.subRow Mist.kit q26 q12)
   have q96 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q82 _ q87) _ (Tropic.Lin.rzPlus _ _ _ q95 _ q93)
   have q97 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q75 _ q79) _ q96
   have q98 := Tropic.spot_intro Mist.kit q72 21 q31 115 rfl rfl
   have q99 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q72 20 _ 115 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q72 6 q12 115 rfl rfl) _ _ q98 (Tropic.Op.subRow Mist.kit q31 q12)
   have q100 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ q72 22 _ 115 rfl rfl) _ _ (@Tropic.spot_intro _ q72 0 _ 115 rfl rfl) _ _ (Mist.Rule.log_pow q4 2)
   have q101 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q99 2) _ q100
   have q102 := @Mist.Abs.pow ℂ Complex.instField (World.v w) q3 2
   have q103 := Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ q72 8 _ 115 rfl rfl) _ _ (@Tropic.spot_intro _ q72 22 _ 115 rfl rfl) (Mist.Rule.eq_log _ _ q102)
   have q104 := Tropic.spot_intro Mist.kit q72 23 q38 115 rfl rfl
   have q105 := Tropic.spot_intro Mist.kit q72 24 q37 115 rfl rfl
   have q106 := Tropic.spot_intro Mist.kit q72 25 q36 115 rfl rfl
   have q107 := Tropic.Lin.radd Mist.kit q72 q38 (Tropic.Pack.spot (Nat.pow 115 23)) q104 q37 (Tropic.Pack.spot (Nat.pow 115 24)) q105 q36 (Tropic.Pack.spot (Nat.pow 115 25)) q106 (Tropic.Op.subRow Mist.kit q36 q37)
   have q108 := Tropic.spot_intro Mist.kit q72 26 q39 115 rfl rfl
   have q109 := Tropic.Lin.radd _ _ _ _ q98 _ _ q106 _ _ q108 rfl
   have q110 := Tropic.Lin.rzPlus Mist.kit q72 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 23)) (Tropic.Pack.spot (Nat.pow 115 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 25)))) q107 (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 21)) (Tropic.Pack.spot (Nat.pow 115 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 26)))) q109
   have q111 := Tropic.Lin.rzPlus _ _ _ q101 _ (Tropic.Lin.rzPlus _ _ _ q103 _ q110)
   have q112 := Tropic.spot_intro Mist.kit q72 27 q42 115 rfl rfl
   have q113 := Tropic.spot_intro Mist.kit q72 28 q41 115 rfl rfl
   have q114 := Tropic.Lin.radd _ _ _ _ q112 _ _ q113 _ _ q108 (Tropic.Op.subRow Mist.kit q39 q41)
   have q115 := Tropic.spot_intro Mist.kit q72 29 (Tropic.Op.sub Mist.kit q18 q41) 115 rfl rfl
   have q116 := Tropic.Lin.radd _ _ _ _ q115 _ _ q113 _ _ (Tropic.spot_intro Mist.kit q72 9 q18 115 rfl rfl) (Tropic.Op.subRow Mist.kit q18 q41)
   have q117 := Tropic.spot_intro Mist.kit q72 12 q23 115 rfl rfl
   have q118 := Tropic.spot_intro Mist.kit q72 31 q45 115 rfl rfl
   have q119 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q72 30 _ 115 rfl rfl) _ _ q117 _ _ q118 (Tropic.Op.subRow Mist.kit q45 q23)
   have q120 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q114) _ (Tropic.Lin.rzPlus _ _ _ q116 _ q119)
   have q121 := Tropic.spot_intro Mist.kit q72 32 q46 115 rfl rfl
   have q122 := Tropic.Lin.radd _ _ _ _ q98 _ _ q118 _ _ q121 rfl
   have q123 := Tropic.spot_intro Mist.kit q72 33 q49 115 rfl rfl
   have q124 := Tropic.spot_intro Mist.kit q72 34 q48 115 rfl rfl
   have q125 := Tropic.Lin.radd _ _ _ _ q123 _ _ q124 _ _ q121 (Tropic.Op.subRow Mist.kit q46 q48)
   have q126 := Tropic.spot_intro Mist.kit q72 35 (Tropic.Op.sub Mist.kit q37 q48) 115 rfl rfl
   have q127 := Tropic.Lin.radd _ _ _ _ q126 _ _ q124 _ _ q105 (Tropic.Op.subRow Mist.kit q37 q48)
   have q128 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q125) _ q127
   have q129 := Tropic.Lin.rzPlus _ _ _ q120 _ (Tropic.Lin.rzPlus _ _ _ q122 _ q128)
   have q130 := Tropic.Lin.rzPlus _ _ _ q97 _ (Tropic.Lin.rzPlus _ _ _ q111 _ q129)
   let q149 := Model.rho E.toModel w (P + Q)
   have q150 := @Iff.mp (q149 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q149 q28)) (Tropic.Op.leSub Mist.kit q149 q28) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
   have q152 := fun (q148 : ¬Tropic.Good Mist.kit true false q28) => Mist.Rule.bridge_np q149 q28 true q150 q148 (@And.left _ _ (@Model.rho_basic _ w _))
   have q154 := fun (q147 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.bridge_np q28 q5 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q28 q5) (@And.left _ _ (@slack_basic E w))) q147 (Classical.byContradiction q152)
   let q155 := Tropic.Op.mul Mist.kit q5 q19
   have q157 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q50 q155)) (Tropic.Op.leSub Mist.kit q50 q155) (@And.right _ _ (@delta_compare E w P))
   have q161 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q19)) (Tropic.Op.leSub Mist.kit r q19) a
   have q166 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q75 _ q79) _ (@Tropic.Lin.rzPlus _ q72 _ (@Tropic.Lin.rzPlus _ q72 _ (Tropic.Lin.rzTimes _ _ _ q90 2) _ (Tropic.Lin.rzTimes _ _ _ q99 2)) _ (@Tropic.Lin.rzPlus _ q72 _ q100 _
     (@Tropic.Lin.rzPlus _ q72 _ q103 _ q107)))
   have q167 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q72 _ (@Tropic.Lin.radd _ q72 q55 _ (@Tropic.spot_intro _ q72 38 q55 115 rfl rfl) q54 _ (@Tropic.spot_intro _ q72 39 q54 115 rfl rfl) q52 _
     (@Tropic.spot_intro _ q72 37 q52 115 rfl rfl) (@Tropic.Op.subRow _ q52 q54))) 2
   have q168 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q72 _ (@Tropic.Lin.radd _ q72 q12 _ (Tropic.spot_intro Mist.kit q72 6 q12 115 rfl rfl) q51 _ (@Tropic.spot_intro _ q72 36 q51 115 rfl rfl) q52 _
     (@Tropic.spot_intro _ q72 37 q52 115 rfl rfl) rfl) 2) _ q167
   have q169 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q72 _ q109 _ (Tropic.Lin.rzNeg _ _ _ q114)) _ (Tropic.Lin.rzPlus _ _ _ q116 _ q168)
   have q170 := Tropic.spot_intro Mist.kit q72 39 q54 115 rfl rfl
   have q171 := Tropic.spot_intro Mist.kit q72 40 (Tropic.Op.sub Mist.kit q21 q54) 115 rfl rfl
   have q172 := Tropic.Lin.radd _ _ _ _ q171 _ _ q170 _ _ q81 (Tropic.Op.subRow Mist.kit q21 q54)
   have q173 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q172 2) _ (Tropic.Lin.rzPlus _ _ _ q119 _ q122)
   have q174 := Tropic.spot_intro Mist.kit q72 36 q51 115 rfl rfl
   have q175 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q72 41 _ 115 rfl rfl) _ _ q91 _ _ q174 (Tropic.Op.subRow Mist.kit q51 (Real.log q28))
   have q176 := Tropic.Lin.rzPlus _ _ _ q127 _ (Tropic.Lin.rzTimes _ _ _ q175 2)
   have q177 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q125) _ q176
   have q178 := Tropic.Lin.rzPlus _ _ _ q169 _ (Tropic.Lin.rzPlus _ _ _ q173 _ q177)
   have q179 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q166 _ q178)
   have q188 := Tropic.Step.of_zero Mist.kit (Real.log q28) true Real.log_one
   have q189 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 19))) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q91 q188) 2
   let q191 := Model.rho E.toModel w Q
   let q192 := Tropic.Op.sup Mist.kit q149 q191
   let q193 := Tropic.Op.mul Mist.kit q30 q192
   have q194 := And.left (And.right (Model.rho_add_rules E.toModel w P Q))
   have q195 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q50 q193)) (Tropic.Op.leSub Mist.kit q50 q193) q194
   have q196 := Mist.Rule.bridge_nn q192 q149 false (Tropic.Op.maxX Mist.kit q149 q191) (@And.left _ _ (@Model.rho_basic _ w _))
   have q203 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q30 q5)) (Tropic.Op.leSub Mist.kit q30 q5) (And.right (slack_basic E w))
   have q207 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q72 _ (@Tropic.Lin.rscale _ q72 q11 _ (Tropic.spot_intro Mist.kit q72 5 q11 115 rfl rfl) q12 _ (Tropic.spot_intro Mist.kit q72 6 q12 115 rfl rfl) 1 2
     (@Mist.Rule.log_pow q5 2)) 2) _ q77
   have q208 := Tropic.spot_intro Mist.kit q72 42 (Real.log q57) 115 rfl rfl
   have q209 := Tropic.spot_intro Mist.kit q72 44 q58 115 rfl rfl
   have q210 := Tropic.spot_intro Mist.kit q72 45 q59 115 rfl rfl
   have q211 := Tropic.Lin.radd _ _ _ _ q208 _ _ q209 _ _ q210 rfl
   have q212 := Tropic.spot_intro Mist.kit q72 46 q62 115 rfl rfl
   have q213 := Tropic.spot_intro Mist.kit q72 47 q61 115 rfl rfl
   have q214 := Tropic.Lin.radd _ _ _ _ q212 _ _ q213 _ _ q210 (Tropic.Op.subRow Mist.kit q59 q61)
   have q215 := Tropic.spot_intro Mist.kit q72 48 (Tropic.Op.sub Mist.kit q61 q12) 115 rfl rfl
   have q216 := Tropic.Lin.radd _ _ _ _ q215 _ _ (Tropic.spot_intro Mist.kit q72 6 q12 115 rfl rfl) _ _ q213 (Tropic.Op.subRow Mist.kit q61 q12)
   have q217 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q211) _ (Tropic.Lin.rzPlus _ _ _ q214 _ q216)
   have q218 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q72 _ q78 _ (@Tropic.Lin.rscale _ q72 _ _ (@Tropic.spot_intro _ q72 42 _ 115 rfl rfl) _ _ (@Tropic.spot_intro _ q72 43 _ 115 rfl rfl) 1 2 (@Mist.Rule.log_pow q56 2))) _ q217
   have q219 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q75 _ q207) _ q218
   have q220 := Tropic.spot_intro Mist.kit q72 49 (Tropic.Op.sub Mist.kit (Real.log r) (Real.log q56)) 115 rfl rfl
   have q221 := Tropic.spot_intro Mist.kit q72 43 (Real.log q56) 115 rfl rfl
   have q222 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log q56)
   have q223 := Tropic.Lin.radd _ _ _ _ q220 _ _ q221 _ _ q89 q222
   have q224 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q223 2) _ (Tropic.Lin.rzTimes _ _ _ q92 2)
   have q225 := Tropic.Lin.rzPlus _ _ _ q224 _ (@Tropic.Lin.rzPlus _ q72 _ q99 _ q100)
   have q226 := Tropic.spot_intro Mist.kit q72 50 q63 115 rfl rfl
   have q227 := Tropic.Lin.radd Mist.kit q72 q63 (Tropic.Pack.spot (Nat.pow 115 50)) q226 q58 (Tropic.Pack.spot (Nat.pow 115 44)) q209 q36 (Tropic.Pack.spot (Nat.pow 115 25)) q106 (Tropic.Op.subRow Mist.kit q36 q58)
   have q228 := Tropic.Lin.rzPlus Mist.kit q72 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 22)))) q103 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 50))
     (Tropic.Pack.spot (Nat.pow 115 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 25)))) q227
   have q229 := Tropic.Lin.rzPlus _ _ _ q109 _ (@Tropic.Lin.rzPlus _ q72 _ (Tropic.Lin.rzNeg _ _ _ q114) _ q116)
   have q230 := Tropic.Lin.rzPlus _ _ _ q225 _ (Tropic.Lin.rzPlus _ _ _ q228 _ q229)
   have q231 := Tropic.Lin.ofZero _ _ true q13 _ (Tropic.Lin.rzPlus _ _ _ q219 _ q230)
   let q233 := Tropic.Op.mul Mist.kit q5 q56
   have q235 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q191 q233)) (Tropic.Op.leSub Mist.kit q191 q233) (@And.right _ _ (@delta_compare E w Q))
   let q237 := Tropic.Op.mul Mist.kit q5 q191
   have q239 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q56 q237)) (Tropic.Op.leSub Mist.kit q56 q237) (@And.left _ _ (@delta_compare E w Q))
   have q240 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q56)) (Tropic.Op.leSub Mist.kit r q56) b
   have q246 := Mist.Rule.eq_sign _ _ false (@congrArg _ ℝ _ _ (DFunLike.coe (World.v w)) e)
   have q247 := @Iff.mpr (Tropic.Good Mist.kit true false q14) (Tropic.Good Mist.kit true false q17) q246 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q248 := @Iff.mp (Tropic.Good Mist.kit true false q14) (Tropic.Good Mist.kit true false q32) (Mist.Rule.eq_sign _ _ false q102) q247
   have q249 := Mist.Rule.eq_sign _ _ true (@congrArg _ ℝ _ _ (DFunLike.coe (World.v w)) e)
   have q270 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Theta.x q2 Q)
   have q271 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q60) false false (Tropic.Step.pow_even Mist.kit q56 q57 1 rfl) (And.left q270)
   have q281 := Tropic.Step.of_zero Mist.kit (Real.log q28) false Real.log_one
   have q282 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 115 19)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q91 q281) 2
   have q284 := @Iff.mp (q50 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q50 q28)) (Tropic.Op.leSub Mist.kit q50 q28) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w P)))
   have q328 := fun (q327 : ¬Tropic.Good Mist.kit true false q19) => Mist.Rule.bridge_np r q19 true q161 q327 p
   have q342 := Tropic.spot_intro Mist.kit q72 38 q55 115 rfl rfl
   have q368 := Tropic.spot_intro Mist.kit q72 55 q70 115 rfl rfl
   have q369 := Tropic.spot_intro Mist.kit q72 56 q69 115 rfl rfl
   have q370 := Tropic.spot_intro Mist.kit q72 54 q67 115 rfl rfl
   have q371 := Tropic.Lin.radd _ _ _ _ q368 _ _ q369 _ _ q370 (Tropic.Op.subRow Mist.kit q67 q69)
   have q372 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q72 _ (@Tropic.Lin.radd _ q72 _ _ (@Tropic.spot_intro _ q72 51 _ 115 rfl rfl) q66 _ (@Tropic.spot_intro _ q72 53 q66 115 rfl rfl) q67 _
     (@Tropic.spot_intro _ q72 54 q67 115 rfl rfl) rfl)) _ q371
   have q373 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ q72 _ _ (@Tropic.spot_intro _ q72 51 _ 115 rfl rfl) _ _ (@Tropic.spot_intro _ q72 52 _ 115 rfl rfl) 1 2 (@Mist.Rule.log_pow q64 2)) _ q372
   have q374 := Tropic.spot_intro Mist.kit q72 52 (Real.log q64) 115 rfl rfl
   have q375 := Tropic.Op.subRow Mist.kit (Real.log r) (Real.log q64)
   have q376 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q72 58 _ 115 rfl rfl) _ _ q374 _ _ q89 q375
   have q377 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q376 2) _ q92
   have q378 := Tropic.spot_intro Mist.kit q72 57 (Tropic.Op.sub Mist.kit q69 q12) 115 rfl rfl
   have q379 := Tropic.Lin.radd _ _ _ _ q378 _ _ (Tropic.spot_intro Mist.kit q72 6 q12 115 rfl rfl) _ _ q369 (Tropic.Op.subRow Mist.kit q69 q12)
   have q380 := Tropic.Lin.rzPlus _ _ _ q373 _ (Tropic.Lin.rzPlus _ _ _ q379 _ q377)
   have q381 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q75 _ q79) _ q380
   have q382 := Tropic.spot_intro Mist.kit q72 59 q71 115 rfl rfl
   have q383 := Tropic.spot_intro Mist.kit q72 53 q66 115 rfl rfl
   have q384 := Tropic.Lin.radd Mist.kit q72 q71 (Tropic.Pack.spot (Nat.pow 115 59)) q382 q66 (Tropic.Pack.spot (Nat.pow 115 53)) q383 q45 (Tropic.Pack.spot (Nat.pow 115 31)) q118 (Tropic.Op.subRow Mist.kit q45 q66)
   have q385 := Tropic.Lin.rzPlus Mist.kit q72 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 29)) (Tropic.Pack.spot (Nat.pow 115 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 9)))) q116 (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 59)) (Tropic.Pack.spot (Nat.pow 115 53))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 31)))) q384
   have q386 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q114) _ q385
   have q387 := Tropic.Lin.rzPlus _ _ _ q386 _ (Tropic.Lin.rzPlus _ _ _ q122 _ q128)
   have q388 := Tropic.Lin.rzPlus _ _ _ q381 _ (Tropic.Lin.rzPlus _ _ _ q111 _ q387)
   let q390 := Tropic.Op.mul Mist.kit q5 q64
   have q392 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q149 q390)) (Tropic.Op.leSub Mist.kit q149 q390) (And.right (delta_compare E w (P + Q)))
   let q394 := Tropic.Op.mul Mist.kit q5 q149
   have q396 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q64 q394)) (Tropic.Op.leSub Mist.kit q64 q394) (@And.left _ _ (delta_compare E w (P + Q)))
   have q397 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit r q64)) (Tropic.Op.leSub Mist.kit r q64) c
   have q420 := @Mist.Abs.basic ℂ Complex.instField (World.v w) q15
   have q421 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q68) false false (Tropic.Step.pow_even Mist.kit q64 q65 1 rfl) (And.left q420)
   have q484 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Theta.x q2 P)
   have q485 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q25) false false (Tropic.Step.pow_even Mist.kit q19 q20 1 rfl) (And.left q484)
   have q494 := fun (q1 : ¬q4 * r ≤ q5 ^ 2) => have q134 := (fun (q132 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q10)) => q1 (@Iff.mpr _ _ (@Tropic.Op.leSub _ q7 q10) q132) :); have q137 := (fun
     (q131 : Tropic.Good Mist.kit false false q4) => have q135 := (Tropic.Step.prod_sign Mist.kit q4 r q7 (@Eq.refl ℝ q7) true false (Tropic.Step.of_zero Mist.kit q4 true q131) p :); (Mist.Rule.bridge_pn q7 q10 false q134
     (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q135 :) :); have q141 := (fun (q138 : Tropic.Good Mist.kit false false r) => have q139 := (Tropic.Step.prod_sign _ q4 _ q7 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ q3))
     (Tropic.Step.of_zero Mist.kit r true q138) :); (Mist.Rule.bridge_pn q7 q10 false q134 (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q139 :) :); have q142 := (Tropic.Step.prod_nz Mist.kit q4 r q7 rfl q137 q141 :);
     have q143 := (Tropic.Step.of_zero Mist.kit q9 false (Mist.Rule.log_mul _ _ _ rfl q142) :); have q144 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (Tropic.spot_intro Mist.kit q72 3 q9 115 rfl rfl) q143 :);
     have q145 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 115 3)) q144 2 :); have q164 := (fun (q146 : Tropic.Good Mist.kit false false q20) => have q156 := (Tropic.Step.prod_right Mist.kit q5 q19 q155 rfl (@Iff.mp _ _
     (@Tropic.Step.pow_zero_link _ q19 q20 1 rfl) q146) :); have q158 := (Mist.Rule.bridge_nn q50 q155 true q157 (Tropic.Step.of_zero _ _ true q156) :); have q159 := (Tropic.Step.prod_sign Mist.kit q5 q50 q53 (@Eq.refl ℝ q53) false true
     (Classical.byContradiction q154) q158 :); have q160 := (Mist.Rule.bridge_nn q19 q53 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q19 q53) (@And.left _ _ (@delta_compare E w P))) q159 :);
     have q162 := (Tropic.Step.prod_sign Mist.kit q4 r q7 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ q3)) (Mist.Rule.bridge_nn r q19 true q161 q160) :); (Mist.Rule.bridge_pn q7 q10 false q134
     (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q162 :) :); have q185 := (fun (q182 : Tropic.Good Mist.kit true true r) => have q183 := (Tropic.Step.prod_sign _ q4 _ q7 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ q3)) q182 :);
     (Mist.Rule.bridge_pn q7 q10 false q134 (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q183 :) :); have q186 := (Tropic.Lin.ofGood _ _ true q13 true _ _ q88 (Mist.Rule.bridge_lr r q19 false q161 q185) :);
     have q187 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 17))) q186 2 :); have q202 := (fun (q190 : Tropic.Good Mist.kit true true q30) =>
     have q197 := (Tropic.Step.prod_sign _ _ q192 q193 rfl _ false q190 q196 :); have q198 := (Tropic.Step.prod_sign Mist.kit q5 q50 q53 (@Eq.refl ℝ q53) false true (Classical.byContradiction q154)
     (Mist.Rule.bridge_nn q50 q193 true q195 q197) :); have q199 := (Mist.Rule.bridge_nn q19 q53 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q19 q53) (@And.left _ _ (@delta_compare E w P))) q198 :);
     have q200 := (Tropic.Step.prod_sign Mist.kit q4 r q7 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ q3)) (Mist.Rule.bridge_nn r q19 true q161 q199) :); (Mist.Rule.bridge_pn q7 q10 false q134
     (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q200 :) :); have q204 := (Tropic.Lin.ofGood _ _ true q13 true _ _ (@Tropic.spot_intro _ q72 20 _ 115 rfl rfl) (Mist.Rule.bridge_lr q30 q5 false q203 q202) :);
     have q205 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 20))) q204 2 :); have q244 := (fun (q232 : Tropic.Good Mist.kit false false q57) => have q234 := (Tropic.Step.prod_right Mist.kit q5 q56 q233 rfl
     (@Iff.mp _ _ (@Tropic.Step.pow_zero_link _ q56 q57 1 rfl) q232) :); have q236 := (Mist.Rule.bridge_nn q191 q233 true q235 (Tropic.Step.of_zero _ _ true q234) :); have q238 := (Tropic.Step.prod_sign Mist.kit q5 q191 q237
     (@Eq.refl ℝ q237) false true (Classical.byContradiction q154) q236 :); have q241 := (Mist.Rule.bridge_nn r q56 true q240 (Mist.Rule.bridge_nn q56 q237 true q239 q238) :);
     have q242 := (Tropic.Step.prod_sign Mist.kit q4 r q7 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ q3)) q241 :); (Mist.Rule.bridge_pn q7 q10 false q134 (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q242 :) :); have q256 := (fun
     (q250 : ¬Tropic.Good Mist.kit true false q30) => have q251 := (Tropic.Step.prod_sign Mist.kit q30 q192 q193 rfl true false (Tropic.Step.sign_cover _ _ q250) q196 :); have q252 := (Tropic.Step.prod_sign Mist.kit q5 q50 q53
     (@Eq.refl ℝ q53) false true (Classical.byContradiction q154) (Mist.Rule.bridge_nn q50 q193 true q195 q251) :); have q253 := (Mist.Rule.bridge_nn q19 q53 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q19 q53) (@And.left _ _
     (@delta_compare E w P))) q252 :); have q254 := (Tropic.Step.prod_sign Mist.kit q4 r q7 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ q3)) (Mist.Rule.bridge_nn r q19 true q161 q253) :); (Mist.Rule.bridge_pn q7 q10 false q134
     (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q254 :) :); have q276 := (Tropic.Lin.ofGood _ _ true q13 true _ _ q220 (Mist.Rule.bridge_lr r q56 false q240 q185) :); have q277 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 115 49))) q276 2 :); have q289 := (fun (q283 : Tropic.Good Mist.kit true true q28) => have q285 := (Tropic.Step.prod_sign Mist.kit q5 q50 q53 (@Eq.refl ℝ q53) false true (Classical.byContradiction q154)
     (Mist.Rule.bridge_nn q50 q28 true q284 q283) :); have q286 := (Mist.Rule.bridge_nn q19 q53 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q19 q53) (@And.left _ _ (@delta_compare E w P))) q285 :);
     have q287 := (Tropic.Step.prod_sign Mist.kit q4 r q7 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ q3)) (Mist.Rule.bridge_nn r q19 true q161 q286) :); (Mist.Rule.bridge_pn q7 q10 false q134
     (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q287 :) :); have q290 := (Mist.Rule.bridge_lr q28 q5 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q28 q5) (@And.left _ _ (slack_basic E w))) q289 :);
     have q291 := (Tropic.Lin.ofGood _ _ true q13 true _ _ (@Tropic.spot_intro _ q72 18 _ 115 rfl rfl) q290 :); have q292 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 18))) q291 2 :);
     have q293 := (Tropic.Lin.plus _ _ _ _ _ q292 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 20))) q204 :); have q302 := (fun (q296 : Tropic.Good Mist.kit false false q30) =>
     have q297 := (Tropic.Step.prod_sign _ _ q192 q193 rfl _ false (Tropic.Step.of_zero Mist.kit q30 true q296) q196 :); have q298 := (Tropic.Step.prod_sign Mist.kit q5 q50 q53 (@Eq.refl ℝ q53) false true (Classical.byContradiction q154)
     (Mist.Rule.bridge_nn q50 q193 true q195 q297) :); have q299 := (Mist.Rule.bridge_nn q19 q53 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q19 q53) (@And.left _ _ (@delta_compare E w P))) q298 :);
     have q300 := (Tropic.Step.prod_sign Mist.kit q4 r q7 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ q3)) (Mist.Rule.bridge_nn r q19 true q161 q299) :); (Mist.Rule.bridge_pn q7 q10 false q134
     (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q300 :) :); have q311 := (fun (q303 : Tropic.Good Mist.kit false false q35) => have q304 := (Tropic.Step.prod_sign _ _ _ q40 rfl _ _ (Classical.byContradiction q256)
     (Tropic.Step.of_zero _ _ true q303) :); have q305 := (Mist.Rule.bridge_nn q17 q40 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q17 q40) (@World.v_add w q16 _)) q304 :); have q306 := (@Iff.mpr (Tropic.Good Mist.kit true true q14)
     (Tropic.Good Mist.kit true true q17) q249 q305 :); have q307 := (@Iff.mp (Tropic.Good Mist.kit true true q14) (Tropic.Good Mist.kit true true q32) (Mist.Rule.eq_sign _ _ true q102) q306 :); have q308 := (@Iff.mp
     (Tropic.Good Mist.kit false false q32) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q32 1 rfl) (Tropic.Step.sign_zero _ _ q248 q307) :); have q309 := (Tropic.Step.prod_sign Mist.kit q4 r q7
     (@Eq.refl ℝ q7) true false (Tropic.Step.of_zero Mist.kit q4 true q308) p :); (Mist.Rule.bridge_pn q7 q10 false q134 (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q309 :) :); have q312 := (Tropic.Step.prod_nz Mist.kit q30 q35 q40
     (@Eq.refl ℝ q40) q302 q311 :); have q313 := (Tropic.Step.of_zero Mist.kit q42 false (Mist.Rule.log_mul _ _ _ rfl q312) :); have q319 := (fun (q314 : Tropic.Good Mist.kit true true q17) => have q315 := (Tropic.Step.sign_zero _ _ q248
     (@Iff.mp _ _ (Mist.Rule.eq_sign _ _ true q102) (@Iff.mpr _ _ q249 q314)) :); have q316 := (@Iff.mp (Tropic.Good Mist.kit false false q32) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q32 1 rfl) q315 :);
     have q317 := (Tropic.Step.prod_sign Mist.kit q4 r q7 (@Eq.refl ℝ q7) true false (Tropic.Step.of_zero Mist.kit q4 true q316) p :); (Mist.Rule.bridge_pn q7 q10 false q134 (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q317 :) :);
     have q320 := (Mist.Rule.bridge_lr q17 q40 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q17 q40) (@World.v_add w q16 _)) q319 :); have q321 := (Tropic.Lin.ofGood _ _ true q13 true _ _ q115 q320 :); have q322 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 115 27)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q112 q313) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 29))) q321 :); have q334 := (fun (q325 : Tropic.Good Mist.kit true true q10) =>
     have q326 := (Tropic.Step.of_zero Mist.kit q5 true (@Iff.mp _ _ (@Tropic.Step.pow_zero_link _ q5 q10 1 rfl) (@Tropic.Step.sign_zero _ q10 (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q325)) :);
     have q329 := (Tropic.Step.prod_sign _ _ _ q155 rfl _ _ q326 (Classical.byContradiction q328) :); have q330 := (Tropic.Step.prod_sign Mist.kit q5 q50 q53 (@Eq.refl ℝ q53) false true (Classical.byContradiction q154)
     (Mist.Rule.bridge_nn q50 q155 true q157 q329) :); have q331 := (Mist.Rule.bridge_nn q19 q53 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q19 q53) (@And.left _ _ (@delta_compare E w P))) q330 :);
     have q332 := (Tropic.Step.prod_sign Mist.kit q4 r q7 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ q3)) (Mist.Rule.bridge_nn r q19 true q161 q331) :); (Mist.Rule.bridge_pn q7 q10 false q134
     (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q332 :) :); have q336 := (fun (q206 : ¬Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q35 q33)) => have q257 := (Tropic.Step.of_zero _ _ true
     (Tropic.Op.maxComp Mist.kit q33 q34 q206) :); have q266 := (fun (q245 : Tropic.Good Mist.kit false false q34) => have q258 := (Mist.Rule.bridge_nn q35 q34 true q257 (Tropic.Step.of_zero Mist.kit q34 true q245) :);
     have q259 := (Tropic.Step.prod_sign _ _ q35 q40 rfl _ true (Classical.byContradiction q256) q258 :); have q260 := (Mist.Rule.bridge_nn q17 q40 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q17 q40) (@World.v_add w q16 _)) q259 :);
     have q261 := (@Iff.mpr (Tropic.Good Mist.kit true true q14) (Tropic.Good Mist.kit true true q17) q249 q260 :); have q262 := (@Iff.mp (Tropic.Good Mist.kit true true q14) (Tropic.Good Mist.kit true true q32)
     (Mist.Rule.eq_sign _ _ true q102) q261 :); have q263 := (@Iff.mp (Tropic.Good Mist.kit false false q32) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q32 1 rfl) (Tropic.Step.sign_zero _ _ q248 q262) :);
     have q264 := (Tropic.Step.prod_sign Mist.kit q4 r q7 (@Eq.refl ℝ q7) true false (Tropic.Step.of_zero Mist.kit q4 true q263) p :); (Mist.Rule.bridge_pn q7 q10 false q134 (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q264 :) :);
     have q267 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q244 q266) :); have q268 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q212 (Tropic.Step.of_zero Mist.kit q62 true q267) :); have q273 := (fun
     (q269 : Tropic.Good Mist.kit true true q60) => Tropic.Step.prod_nz _ _ _ _ rfl q244 q266 (Tropic.Step.sign_zero _ _ q271 q269) :); have q274 := (Mist.Rule.bridge_lr q60 q5 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q60 q5) (@And.left _ _
     (@delta_xy E w Q))) q273 :); have q275 := (Tropic.Lin.ofGood _ _ true q13 true _ _ q215 q274 :); have q278 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 48))) q275 _ q277 :);
     have q279 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 46))) q268 _ q278 :); have q280 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q231 _ q145) _ q279 :);
     have q294 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q33 q34 q206) :); have q295 := (Tropic.Lin.ofGood Mist.kit q72 true q13 true q63 (Tropic.Pack.spot (Nat.pow 115 50)) q226
     (Tropic.Step.of_zero Mist.kit q63 true q294) :); have q323 := (Tropic.Lin.plus Mist.kit q72 true q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 50))) q295 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 27)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 115 29)))) q322 :); have q324 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q282 _ q293) _ q323 :); (Tropic.Lin.finish Mist.kit q72 true q13 true (Tropic.Pack.spot (Nat.pow 115 7))
     (Tropic.spot_intro Mist.kit q72 7 q13 115 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 115 0)) (Tropic.Pack.spot (Nat.pow 115 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 2)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 115 3)) (Tropic.Pack.spot (Nat.pow 115 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 2))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 5)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 6)) 2))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 7)) (Tropic.Pack.spot (Nat.pow 115 5)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 4))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 9)))))
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 42)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 43)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 115 42)) (Tropic.Pack.spot (Nat.pow 115 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 45))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 46))
     (Tropic.Pack.spot (Nat.pow 115 47))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 45)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 48)) (Tropic.Pack.spot (Nat.pow 115 6))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 115 47)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 49)) (Tropic.Pack.spot (Nat.pow 115 43)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 1)))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 18)) (Tropic.Pack.spot (Nat.pow 115 6))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 115 19)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 20)) (Tropic.Pack.spot (Nat.pow 115 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 21)))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 0)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 8))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 50)) (Tropic.Pack.spot (Nat.pow 115 44))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 25)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 21)) (Tropic.Pack.spot (Nat.pow 115 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 26)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 27)) (Tropic.Pack.spot (Nat.pow 115 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 115 29)) (Tropic.Pack.spot (Nat.pow 115 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 9))))))))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 3)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 115 46))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 48))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 49))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 115 19)) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 18))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 20))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 115 50))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 27)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 29))))))) (Tropic.Lin.plus _ _ _ _ _ q280 _ q324) 1 (@Tropic.checked _ q72 _ 115 rfl rfl)
     (Mist.Rule.bridge_s q7 q10 false q134 q334) :) :); have q337 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q336) :); have q338 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q104 (Tropic.Step.of_zero Mist.kit q38 true q337) :);
     have q339 := (Tropic.Lin.plus _ _ _ _ _ q205 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 23))) q338 :); have q340 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q187 _ q189) _ q339 :); have q349 := (fun
     (q343 : Tropic.Good Mist.kit false false q5) => have q344 := (Tropic.Step.prod_sign _ _ _ q155 rfl _ _ (Tropic.Step.of_zero Mist.kit q5 true q343) (Classical.byContradiction q328) :);
     have q345 := (Tropic.Step.prod_sign Mist.kit q5 q50 q53 (@Eq.refl ℝ q53) false true (Classical.byContradiction q154) (Mist.Rule.bridge_nn q50 q155 true q157 q344) :); have q346 := (Mist.Rule.bridge_nn q19 q53 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q19 q53) (@And.left _ _ (@delta_compare E w P))) q345 :); have q347 := (Tropic.Step.prod_sign Mist.kit q4 r q7 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ q3)) (Mist.Rule.bridge_nn r q19 true q161 q346) :);
     (Mist.Rule.bridge_pn q7 q10 false q134 (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q347 :) :); have q355 := (fun (q350 : Tropic.Good Mist.kit false false q50) => have q351 := (Tropic.Step.prod_sign _ _ _ q53 rfl _ _
     (Classical.byContradiction q154) (Tropic.Step.of_zero Mist.kit q50 true q350) :); have q352 := (Mist.Rule.bridge_nn q19 q53 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q19 q53) (@And.left _ _ (@delta_compare E w P))) q351 :);
     have q353 := (Tropic.Step.prod_sign Mist.kit q4 r q7 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ q3)) (Mist.Rule.bridge_nn r q19 true q161 q352) :); (Mist.Rule.bridge_pn q7 q10 false q134
     (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q353 :) :); have q356 := (Tropic.Step.prod_nz Mist.kit q5 q50 q53 rfl q349 q355 :); have q357 := (Tropic.Step.of_zero Mist.kit q55 false (Mist.Rule.log_mul _ _ _ rfl q356) :);
     have q358 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 115 38)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q342 q357) 2 :); have q362 := (fun (q359 : Tropic.Good Mist.kit true true q19) =>
     have q360 := (Tropic.Step.prod_sign Mist.kit q4 r q7 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ q3)) (Mist.Rule.bridge_nn r q19 true q161 q359) :); (Mist.Rule.bridge_pn q7 q10 false q134
     (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q360 :) :); have q363 := (Mist.Rule.bridge_lr q19 q53 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q19 q53) (@And.left _ _ (@delta_compare E w P))) q362 :);
     have q364 := (Tropic.Lin.ofGood _ _ true q13 true _ _ q171 q363 :); have q365 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 40))) q364 2 :); have q366 := (Tropic.Lin.plus _ _ _ _ _ q322 _
     (Tropic.Lin.plus _ _ _ _ _ q358 _ q365) :); have q401 := (fun (q389 : Tropic.Good Mist.kit false false q65) => have q391 := (Tropic.Step.prod_right Mist.kit q5 q64 q390 rfl (@Iff.mp _ _
     (@Tropic.Step.pow_zero_link _ q64 q65 1 rfl) q389) :); have q393 := (Mist.Rule.bridge_nn q149 q390 true q392 (Tropic.Step.of_zero _ _ true q391) :); have q395 := (Tropic.Step.prod_sign Mist.kit q5 q149 q394 (@Eq.refl ℝ q394) false true
     (Classical.byContradiction q154) q393 :); have q398 := (Mist.Rule.bridge_nn r q64 true q397 (Mist.Rule.bridge_nn q64 q394 true q396 q395) :); have q399 := (Tropic.Step.prod_sign Mist.kit q4 r q7 rfl false true (@And.left _ _
     (@Mist.Abs.basic _ _ _ q3)) q398 :); (Mist.Rule.bridge_pn q7 q10 false q134 (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q399 :) :); have q406 := (Tropic.Step.of_zero _ _ true (Classical.byContradiction q336) :);
     have q426 := (Tropic.Lin.ofGood _ _ true q13 true _ _ (@Tropic.spot_intro _ q72 58 _ 115 rfl rfl) (Mist.Rule.bridge_lr r q64 false q397 q185) :); have q427 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 115 58))) q426 2 :); have q429 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 115 19)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q91 q281) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 18))) q291 :); have q444 := (fun
     (q434 : Tropic.Good Mist.kit false false q44) => have q435 := (Tropic.Step.prod_sign _ _ _ q47 rfl _ _ (Classical.byContradiction q256) (Tropic.Step.of_zero _ _ true q434) :); have q436 := (Mist.Rule.bridge_nn q33 q47 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q33 q47) (@World.v_add w q15 _)) q435 :); have q437 := (Tropic.Step.prod_sign _ _ q35 q40 rfl _ true (Classical.byContradiction q256) (Mist.Rule.bridge_nn q35 q33 true q406 q436) :);
     have q438 := (Mist.Rule.bridge_nn q17 q40 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q17 q40) (@World.v_add w q16 _)) q437 :); have q439 := (@Iff.mpr (Tropic.Good Mist.kit true true q14) (Tropic.Good Mist.kit true true q17) q249 q438 :);
     have q440 := (@Iff.mp (Tropic.Good Mist.kit true true q14) (Tropic.Good Mist.kit true true q32) (Mist.Rule.eq_sign _ _ true q102) q439 :); have q441 := (@Iff.mp (Tropic.Good Mist.kit false false q32)
     (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q32 1 rfl) (Tropic.Step.sign_zero _ _ q248 q440) :); have q442 := (Tropic.Step.prod_sign Mist.kit q4 r q7 (@Eq.refl ℝ q7) true false
     (Tropic.Step.of_zero Mist.kit q4 true q441) p :); (Mist.Rule.bridge_pn q7 q10 false q134 (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q442 :) :); have q445 := (Tropic.Step.prod_nz Mist.kit q30 q44 q47 (@Eq.refl ℝ q47) q302 q444 :);
     have q446 := (Tropic.Step.of_zero Mist.kit q49 false (Mist.Rule.log_mul _ _ _ rfl q445) :); have q455 := (fun (q447 : Tropic.Good Mist.kit true true q33) => have q448 := (Tropic.Step.prod_sign _ _ q35 q40 rfl _ true
     (Classical.byContradiction q256) (Mist.Rule.bridge_nn q35 q33 true q406 q447) :); have q449 := (Mist.Rule.bridge_nn q17 q40 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q17 q40) (@World.v_add w q16 _)) q448 :); have q450 := (@Iff.mpr
     (Tropic.Good Mist.kit true true q14) (Tropic.Good Mist.kit true true q17) q249 q449 :); have q451 := (@Iff.mp (Tropic.Good Mist.kit true true q14) (Tropic.Good Mist.kit true true q32) (Mist.Rule.eq_sign _ _ true q102) q450 :);
     have q452 := (@Iff.mp (Tropic.Good Mist.kit false false q32) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q32 1 rfl) (Tropic.Step.sign_zero _ _ q248 q451) :);
     have q453 := (Tropic.Step.prod_sign Mist.kit q4 r q7 (@Eq.refl ℝ q7) true false (Tropic.Step.of_zero Mist.kit q4 true q452) p :); (Mist.Rule.bridge_pn q7 q10 false q134 (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q453 :) :);
     have q456 := (Mist.Rule.bridge_lr q33 q47 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q33 q47) (@World.v_add w q15 _)) q455 :); have q457 := (Tropic.Lin.ofGood _ _ true q13 true _ _ q126 q456 :); have q458 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.spot (Nat.pow 115 33)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q123 q446) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 35))) q457 :); have q459 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 115 23))) q338 (Tropic.Pack.spot (Nat.pow 115 27)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q112 q313) :); have q462 := (fun (q367 : Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q44 q43)) => have q414 := (fun
     (q402 : Tropic.Good Mist.kit false false q43) => have q403 := (Mist.Rule.bridge_nn q44 q43 true (Tropic.Step.of_zero _ _ true q367) (Tropic.Step.of_zero Mist.kit q43 true q402) :);
     have q404 := (Tropic.Step.prod_sign _ _ q44 q47 rfl _ true (Classical.byContradiction q256) q403 :); have q405 := (Mist.Rule.bridge_nn q33 q47 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q33 q47) (@World.v_add w q15 _)) q404 :);
     have q407 := (Tropic.Step.prod_sign _ _ q35 q40 rfl _ true (Classical.byContradiction q256) (Mist.Rule.bridge_nn q35 q33 true q406 q405) :); have q408 := (Mist.Rule.bridge_nn q17 q40 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q17 q40)
     (@World.v_add w q16 _)) q407 :); have q409 := (@Iff.mpr (Tropic.Good Mist.kit true true q14) (Tropic.Good Mist.kit true true q17) q249 q408 :); have q410 := (@Iff.mp (Tropic.Good Mist.kit true true q14)
     (Tropic.Good Mist.kit true true q32) (Mist.Rule.eq_sign _ _ true q102) q409 :); have q411 := (@Iff.mp (Tropic.Good Mist.kit false false q32) (Tropic.Good Mist.kit false false q4) (Tropic.Step.pow_zero_link Mist.kit q4 q32 1 rfl)
     (Tropic.Step.sign_zero _ _ q248 q410) :); have q412 := (Tropic.Step.prod_sign Mist.kit q4 r q7 (@Eq.refl ℝ q7) true false (Tropic.Step.of_zero Mist.kit q4 true q411) p :); (Mist.Rule.bridge_pn q7 q10 false q134
     (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q412 :) :); have q415 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q401 q414) :); have q416 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q368
     (Tropic.Step.of_zero Mist.kit q70 true q415) :); have q417 := (Tropic.Lin.plus _ _ _ _ _ q145 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 55))) q416 :); have q418 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q13 _ q388) _ q417 :); have q423 := (fun (q419 : Tropic.Good Mist.kit true true q68) => Tropic.Step.prod_nz _ _ _ _ rfl q401 q414 (Tropic.Step.sign_zero _ _ q421 q419) :);
     have q424 := (Mist.Rule.bridge_lr q68 q5 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q68 q5) (@And.left _ _ (@delta_xy E w _))) q423 :); have q425 := (Tropic.Lin.ofGood _ _ true q13 true _ _ q378 q424 :);
     have q428 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 57))) q425 _ q427 :); have q430 := (Tropic.Lin.plus _ _ _ _ _ q418 _ (Tropic.Lin.plus _ _ _ _ _ q428 _ q429) :);
     have q431 := (Tropic.Step.of_zero Mist.kit q71 true (Mist.Rule.bridge_eq _ _ q367) :); have q432 := (Tropic.Lin.ofGood Mist.kit q72 true q13 true q71 (Tropic.Pack.spot (Nat.pow 115 59)) q382 q431 :);
     have q433 := (Tropic.Lin.plus Mist.kit q72 true q13 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 29))) q321 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 59))) q432 :); have q460 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q205 _ q459) _ (Tropic.Lin.plus _ _ _ _ _ q433 _ q458) :); (Tropic.Lin.finish Mist.kit q72 true q13 true (Tropic.Pack.spot (Nat.pow 115 7)) (Tropic.spot_intro Mist.kit q72 7 q13 115 rfl rfl) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 0)) (Tropic.Pack.spot (Nat.pow 115 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 2)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 3)) (Tropic.Pack.spot (Nat.pow 115 4))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 115 2))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 6)) 2))) 2)
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 7)) (Tropic.Pack.spot (Nat.pow 115 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 4))))) 2)
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 9)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 115 51)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 52)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 51)) (Tropic.Pack.spot
     (Nat.pow 115 53))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 54))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 55)) (Tropic.Pack.spot (Nat.pow 115 56))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 115 54)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 57)) (Tropic.Pack.spot (Nat.pow 115 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 56)))) (Tropic.Pack.plus
     (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 58)) (Tropic.Pack.spot (Nat.pow 115 52))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 115 18)) (Tropic.Pack.spot (Nat.pow 115 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 19)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 20)) (Tropic.Pack.spot (Nat.pow 115 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 21)))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 22)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 22)))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 23)) (Tropic.Pack.spot (Nat.pow 115 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 115 21)) (Tropic.Pack.spot (Nat.pow 115 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 26))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 115 27)) (Tropic.Pack.spot (Nat.pow 115 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 29)) (Tropic.Pack.spot
     (Nat.pow 115 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 59)) (Tropic.Pack.spot (Nat.pow 115 53))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 115 31)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 21)) (Tropic.Pack.spot (Nat.pow 115 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 32)))) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 33)) (Tropic.Pack.spot (Nat.pow 115 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 32))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 115 35)) (Tropic.Pack.spot (Nat.pow 115 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 24))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 3)) 2) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 115 55))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 57))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 58))) 2)) (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 115 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 20))) 2) (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 23))) (Tropic.Pack.spot (Nat.pow 115 27)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 29))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 115 59)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 35))))))) (Tropic.Lin.plus _ _ _ _ _ q430 _ q460) 1 (@Tropic.checked _ q72 _ 115 rfl rfl)
     (Mist.Rule.bridge_s q7 q10 false q134 q334) :) :); have q463 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp Mist.kit q43 q22 q462) :); have q464 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q45 q23) true q463 :);
     have q465 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ (@Tropic.spot_intro _ q72 30 _ 115 rfl rfl) q464 :); have q466 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 30))) q465 (Tropic.Pack.spot (Nat.pow 115 33))
     (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q123 q446) :); have q472 := (fun (q467 : Tropic.Good Mist.kit true true q50) => have q468 := (Tropic.Step.prod_sign _ _ _ q53 rfl _ _ (Classical.byContradiction q154) q467 :);
     have q469 := (Mist.Rule.bridge_nn q19 q53 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q19 q53) (@And.left _ _ (@delta_compare E w P))) q468 :); have q470 := (Tropic.Step.prod_sign Mist.kit q4 r q7 rfl false true (@And.left _ _
     (@Mist.Abs.basic _ _ _ q3)) (Mist.Rule.bridge_nn r q19 true q161 q469) :); (Mist.Rule.bridge_pn q7 q10 false q134 (Tropic.Step.pow_even Mist.kit q5 q10 1 rfl) q470 :) :); have q473 := (Tropic.Lin.ofGood _ _ true q13 true _ _
     (@Tropic.spot_intro _ q72 41 _ 115 rfl rfl) (Mist.Rule.bridge_lr q50 q28 false q284 q472) :); have q474 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 41))) q473 2 :);
     have q475 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 35))) q457 _ q474 :); have q476 := (Tropic.Lin.plus _ _ _ _ _ q366 _ (Tropic.Lin.plus _ _ _ _ _ q466 _ q475) :); have q478 := (fun
     (q165 : Tropic.Good Mist.kit false false q22) => have q180 := (Tropic.Step.of_zero Mist.kit q23 true (Mist.Rule.log_z _ q165) :); have q181 := (Tropic.Lin.plus _ _ _ _ _ q145 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 12)))
     (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q117 q180) :); have q341 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q179 _ q181) _ q340 :); (Tropic.Lin.finish Mist.kit q72 true q13 true (Tropic.Pack.spot (Nat.pow 115 7))
     (Tropic.spot_intro Mist.kit q72 7 q13 115 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 115 0)) (Tropic.Pack.spot (Nat.pow 115 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 2)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 115 3)) (Tropic.Pack.spot (Nat.pow 115 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 2))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 5)) 1)
     (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 6)) 2))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 7)) (Tropic.Pack.spot
     (Nat.pow 115 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 4))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 9)))))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 17)) (Tropic.Pack.spot (Nat.pow 115 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 1)))) 2) (Tropic.Pack.times
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 20)) (Tropic.Pack.spot (Nat.pow 115 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 21)))) 2)) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 115 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 0)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 8)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 115 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 23)) (Tropic.Pack.spot (Nat.pow 115 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 25)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 21)) (Tropic.Pack.spot (Nat.pow 115 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 26)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 27)) (Tropic.Pack.spot (Nat.pow 115 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 26)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 115 29)) (Tropic.Pack.spot (Nat.pow 115 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 9)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 6)) (Tropic.Pack.spot
     (Nat.pow 115 36))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 37)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 38)) (Tropic.Pack.spot (Nat.pow 115 39)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 37))))) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 40)) (Tropic.Pack.spot (Nat.pow 115 39)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 11)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 30)) (Tropic.Pack.spot (Nat.pow 115 12))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 115 31)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 21)) (Tropic.Pack.spot (Nat.pow 115 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 32)))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 33)) (Tropic.Pack.spot (Nat.pow 115 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 115 35)) (Tropic.Pack.spot (Nat.pow 115 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 24)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 41))
     (Tropic.Pack.spot (Nat.pow 115 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 36)))) 2)))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 12)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 17))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 19))) 2)) (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 20))) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 23)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 27)) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 115 29)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 38)) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 40))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 30))) (Tropic.Pack.spot (Nat.pow 115 33))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 35))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 115 41))) 2))))) (Tropic.Lin.plus _ _ _ _ _ q341 _ q476) 1 (@Tropic.checked _ q72 _ 115 rfl rfl) (Mist.Rule.bridge_s q7 q10 false q134 q334) :) :); have q479 := (Mist.Rule.log_mul _ _ _ rfl
     (Tropic.Step.prod_nz _ _ _ _ rfl q164 q478) :); have q480 := (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q83 (Tropic.Step.of_zero Mist.kit q27 true q479) :); have q481 := (Tropic.Lin.plus _ _ _ _ _ q145 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 115 14))) q480 :); have q482 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q130) _ q481 :); have q487 := (fun (q483 : Tropic.Good Mist.kit true true q25) => Tropic.Step.prod_nz _ _ _ _ rfl q164 q478
     (Tropic.Step.sign_zero _ _ q485 q483) :); have q488 := (Mist.Rule.bridge_lr q25 q5 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q25 q5) (@And.left _ _ (@delta_xy E w P))) q487 :); have q489 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 115 16))) (Tropic.Lin.ofGood _ _ true q13 true _ _ q94 q488) _ q187 :); have q490 := (Tropic.Lin.plus _ _ _ _ _ q482 _ (Tropic.Lin.plus _ _ _ _ _ q489 _ q429) :); have q491 := (Tropic.Lin.plus _ _ _ _
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 29))) q321 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 30))) q465 :); have q492 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q205 _ q459) _
     (Tropic.Lin.plus _ _ _ _ _ q491 _ q458) :); (Tropic.Lin.finish Mist.kit q72 true q13 true (Tropic.Pack.spot (Nat.pow 115 7)) (@Tropic.spot_intro _ _ 7 _ 115 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 0)) (Tropic.Pack.spot
                                                    (Nat.pow 115 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 2)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 3))
                                                    (Tropic.Pack.spot (Nat.pow 115 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 2))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                    (Nat.pow 115 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 6)) 2))) 2) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 7)) (Tropic.Pack.spot (Nat.pow 115 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 4))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus
                                                    (Tropic.Pack.spot (Nat.pow 115 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 9)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                    (Nat.pow 115 10)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 11)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 115 10)) (Tropic.Pack.spot (Nat.pow 115 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 14))
                                                    (Tropic.Pack.spot (Nat.pow 115 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 16))
                                                    (Tropic.Pack.spot (Nat.pow 115 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 15)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 115 17)) (Tropic.Pack.spot (Nat.pow 115 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 1)))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 18))
                                                    (Tropic.Pack.spot (Nat.pow 115 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 19)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                    (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 20)) (Tropic.Pack.spot (Nat.pow 115 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 21)))) 2) (Tropic.Pack.plus (Tropic.Pack.times
                                                    (Tropic.Pack.spot (Nat.pow 115 22)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 8))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 23)) (Tropic.Pack.spot (Nat.pow 115 24)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 21)) (Tropic.Pack.spot (Nat.pow 115 25))) (Tropic.Pack.swap
                                                    (Tropic.Pack.spot (Nat.pow 115 26))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 27)) (Tropic.Pack.spot
                                                    (Nat.pow 115 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 29)) (Tropic.Pack.spot
                                                    (Nat.pow 115 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 9)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 30)) (Tropic.Pack.spot (Nat.pow 115 12)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 31)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 21)) (Tropic.Pack.spot (Nat.pow 115 31)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 32)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 33)) (Tropic.Pack.spot
                                                    (Nat.pow 115 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 32))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 35)) (Tropic.Pack.spot (Nat.pow 115 34)))
                                                    (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 24))))))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 115 3)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 115 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 16))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                    (Nat.pow 115 17))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 115 19)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 18)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                    (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 20))) 2) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 23))) (Tropic.Pack.spot (Nat.pow 115 27))))
                                                    (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 29))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 30)))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                    (Nat.pow 115 33)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 115 35))))))) (Tropic.Lin.plus _ _ _ _ _ q490 _ q492) 1 (@Tropic.checked _ q72 _ 115 rfl rfl)
                                                    (Mist.Rule.bridge_s q7 q10 false q134 q334) :)
   exact Classical.byContradiction q494)

lemma X_bounds (z) :
    let H := Real.exp (2 * E.logN w (pr z))
    let F := max (w.v (E.T.sigma z) ^ 2) (w.v (E.T.X z))
    H ≤ E.slack w * F ∧ F ≤ E.slack w * H := by
  dsimp only
  rw [metric]
  rcases eq_or_ne (pr z) 0 with h|h
  · rw [E.T.X_period h,h,logN_zero]; (set_option backward.isDefEq.respectTransparency false in
                                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                      let q3 := slack E w
                                      let q4 := E.delta w 0
                                      let q5 := DFunLike.coe (World.v w) 1
                                      let q6 := max ((q4 * Real.exp 0) ^ 2) q5
                                      let q7 := q3 * q6
                                      let q8 := q3 * Real.exp (2 * 0)
                                      let q9 := Tropic.Step.zero Mist.kit
                                      let q10 := Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q9
                                      let q11 := Tropic.Op.mul Mist.kit q4 (Real.exp q9)
                                      let q12 := Tropic.Op.pow Mist.kit q11 2
                                      let q13 := Tropic.Op.sup Mist.kit q12 q5
                                      let q14 := Real.log q13
                                      let q15 := Real.log q5
                                      let q16 := Real.log q3
                                      let q17 := Tropic.Op.add Mist.kit q16 q14
                                      let q18 := Tropic.Op.mul Mist.kit q3 q13
                                      let q19 := Real.log q18
                                      let q20 := Tropic.Op.sub Mist.kit q17 q19
                                      let q21 := Tropic.Op.sub Mist.kit (Real.log (Real.exp q10)) q19
                                      let q22 := Tropic.Op.add Mist.kit q16 (Real.log (Real.exp q10))
                                      let q23 := Tropic.Op.mul Mist.kit q3 (Real.exp q10)
                                      let q24 := Real.log q23
                                      let q25 := Tropic.Op.sub Mist.kit q22 q24
                                      let q26 := Tropic.Op.sub Mist.kit q14 q24
                                      let q27 := Tropic.Step.one Mist.kit
                                      let q28 : (Tropic.Basis Mist.kit) := { base := 43, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Real.exp q10)) fun h => q10)
                                                                               (Tropic.fork Mist.kit 2 (fun h => Tropic.Op.sub Mist.kit q14 q15) fun h => q15)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q14) fun h => q16)
                                                                               (Tropic.fork Mist.kit 6 (fun h => q17) fun h => q20))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q19) fun h => q21)
                                        (Tropic.fork Mist.kit 10 (fun h => q22) fun h => q25)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => q24) fun h => q26) (Tropic.fork Mist.kit 14 (fun h => Real.log q27) fun h =>
                                        Tropic.Op.sub Mist.kit (Real.log q27) q16))) }
                                      have q29 := Tropic.spot_intro Mist.kit q28 0 (Real.log (Real.exp q10)) 43 rfl rfl
                                      have q30 := Tropic.Lin.req _ _ _ _ q29 _ _ (Tropic.spot_intro Mist.kit q28 1 q10 43 rfl rfl) (Real.log_exp q10)
                                      have q31 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q30) 2
                                      have q32 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q28 2 _ 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 3 q15 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 4 q14 43 rfl rfl)
                                        (Tropic.Op.subRow Mist.kit q14 q15)
                                      have q33 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q32) 2
                                      have q34 := Tropic.Lin.radd Mist.kit q28 q20 (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.spot_intro Mist.kit q28 7 q20 43 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 43 8))
                                        (Tropic.spot_intro Mist.kit q28 8 q19 43 rfl rfl) q17 (Tropic.Pack.spot (Nat.pow 43 6)) (Tropic.spot_intro Mist.kit q28 6 q17 43 rfl rfl) (Tropic.Op.subRow Mist.kit q17 q19)
                                      have q35 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q28 5 q16 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 4 q14 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 6 q17 43 rfl rfl) rfl
                                      have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q35) _ q34
                                      have q37 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q31 _ q33) _ q36
                                      have q38 := Tropic.Op.subRow Mist.kit (Real.log (Real.exp q10)) q19
                                      have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q28 9 q21 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 8 q19 43 rfl rfl) _ _ q29 q38
                                      have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q28 5 q16 43 rfl rfl) _ _ q29 _ _ (Tropic.spot_intro Mist.kit q28 10 q22 43 rfl rfl) rfl
                                      have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q39) _ q40
                                      have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q28 13 q26 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 12 q24 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 4 q14 43 rfl rfl)
                                        (Tropic.Op.subRow Mist.kit q14 q24)
                                      have q43 := Tropic.spot_intro Mist.kit q28 14 (Real.log q27) 43 rfl rfl
                                      have q44 := Mist.Rule.eq_log _ q27 (@Mist.Abs.one ℂ Complex.instField (World.v w))
                                      have q45 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q28 3 q15 43 rfl rfl) _ _ q43 q44
                                      have q46 := Tropic.Lin.rzPlus _ _ _ q42 _ (Tropic.Lin.rzTimes _ _ _ q45 2)
                                      have q47 := Tropic.Lin.radd Mist.kit q28 q25 (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.spot_intro Mist.kit q28 11 q25 43 rfl rfl) q24 (Tropic.Pack.spot (Nat.pow 43 12))
                                        (Tropic.spot_intro Mist.kit q28 12 q24 43 rfl rfl) q22 (Tropic.Pack.spot (Nat.pow 43 10)) (Tropic.spot_intro Mist.kit q28 10 q22 43 rfl rfl) (Tropic.Op.subRow Mist.kit q22 q24)
                                      have q48 := Tropic.Lin.rzNeg Mist.kit q28 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 43 10)))) q47
                                      have q49 := Tropic.Lin.rzPlus _ _ _ q41 _ (Tropic.Lin.rzPlus _ _ _ q48 _ q46)
                                      have q50 := Tropic.Lin.ofZero _ _ true q21 _ (Tropic.Lin.rzPlus _ _ _ q37 _ q49)
                                      have q51 := Tropic.Step.prod_right _ (Mist.Rule.nat 2) _ q10 rfl rfl
                                      have q52 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro Mist.kit q28 1 q10 43 rfl rfl) (Tropic.Step.of_zero _ _ true q51)
                                      have q53 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))) q52 2
                                      have q55 := Mist.Rule.eq_sign _ q27 true (@Mist.Abs.one ℂ Complex.instField (World.v w))
                                      have q57 := fun (q54 : Tropic.Good Mist.kit true true q5) => have q56 := (@Iff.mp (Tropic.Good Mist.kit true true q5) (Tropic.Good Mist.kit true true q27) q55 q54 :); (Tropic.Step.pos_one _ q56 :)
                                      have q58 := Mist.Rule.bridge_l q13 q5 false (Tropic.Op.maxY Mist.kit q12 q5) q57
                                      have q59 := Tropic.Lin.ofGood _ _ true q21 false _ _ (@Tropic.spot_intro _ q28 2 _ 43 rfl rfl) q58
                                      have q60 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 2)) q59 2
                                      have q61 := Tropic.Lin.plus _ _ _ _ _ q50 _ (Tropic.Lin.plus _ _ _ _ _ q53 _ q60)
                                      have q64 := fun (q62 : Tropic.Good Mist.kit false false q3) => have q63 := (Mist.Rule.bridge_nn q27 q3 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q27 q3) (@And.left _ _ (@slack_basic E w)))
                                        (Tropic.Step.of_zero Mist.kit q3 true q62) :); (Tropic.Step.pos_one _ q63 :)
                                      have q67 := fun (q65 : Tropic.Good Mist.kit false false q13) => Mist.Rule.bridge_np q13 q5 false (Tropic.Op.maxY Mist.kit q12 q5) q57 (Tropic.Step.of_zero _ _ true q65)
                                      have q68 := Tropic.Step.prod_nz Mist.kit q3 q13 q18 (@Eq.refl ℝ q18) q64 q67
                                      have q69 := Tropic.Step.of_zero Mist.kit q20 true (Mist.Rule.log_mul _ _ _ rfl q68)
                                      have q70 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro Mist.kit q28 7 q20 43 rfl rfl) q69
                                      have q73 := fun (q71 : Tropic.Good Mist.kit false false (Real.exp q10)) => have q72 := (Tropic.Step.of_zero Mist.kit (Real.exp q10) true q71 :); (Mist.Rule.exp_pos _ q72 :)
                                      have q74 := Tropic.Step.prod_nz Mist.kit q3 (Real.exp q10) q23 rfl q64 q73
                                      have q75 := Tropic.Step.of_zero Mist.kit q25 false (Mist.Rule.log_mul _ _ _ rfl q74)
                                      have q76 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro Mist.kit q28 11 q25 43 rfl rfl) q75
                                      have q77 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))) q70 (Tropic.Pack.spot (Nat.pow 43 11)) q76
                                      have q79 := Tropic.Lin.rzPlus _ _ _ q47 _ (@Tropic.Lin.rzNeg _ q28 _ q42)
                                      have q80 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q28 15 _ 43 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q28 5 q16 43 rfl rfl) _ _ q43 (Tropic.Op.subRow Mist.kit (Real.log q27) q16)
                                      have q81 := Tropic.Lin.rzPlus _ _ _ q80 _ (Tropic.Lin.rzNeg _ _ _ q45)
                                      have q82 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q28 _ q30 _ (@Tropic.Lin.rzPlus _ q28 _ q32 _ (@Tropic.Lin.rzNeg _ q28 _ q40))) _ (Tropic.Lin.rzPlus _ _ _ q79 _ q81)
                                      have q85 := fun (q83 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q83)
                                      have q86 := Mist.Rule.eq_sign _ q9 false (Model.rho_zero E.toModel w)
                                      let q87 := Model.rho E.toModel w 0
                                      have q88 := @Iff.mp (Tropic.Good Mist.kit true false q87) (Tropic.Good Mist.kit true false q9) q86 (@And.left _ _ (@Model.rho_basic _ w _))
                                      have q89 := Tropic.Step.prod_sign _ _ _ q10 (@Eq.refl ℝ q10) _ _ (Classical.byContradiction q85) q88
                                      have q90 := Tropic.Lin.ofGood _ _ _ q26 false _ _ (Tropic.spot_intro Mist.kit q28 1 q10 43 rfl rfl) q89
                                      have q91 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q26 _ q82) (Tropic.Pack.spot (Nat.pow 43 1)) q90
                                      have q93 := Tropic.Step.pow_zero_link _ _ _ _ (@Eq.refl ℝ q12)
                                      have q96 := fun (q94 : ¬Tropic.Good Mist.kit true false (Real.exp q9)) => Mist.Rule.exp_pos _ (Tropic.Step.sign_cover _ _ q94)
                                      have q97 := @Iff.mpr (Tropic.Good Mist.kit true false q4) (Tropic.Good Mist.kit true false q9) (Mist.Rule.eq_sign _ q9 false (delta_zero E w)) q88
                                      have q98 := Tropic.Step.prod_sign _ _ _ q11 (@Eq.refl ℝ q11) _ _ q97 (Classical.byContradiction q96)
                                      have q99 := @Iff.mpr (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ q9 true (delta_zero E w)) (Tropic.Step.of_zero _ _ true (@Eq.refl ℝ q9))
                                      have q100 := Tropic.Step.prod_sign _ _ _ q11 (@Eq.refl ℝ q11) _ _ q99 (Classical.byContradiction q96)
                                      have q101 := @Iff.mpr (Tropic.Good Mist.kit false false q12) (Tropic.Good Mist.kit false false q11) q93 (Tropic.Step.sign_zero _ _ q98 q100)
                                      have q104 := fun (q92 : Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q13 q12)) => have q102 := (Mist.Rule.bridge_nn q13 q12 true (Tropic.Step.of_zero _ _ true q92)
                                        (Tropic.Step.of_zero _ _ true q101) :); (Mist.Rule.bridge_np q13 q5 false (Tropic.Op.maxY Mist.kit q12 q5) q57 q102 :)
                                      have q105 := Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp _ _ _ q104)
                                      have q106 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q14 q15) true q105
                                      have q107 := Tropic.Lin.ofGood _ _ _ q26 _ _ _ (@Tropic.spot_intro _ q28 2 _ 43 rfl rfl) q106
                                      have q108 := Tropic.Step.of_zero Mist.kit q25 true (Mist.Rule.log_mul _ _ _ rfl q74)
                                      have q109 := Tropic.Lin.ofGood Mist.kit q28 true q26 true q25 (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.spot_intro Mist.kit q28 11 q25 43 rfl rfl) q108
                                      have q110 := Mist.Rule.bridge_lr q27 q3 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q27 q3) (@And.left _ _ (@slack_basic E w))) (Tropic.Step.pos_one Mist.kit)
                                      have q111 := Tropic.Lin.ofGood _ _ true q26 true _ _ (@Tropic.spot_intro _ q28 15 _ 43 rfl rfl) q110
                                      have q112 := Tropic.Lin.plus Mist.kit q28 true q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 11))) q109 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15))) q111
                                      have q113 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) q107 _ q112
                                      have q115 := fun (q78 : ¬Tropic.Good Mist.kit true true q26) => Tropic.Lin.finish Mist.kit q28 true q26 true (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.spot_intro Mist.kit q28 13 q26 43 rfl rfl)
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1)))) (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 43 15)) (Tropic.Pack.spot (Nat.pow 43 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 3)) (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 43 14)))))))) (Tropic.Pack.spot (Nat.pow 43 1))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 43 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 15)))))) (Tropic.Lin.plus _ _ _ _ _ q91 _ q113) 0 (@Tropic.checked _ q28 _ 43 rfl rfl) q78
                                      have q116 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (Tropic.spot_intro Mist.kit q28 13 q26 43 rfl rfl) (Classical.byContradiction q115)
                                      have q117 := Tropic.Step.of_zero Mist.kit (Real.log q27) false Real.log_one
                                      have q118 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 43 14)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q43 q117) 2
                                      have q119 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) q116 _ q118
                                      have q120 := Tropic.Lin.plus _ _ _ _ _ q61 _ (Tropic.Lin.plus _ _ _ _ _ q77 _ q119)
                                      let q122 := Tropic.Op.sub Mist.kit (Real.exp q10) q18
                                      let q124 := Tropic.Op.sub Mist.kit q13 q23
                                      have q128 := @Iff.mp (q87 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q87 q27)) (Tropic.Op.leSub Mist.kit q87 q27) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
                                      have q130 := fun (q127 : ¬Tropic.Good Mist.kit true false q27) => Mist.Rule.bridge_np q87 q27 true q128 q127 (@And.left _ _ (@Model.rho_basic _ w _))
                                      have q132 := fun (q126 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q27 q3 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q27 q3) (@And.left _ _ (@slack_basic E w))) q126
                                        (Classical.byContradiction q130)
                                      have q135 := fun (q133 : ¬Tropic.Good Mist.kit true false (Real.exp q10)) => Mist.Rule.exp_pos _ (Tropic.Step.sign_cover _ _ q133)
                                      have q136 := Tropic.Step.prod_sign _ _ _ q23 rfl _ _ (Classical.byContradiction q132) (Classical.byContradiction q135)
                                      have q138 := fun (q125 : Tropic.Good Mist.kit true true q23) => Tropic.Step.prod_nz Mist.kit q3 (Real.exp q10) q23 (@Eq.refl ℝ q23) q64 q73 (Tropic.Step.sign_zero _ _ q136 q125)
                                      have q140 := fun (q123 : ¬Tropic.Good Mist.kit true true q124) => Mist.Rule.bridge_s _ _ false q123 q138 (Classical.byContradiction q115)
                                      have q141 := @Iff.mpr (q6 ≤ q8) (Tropic.Good Mist.kit true true q124) (Tropic.Op.leSub Mist.kit q13 q23) (Classical.byContradiction q140)
                                      have q145 := Mist.Rule.bridge_nn q13 q5 false (Tropic.Op.maxY Mist.kit q12 q5) (@Iff.mpr _ _ (@Mist.Rule.eq_sign q5 q27 _ (@Mist.Abs.one ℂ Complex.instField (World.v w)))
                                        (Classical.byContradiction q130))
                                      have q146 := Tropic.Step.prod_sign _ _ q13 q18 rfl _ false (Classical.byContradiction q132) q145
                                      have q148 := fun (q144 : Tropic.Good Mist.kit true true q18) => Tropic.Step.prod_nz Mist.kit q3 q13 q18 (@Eq.refl ℝ q18) q64 q67 (Tropic.Step.sign_zero _ _ q146 q144)
                                      have q151 := fun (q1 : ¬(Real.exp (2 * 0) ≤ q7 ∧ q6 ≤ q8)) => have q143 := (fun (q121 : Tropic.Good Mist.kit true true q122) => have q142 := (@Iff.mpr (Real.exp (2 * 0) ≤ q7)
                                        (Tropic.Good Mist.kit true true q122) (Tropic.Op.leSub Mist.kit (Real.exp q10) q18) q121 :); (q1 (And.intro q142 q141) :) :); have q149 := (Mist.Rule.bridge_s (Real.exp q10) q18 false q143 q148 :);
                                        (Tropic.Lin.finish Mist.kit q28 true q21 true (Tropic.Pack.spot (Nat.pow 43 9)) (@Tropic.spot_intro _ _ 9 _ 43 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))))) 2) (Tropic.Pack.times
                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 2)) (Tropic.Pack.spot (Nat.pow 43 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4))))) 2))
                                           (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))))
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 7)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 9)) (Tropic.Pack.spot (Nat.pow 43 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 0))))) (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 5)) (Tropic.Pack.spot (Nat.pow 43 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 11)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 10))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 43 13)) (Tropic.Pack.spot (Nat.pow 43 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 4)))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot
                                           (Nat.pow 43 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 14)))) 2))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 1))) 2) (Tropic.Pack.times
                                           (Tropic.Pack.spot (Nat.pow 43 2)) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 7))) (Tropic.Pack.spot (Nat.pow 43 11))) (Tropic.Pack.plus
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 43 13))) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 43 14)) 2)))) q120 0 (@Tropic.checked _ q28 _ 43 rfl rfl) q149 :)
                                      exact Classical.byContradiction q151)
  rw [E.T.X_of_ne h,map_mul,map_pow,metric]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := DFunLike.coe pr z
   let q4 := E.logN w q3
   let q5 := Real.exp (2 * q4)
   let q6 := slack E w
   let q7 := E.delta w q3
   let q8 := Real.exp q4
   let q9 := (q7 * q8) ^ 2
   let q10 := DFunLike.coe (World.v w) (Theta.x E.T q3)
   let q11 := max q9 (q9 * q10)
   let q12 := q6 * q11
   let q13 := q6 * q5
   let q14 := Tropic.Op.mul Mist.kit (Mist.Rule.nat 2) q4
   let q15 := Real.exp q14
   let q16 := Real.log q15
   let q17 := Tropic.Op.mul Mist.kit q7 q8
   let q18 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log q8)) (Real.log q17)
   let q19 := Tropic.Op.pow Mist.kit q17 2
   let q20 := Real.log q19
   let q21 := Real.log q10
   let q22 := Tropic.Op.mul Mist.kit q19 q10
   let q23 := Real.log q22
   let q24 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q20 q21) q23
   let q25 := Tropic.Op.sup Mist.kit q19 q22
   let q26 := Real.log q25
   let q27 := Tropic.Op.sub Mist.kit q26 q23
   let q28 := Real.log q6
   let q29 := Tropic.Op.add Mist.kit q28 q26
   let q30 := Tropic.Op.mul Mist.kit q6 q25
   let q31 := Real.log q30
   let q32 := Tropic.Op.sub Mist.kit q29 q31
   let q33 := Tropic.Op.sub Mist.kit q16 q31
   let q34 := Tropic.Op.pow Mist.kit q7 2
   let q35 := Tropic.Step.one Mist.kit
   let q36 := Tropic.Op.sup Mist.kit q35 q10
   let q37 := Real.log q36
   let q38 := Tropic.Op.sub Mist.kit q37 q21
   let q39 := Tropic.Op.mul Mist.kit q34 q36
   let q40 := Real.log q39
   let q41 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q34) q37) q40
   let q42 := Tropic.Op.mul Mist.kit q6 q39
   let q43 := Real.log q42
   let q44 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q28 q40) q43
   let q45 := Tropic.Op.mul Mist.kit q6 q15
   let q46 := Real.log q45
   let q47 := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q28 q16) q46
   let q48 := Tropic.Op.sub Mist.kit q26 q46
   let q49 : (Tropic.Basis Mist.kit) := { base := 75, env := Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q16) fun h => q14) (Tropic.fork Mist.kit 2
                                            (fun h => Real.log q8) fun h => q4)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log q7) fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log q8)) (Tropic.fork Mist.kit 6
                                            (fun h => q18) (Tropic.fork Mist.kit 7 (fun h => Real.log q17) fun h => q20)))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => q21) fun h =>
                                            Tropic.Op.add Mist.kit q20 q21) (Tropic.fork Mist.kit 11 (fun h => q24) (Tropic.fork Mist.kit 12 (fun h => q23) fun h => q27))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => q26)
                                            fun h => q28) (Tropic.fork Mist.kit 16 (fun h => q29) (Tropic.fork Mist.kit 17 (fun h => q32) fun h => q31))))) (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 20
     (Tropic.fork Mist.kit 19 (fun h => q33) fun h => Real.log q34) (Tropic.fork Mist.kit 21 (fun h => q38) fun h => q37)) (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 23 (fun h => Tropic.Op.add Mist.kit (Real.log q34) q37) fun h => q41)
     (Tropic.fork Mist.kit 25 (fun h => q40) (Tropic.fork Mist.kit 26 (fun h => Tropic.Op.add Mist.kit q28 q40) fun h => q44)))) (Tropic.fork Mist.kit 32 (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 28 (fun h => q43) fun h =>
     Tropic.Op.sub Mist.kit (Real.log q35) q43) (Tropic.fork Mist.kit 30 (fun h => Real.log q35) (Tropic.fork Mist.kit 31 (fun h => Tropic.Op.sub Mist.kit q26 q20) fun h => Tropic.Op.sub Mist.kit q37 (Real.log q35))))
     (Tropic.fork Mist.kit 34 (Tropic.fork Mist.kit 33 (fun h => Tropic.Op.add Mist.kit q28 q16) fun h => q47) (Tropic.fork Mist.kit 35 (fun h => q46) (Tropic.fork Mist.kit 36 (fun h => q48) fun h => Tropic.Op.sub Mist.kit q40 q28))))) }
   have q50 := Tropic.Lin.req _ _ _ _ (Tropic.spot_intro Mist.kit q49 0 q16 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q49 1 q14 75 rfl rfl) (Real.log_exp q14)
   have q51 := Tropic.spot_intro Mist.kit q49 2 (Real.log q8) 75 rfl rfl
   have q52 := Tropic.Lin.req _ _ _ _ q51 _ _ (Tropic.spot_intro Mist.kit q49 3 q4 75 rfl rfl) (Real.log_exp q4)
   have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q50) _ (Tropic.Lin.rzTimes _ _ _ q52 2)
   have q54 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q49 _ (@Tropic.Lin.radd _ q49 _ _ (@Tropic.spot_intro _ q49 4 _ 75 rfl rfl) _ _ q51 _ _ (@Tropic.spot_intro _ q49 5 _ 75 rfl rfl) rfl)) 2
   have q55 := Tropic.Lin.rzPlus _ _ _ q54 _ (@Tropic.Lin.rzTimes _ q49 _ (@Tropic.Lin.radd _ q49 q18 _ (@Tropic.spot_intro _ q49 6 q18 75 rfl rfl) _ _ (@Tropic.spot_intro _ q49 7 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q49 5 _ 75 rfl rfl)
     (@Tropic.Op.subRow _ _ _)) 2)
   have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ q49 q20 _ (@Tropic.spot_intro _ q49 8 q20 75 rfl rfl) _ _ (@Tropic.spot_intro _ q49 7 _ 75 rfl rfl) 1 2 (@Mist.Rule.log_pow q17 2)) _ (@Tropic.Lin.rzNeg _ q49 _
     (@Tropic.Lin.radd _ q49 q20 _ (@Tropic.spot_intro _ q49 8 q20 75 rfl rfl) q21 _ (@Tropic.spot_intro _ q49 9 q21 75 rfl rfl) _ _ (@Tropic.spot_intro _ q49 10 _ 75 rfl rfl) rfl))
   have q57 := Tropic.Lin.radd Mist.kit q49 q27 (Tropic.Pack.spot (Nat.pow 75 13)) (Tropic.spot_intro Mist.kit q49 13 q27 75 rfl rfl) q23 (Tropic.Pack.spot (Nat.pow 75 12)) (Tropic.spot_intro Mist.kit q49 12 q23 75 rfl rfl) q26
     (Tropic.Pack.spot (Nat.pow 75 14)) (Tropic.spot_intro Mist.kit q49 14 q26 75 rfl rfl) (Tropic.Op.subRow Mist.kit q26 q23)
   have q58 := Tropic.Lin.rzNeg Mist.kit q49 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 13)) (Tropic.Pack.spot (Nat.pow 75 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 14)))) q57
   have q59 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q49 15 q28 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q49 14 q26 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q49 16 q29 75 rfl rfl) rfl
   have q60 := Tropic.Lin.rzPlus _ _ _ q58 _ (Tropic.Lin.rzNeg _ _ _ q59)
   have q61 := Tropic.spot_intro Mist.kit q49 10 (Tropic.Op.add Mist.kit q20 q21) 75 rfl rfl
   have q62 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q20 q21) q23
   have q63 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q49 11 q24 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q49 12 q23 75 rfl rfl) _ _ q61 q62
   have q64 := Tropic.Lin.rzPlus _ _ _ q56 _ (Tropic.Lin.rzPlus _ _ _ q63 _ q60)
   have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q53 _ q55) _ q64
   have q66 := Tropic.Lin.radd Mist.kit q49 q32 (Tropic.Pack.spot (Nat.pow 75 17)) (Tropic.spot_intro Mist.kit q49 17 q32 75 rfl rfl) q31 (Tropic.Pack.spot (Nat.pow 75 18)) (Tropic.spot_intro Mist.kit q49 18 q31 75 rfl rfl) q29
     (Tropic.Pack.spot (Nat.pow 75 16)) (Tropic.spot_intro Mist.kit q49 16 q29 75 rfl rfl) (Tropic.Op.subRow Mist.kit q29 q31)
   have q67 := Tropic.Lin.radd Mist.kit q49 q33 (Tropic.Pack.spot (Nat.pow 75 19)) (Tropic.spot_intro Mist.kit q49 19 q33 75 rfl rfl) q31 (Tropic.Pack.spot (Nat.pow 75 18)) (Tropic.spot_intro Mist.kit q49 18 q31 75 rfl rfl) q16
     (Tropic.Pack.spot (Nat.pow 75 0)) (Tropic.spot_intro Mist.kit q49 0 q16 75 rfl rfl) (Tropic.Op.subRow Mist.kit q16 q31)
   have q68 := Tropic.Lin.rzNeg Mist.kit q49 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 19)) (Tropic.Pack.spot (Nat.pow 75 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 0)))) q67
   have q69 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ q49 _ _ (@Tropic.spot_intro _ q49 20 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q49 4 _ 75 rfl rfl) 1 2 (@Mist.Rule.log_pow q7 2))
   have q70 := Tropic.Lin.radd Mist.kit q49 q38 (Tropic.Pack.spot (Nat.pow 75 21)) (Tropic.spot_intro Mist.kit q49 21 q38 75 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 75 9)) (Tropic.spot_intro Mist.kit q49 9 q21 75 rfl rfl) q37
     (Tropic.Pack.spot (Nat.pow 75 22)) (Tropic.spot_intro Mist.kit q49 22 q37 75 rfl rfl) (Tropic.Op.subRow Mist.kit q37 q21)
   have q71 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q49 20 _ 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q49 22 q37 75 rfl rfl) _ _ (@Tropic.spot_intro _ q49 23 _ 75 rfl rfl) rfl
   have q72 := Tropic.Lin.rzPlus _ _ _ q69 _ (Tropic.Lin.rzPlus _ _ _ q70 _ q71)
   have q73 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q66 _ q68) _ q72
   have q74 := Tropic.spot_intro Mist.kit q49 23 (Tropic.Op.add Mist.kit (Real.log q34) q37) 75 rfl rfl
   have q75 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q34) q37) q40
   have q76 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q49 24 q41 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q49 25 q40 75 rfl rfl) _ _ q74 q75
   have q77 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q49 15 q28 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q49 25 q40 75 rfl rfl) _ _ (@Tropic.spot_intro _ q49 26 _ 75 rfl rfl) rfl
   have q78 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q76) _ q77
   have q79 := Tropic.spot_intro Mist.kit q49 30 (Real.log q35) 75 rfl rfl
   have q80 := Tropic.spot_intro Mist.kit q49 29 (Tropic.Op.sub Mist.kit (Real.log q35) q43) 75 rfl rfl
   have q81 := Tropic.Lin.radd _ _ _ _ q80 _ _ (Tropic.spot_intro Mist.kit q49 28 q43 75 rfl rfl) _ _ q79 (Tropic.Op.subRow Mist.kit (Real.log q35) q43)
   have q82 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro Mist.kit q49 1 q14 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q49 3 q4 75 rfl rfl) _ _ (Mist.Rule.scaleLeft _ _ _ (@Eq.refl ℝ q14))
   have q83 := Tropic.Lin.rzPlus _ _ _ q81 _ (Tropic.Lin.rzNeg _ _ _ q82)
   have q84 := Tropic.spot_intro Mist.kit q49 26 (Tropic.Op.add Mist.kit q28 q40) 75 rfl rfl
   have q85 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q28 q40) q43
   have q86 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q49 27 q44 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q49 28 q43 75 rfl rfl) _ _ q84 q85
   have q87 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q86) _ q83
   have q88 := Tropic.Lin.rzPlus _ _ _ q73 _ (Tropic.Lin.rzPlus _ _ _ q78 _ q87)
   have q89 := Tropic.Lin.ofZero _ _ true q33 _ (Tropic.Lin.rzPlus _ _ _ q65 _ q88)
   let q93 := Model.rho E.toModel w q3
   have q94 := @Iff.mp (q93 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q93 q35)) (Tropic.Op.leSub Mist.kit q93 q35) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w q3)))
   have q96 := fun (q92 : ¬Tropic.Good Mist.kit true false q35) => Mist.Rule.bridge_np q93 q35 true q94 q92 (@And.left _ _ (@Model.rho_basic _ w q3))
   have q98 := fun (q91 : ¬Tropic.Good Mist.kit true false q6) => Mist.Rule.bridge_np q35 q6 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q35 q6) (@And.left _ _ (@slack_basic E w))) q91 (Classical.byContradiction q96)
   have q100 := Mist.Rule.bridge_nn q36 q10 false (Tropic.Op.maxY Mist.kit q35 q10) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
   have q104 := fun (q90 : Tropic.Good Mist.kit false false q7) => have q99 := (@Iff.mpr (Tropic.Good Mist.kit false false q34) (Tropic.Good Mist.kit false false q7) (Tropic.Step.pow_zero_link Mist.kit q7 q34 1 rfl) q90 :);
     have q101 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero _ _ true q99) q100 :); have q102 := (Tropic.Step.prod_sign _ _ _ q42 rfl _ true (Classical.byContradiction q98) q101 :);
     have q103 := (Mist.Rule.bridge_nn q35 q42 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q35 q42) (@And.right _ _ (@delta_x E w q3 h))) q102 :); (Tropic.Step.pos_one _ q103 :)
   have q107 := fun (q105 : Tropic.Good Mist.kit false false q8) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q8 true q105)
   have q108 := Tropic.Step.prod_nz Mist.kit q7 q8 q17 rfl q104 q107
   have q109 := Tropic.Step.of_zero Mist.kit q18 true (Mist.Rule.log_mul _ _ _ rfl q108)
   have q110 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro Mist.kit q49 6 q18 75 rfl rfl) q109
   have q111 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 6))) q110 2
   have q113 := Tropic.Step.pow_zero_link _ _ _ _ (@Eq.refl ℝ q19)
   have q116 := fun (q112 : Tropic.Good Mist.kit false false q19) => have q114 := (@Iff.mp (Tropic.Good Mist.kit false false q19) (Tropic.Good Mist.kit false false q17) q113 q112 :);
     (Tropic.Step.prod_nz Mist.kit q7 q8 q17 (@Eq.refl ℝ q17) q104 q107 q114 :)
   have q119 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro Mist.kit q49 8 q20 75 rfl rfl) _ _ (@Tropic.spot_intro _ q49 7 _ 75 rfl rfl) _ _ (Mist.Rule.log_pow q17 2)
   have q120 := Tropic.spot_intro Mist.kit q49 31 (Tropic.Op.sub Mist.kit q26 q20) 75 rfl rfl
   have q121 := Tropic.Lin.radd _ _ _ _ q120 _ _ (Tropic.spot_intro Mist.kit q49 8 q20 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q49 14 q26 75 rfl rfl) (Tropic.Op.subRow Mist.kit q26 q20)
   have q122 := Tropic.Lin.rzPlus _ _ _ q119 _ (Tropic.Lin.rzNeg _ _ _ q121)
   have q123 := Tropic.Lin.rzPlus _ _ _ q122 _ (@Tropic.Lin.rzPlus _ q49 _ (Tropic.Lin.rzNeg _ _ _ q59) _ q66)
   have q124 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q53 _ q55) _ q123
   have q125 := Tropic.spot_intro Mist.kit q49 32 (Tropic.Op.sub Mist.kit q37 (Real.log q35)) 75 rfl rfl
   have q126 := Tropic.Lin.radd _ _ _ _ q125 _ _ q79 _ _ (Tropic.spot_intro Mist.kit q49 22 q37 75 rfl rfl) (Tropic.Op.subRow Mist.kit q37 (Real.log q35))
   have q127 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q68 _ q69) _ (Tropic.Lin.rzPlus _ _ _ q126 _ q71)
   have q128 := Tropic.Lin.rzPlus _ _ _ q127 _ (Tropic.Lin.rzPlus _ _ _ q78 _ q87)
   have q129 := Tropic.Lin.ofZero _ _ true q33 _ (Tropic.Lin.rzPlus _ _ _ q124 _ q128)
   have q134 := fun (q130 : Tropic.Good Mist.kit true true q19) => have q131 := (Tropic.Step.sign_zero _ _ (Tropic.Step.pow_even Mist.kit q17 q19 1 rfl) q130 :); have q132 := (@Iff.mp (Tropic.Good Mist.kit false false q19)
     (Tropic.Good Mist.kit false false q17) q113 q131 :); (Tropic.Step.prod_nz Mist.kit q7 q8 q17 (@Eq.refl ℝ q17) q104 q107 q132 :)
   have q135 := Mist.Rule.bridge_l q25 q19 false (Tropic.Op.maxX Mist.kit q19 q22) q134
   have q136 := Tropic.Lin.ofGood _ _ true q33 false _ _ q120 q135
   have q141 := fun (q137 : Tropic.Good Mist.kit false false q6) => have q138 := (Mist.Rule.bridge_nn q39 q6 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q39 q6) (@And.left _ _ (@delta_x E w q3 h))) (Tropic.Step.of_zero Mist.kit q6 true q137) :);
     have q139 := (Tropic.Step.prod_sign _ _ q39 q42 rfl _ true (Classical.byContradiction q98) q138 :); have q140 := (Mist.Rule.bridge_nn q35 q42 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q35 q42) (@And.right _ _ (@delta_x E w q3 h))) q139 :);
     (Tropic.Step.pos_one _ q140 :)
   have q144 := fun (q142 : Tropic.Good Mist.kit false false q25) => Mist.Rule.bridge_np q25 q19 false (Tropic.Op.maxX Mist.kit q19 q22) q134 (Tropic.Step.of_zero _ _ true q142)
   have q145 := Tropic.Step.prod_nz Mist.kit q6 q25 q30 (@Eq.refl ℝ q30) q141 q144
   have q146 := Tropic.Step.of_zero Mist.kit q32 true (Mist.Rule.log_mul _ _ _ rfl q145)
   have q147 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro Mist.kit q49 17 q32 75 rfl rfl) q146
   have q148 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 31)) q136 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 17))) q147
   have q149 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q129 _ q111) _ q148
   have q154 := fun (q150 : Tropic.Good Mist.kit false false q34) => have q151 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Tropic.Step.of_zero _ _ true q150) q100 :); have q152 := (Tropic.Step.prod_sign _ _ _ q42 rfl _ true
     (Classical.byContradiction q98) q151 :); have q153 := (Mist.Rule.bridge_nn q35 q42 true (@Iff.mp _ _ (@Tropic.Op.leSub _ q35 q42) (@And.right _ _ (@delta_x E w q3 h))) q152 :); (Tropic.Step.pos_one _ q153 :)
   have q157 := fun (q155 : Tropic.Good Mist.kit false false q36) => Mist.Rule.bridge_np q36 q35 false (Tropic.Op.maxX Mist.kit q35 q10) (Tropic.Step.pos_one Mist.kit) (Tropic.Step.of_zero _ _ true q155)
   have q158 := Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q154 q157)
   have q159 := Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro Mist.kit q49 24 q41 75 rfl rfl) (Tropic.Step.of_zero Mist.kit q41 false q158)
   have q160 := Mist.Rule.bridge_np q36 q35 false (Tropic.Op.maxX Mist.kit q35 q10) (Tropic.Step.pos_one Mist.kit)
   have q164 := Tropic.Step.prod_nz Mist.kit q6 q39 q42 (@Eq.refl ℝ q42) q141 (Tropic.Step.prod_nz _ _ _ _ rfl q154 q157)
   have q165 := Tropic.Step.of_zero Mist.kit q44 false (Mist.Rule.log_mul _ _ _ rfl q164)
   have q166 := Tropic.Lin.ofGood Mist.kit q49 true q33 false q44 (Tropic.Pack.spot (Nat.pow 75 27)) (Tropic.spot_intro Mist.kit q49 27 q44 75 rfl rfl) q165
   have q167 := Mist.Rule.bridge_lr q35 q42 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q35 q42) (@And.right _ _ (@delta_x E w q3 h))) (Tropic.Step.pos_one Mist.kit)
   have q168 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 27)) q166 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 29))) (Tropic.Lin.ofGood _ _ true q33 true _ _ q80 q167)
   let q171 := Tropic.Op.sub Mist.kit q15 q30
   let q173 := Tropic.Op.sub Mist.kit q25 q45
   have q177 := fun (q175 : Tropic.Good Mist.kit false false q15) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q15 true q175)
   have q180 := fun (q178 : ¬Tropic.Good Mist.kit true false q15) => Mist.Rule.exp_pos _ (Tropic.Step.sign_cover _ _ q178)
   have q181 := Tropic.Step.prod_sign _ _ _ q45 rfl _ _ (Classical.byContradiction q98) (Classical.byContradiction q180)
   have q183 := fun (q174 : Tropic.Good Mist.kit true true q45) => Tropic.Step.prod_nz Mist.kit q6 q15 q45 (@Eq.refl ℝ q45) q141 q177 (Tropic.Step.sign_zero _ _ q181 q174)
   have q185 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q49 _ (@Tropic.Lin.radd _ q49 q18 _ (Tropic.spot_intro Mist.kit q49 6 q18 75 rfl rfl) _ _ (@Tropic.spot_intro _ q49 7 _ 75 rfl rfl) _ _ (@Tropic.spot_intro _ q49 5 _ 75 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) 2
   have q186 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q49 _ (@Tropic.Lin.radd _ q49 _ _ (@Tropic.spot_intro _ q49 4 _ 75 rfl rfl) _ _ q51 _ _ (@Tropic.spot_intro _ q49 5 _ 75 rfl rfl) rfl) 2) _ q185
   have q187 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q49 _ q50 _ (@Tropic.Lin.rzTimes _ q49 _ (@Tropic.Lin.rzNeg _ q49 _ q52) 2)) _ q186
   have q188 := Tropic.Lin.rzPlus _ _ _ q187 _ (@Tropic.Lin.rzPlus _ q49 _ (@Tropic.Lin.rzPlus _ q49 _ (@Tropic.Lin.rzNeg _ q49 _ q119) _ (@Tropic.Lin.radd _ q49 q20 _ (Tropic.spot_intro Mist.kit q49 8 q20 75 rfl rfl) q21 _
     (Tropic.spot_intro Mist.kit q49 9 q21 75 rfl rfl) _ _ q61 rfl)) _ (@Tropic.Lin.rzPlus _ q49 _ (@Tropic.Lin.rzNeg _ q49 _ q63) _ q57))
   have q189 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q49 q28 _ (Tropic.spot_intro Mist.kit q49 15 q28 75 rfl rfl) q16 _ (Tropic.spot_intro Mist.kit q49 0 q16 75 rfl rfl) _ _ (@Tropic.spot_intro _ q49 33 _ 75 rfl rfl) rfl)
   have q190 := Tropic.spot_intro Mist.kit q49 33 (Tropic.Op.add Mist.kit q28 q16) 75 rfl rfl
   have q191 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q28 q16) q46
   have q192 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q49 34 q47 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q49 35 q46 75 rfl rfl) _ _ q190 q191
   have q193 := Tropic.Lin.radd Mist.kit q49 q48 (Tropic.Pack.spot (Nat.pow 75 36)) (Tropic.spot_intro Mist.kit q49 36 q48 75 rfl rfl) q46 (Tropic.Pack.spot (Nat.pow 75 35)) (Tropic.spot_intro Mist.kit q49 35 q46 75 rfl rfl) q26
     (Tropic.Pack.spot (Nat.pow 75 14)) (Tropic.spot_intro Mist.kit q49 14 q26 75 rfl rfl) (Tropic.Op.subRow Mist.kit q26 q46)
   have q194 := Tropic.Lin.rzNeg Mist.kit q49 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 36)) (Tropic.Pack.spot (Nat.pow 75 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 14)))) q193
   have q195 := Tropic.spot_intro Mist.kit q49 4 (Real.log q7) 75 rfl rfl
   have q196 := Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ q49 20 _ 75 rfl rfl) _ _ q195 _ _ (Mist.Rule.log_pow q7 2)
   have q197 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q189 _ q192) _ (Tropic.Lin.rzPlus _ _ _ q194 _ q196)
   have q198 := Tropic.spot_intro Mist.kit q49 37 (Tropic.Op.sub Mist.kit q40 q28) 75 rfl rfl
   have q199 := Tropic.Lin.radd _ _ _ _ q198 _ _ (Tropic.spot_intro Mist.kit q49 15 q28 75 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q49 25 q40 75 rfl rfl) (Tropic.Op.subRow Mist.kit q40 q28)
   have q200 := Tropic.Lin.rzPlus _ _ _ q76 _ (Tropic.Lin.rzPlus _ _ _ q199 _ q82)
   have q201 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q49 _ (@Tropic.Lin.rzNeg _ q49 _ q70) _ (@Tropic.Lin.rzNeg _ q49 _ q71)) _ q200
   have q202 := Tropic.Lin.rzPlus _ _ _ q188 _ (Tropic.Lin.rzPlus _ _ _ q197 _ q201)
   have q203 := Tropic.Step.of_zero Mist.kit q18 false (Mist.Rule.log_mul _ _ _ rfl q108)
   have q204 := Tropic.Lin.ofGood Mist.kit q49 true q48 false q18 (Tropic.Pack.spot (Nat.pow 75 6)) (Tropic.spot_intro Mist.kit q49 6 q18 75 rfl rfl) q203
   have q205 := Tropic.Lin.times Mist.kit q49 true q48 (Tropic.Pack.spot (Nat.pow 75 6)) q204 2
   have q206 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q48 _ q202) _ q205
   have q209 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q49 _ (@Tropic.Lin.rzNeg _ q49 _ q52) 2) _ (@Tropic.Lin.rzTimes _ q49 _ (@Tropic.Lin.radd _ q49 _ _ q195 _ _ q51 _ _ (@Tropic.spot_intro _ q49 5 _ 75 rfl rfl) rfl) 2)
   have q210 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q50 _ q209) _ (@Tropic.Lin.rzPlus _ q49 _ (@Tropic.Lin.rzPlus _ q49 _ q185 _ (@Tropic.Lin.rzNeg _ q49 _ q119)) _ (@Tropic.Lin.rzPlus _ q49 _ q121 _ q189))
   have q211 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q49 _ (@Tropic.Lin.rzPlus _ q49 _ q192 _ q194) _ (@Tropic.Lin.rzPlus _ q49 _ q196 _ (@Tropic.Lin.rzNeg _ q49 _ q126))) _ (@Tropic.Lin.rzPlus _ q49 _ (@Tropic.Lin.rzPlus _ q49 _
     (@Tropic.Lin.rzNeg _ q49 _ q71) _ q76) _ (Tropic.Lin.rzPlus _ _ _ q199 _ q82))
   have q212 := Tropic.Lin.ofZero _ _ true q48 _ (Tropic.Lin.rzPlus _ _ _ q210 _ q211)
   have q213 := Tropic.Step.prod_nz Mist.kit q6 q15 q45 rfl q141 q177
   have q214 := Tropic.Step.of_zero Mist.kit q47 true (Mist.Rule.log_mul _ _ _ rfl q213)
   have q215 := Tropic.Lin.ofGood Mist.kit q49 true q48 true q47 (Tropic.Pack.spot (Nat.pow 75 34)) (Tropic.spot_intro Mist.kit q49 34 q47 75 rfl rfl) q214
   have q216 := Mist.Rule.bridge_np q25 q19 false (Tropic.Op.maxX Mist.kit q19 q22) q134
   have q221 := Tropic.Step.of_zero Mist.kit (Real.log q35) false Real.log_one
   have q222 := Mist.Rule.bridge_l q36 q35 false (Tropic.Op.maxX Mist.kit q35 q10) (Tropic.Step.pos_one Mist.kit)
   have q223 := Tropic.Lin.ofGood _ _ true q48 false _ _ q125 q222
   have q224 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 30)) (Tropic.Lin.ofGood _ _ _ q48 _ _ _ q79 q221) (Tropic.Pack.spot (Nat.pow 75 32)) q223
   have q225 := Tropic.Lin.ofGood Mist.kit q49 true q48 true q41 (Tropic.Pack.spot (Nat.pow 75 24)) (Tropic.spot_intro Mist.kit q49 24 q41 75 rfl rfl) (Tropic.Step.of_zero Mist.kit q41 true q158)
   have q229 := fun (q226 : Tropic.Good Mist.kit true true q39) => have q227 := (Tropic.Step.prod_sign _ _ _ q42 rfl _ _ (Classical.byContradiction q98) q226 :); have q228 := (Mist.Rule.bridge_nn q35 q42 true (@Iff.mp _ _
     (@Tropic.Op.leSub _ q35 q42) (@And.right _ _ (@delta_x E w q3 h))) q227 :); (Tropic.Step.pos_one _ q228 :)
   have q230 := Mist.Rule.bridge_lr q39 q6 false (@Iff.mp _ _ (@Tropic.Op.leSub _ q39 q6) (@And.left _ _ (@delta_x E w q3 h))) q229
   have q231 := Tropic.Lin.ofGood _ _ true q48 true _ _ q198 q230
   have q232 := Tropic.Lin.plus Mist.kit q49 true q48 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 24))) q225 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 37))) q231
   have q254 := fun (q184 : ¬Tropic.Good Mist.kit true true q48) => have q235 := (fun (q208 : Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q25 q19)) => have q217 := (Mist.Rule.bridge_lr q25 q19 false
     (Tropic.Step.of_zero _ _ true q208) q216 :); have q218 := (Tropic.Lin.ofGood _ _ true q48 true _ _ q120 q217 :); have q219 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 31))) q218 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 75 34))) q215 :); have q220 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q212 _ q205) _ q219 :); have q233 := (Tropic.Lin.plus _ _ _ _ _ q220 _ (Tropic.Lin.plus _ _ _ _ _ q224 _ q232) :);
     (Tropic.Lin.finish Mist.kit q49 true q48 true (Tropic.Pack.spot (Nat.pow 75 36)) (Tropic.spot_intro Mist.kit q49 36 q48 75 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 1)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 2))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 3))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 4)) (Tropic.Pack.spot (Nat.pow 75 2))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 5)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 6)) (Tropic.Pack.spot (Nat.pow 75 7))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 75 5))))) 2) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 7)) 2))))) (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 31)) (Tropic.Pack.spot (Nat.pow 75 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 75 15)) (Tropic.Pack.spot (Nat.pow 75 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 33)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 34))
     (Tropic.Pack.spot (Nat.pow 75 35))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 33)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 36)) (Tropic.Pack.spot (Nat.pow 75 35))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 75 14)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 4)) 2))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 32)) (Tropic.Pack.spot (Nat.pow 75 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 22))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 20)) (Tropic.Pack.spot (Nat.pow 75 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 24))
     (Tropic.Pack.spot (Nat.pow 75 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 37)) (Tropic.Pack.spot (Nat.pow 75 15))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 75 25)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 3)) 2))))))) (Tropic.Pack.times (Tropic.Pack.spot
     (Nat.pow 75 6)) 2)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 34))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 30))
     (Tropic.Pack.spot (Nat.pow 75 32))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 37)))))) q233 0 (@Tropic.checked _ q49 _ 75 rfl rfl) q184 :) :);
     have q236 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp _ _ _ q235) :); have q239 := (fun (q207 : Tropic.Good Mist.kit false false q10) => have q237 := (Tropic.Step.prod_sign _ _ _ _ rfl false _
     (Tropic.Step.pow_even Mist.kit q17 q19 1 rfl) (Tropic.Step.of_zero Mist.kit q10 true q207) :); (Mist.Rule.bridge_np q25 q19 false (Tropic.Op.maxX Mist.kit q19 q22) q134 (Mist.Rule.bridge_nn q25 q22 true q236 q237) :) :);
     have q240 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q116 q239) :); have q241 := (Tropic.Lin.ofGood _ _ _ q48 _ _ _ (Tropic.spot_intro Mist.kit q49 11 q24 75 rfl rfl)
     (Tropic.Step.of_zero Mist.kit q24 false q240) :); have q242 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp _ _ _ q235) :); have q243 := (Tropic.Lin.ofGood Mist.kit q49 true q48 true q27 (Tropic.Pack.spot (Nat.pow 75 13))
     (Tropic.spot_intro Mist.kit q49 13 q27 75 rfl rfl) (Tropic.Step.of_zero Mist.kit q27 true q242) :); have q244 := (Tropic.Lin.plus Mist.kit q49 true q48 (Tropic.Pack.spot (Nat.pow 75 11)) q241 (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 13))) q243 :); have q248 := (fun (q245 : Tropic.Good Mist.kit true true q10) => have q246 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit q17 q19 1 rfl) q245 :);
     (Mist.Rule.bridge_np q25 q19 false (Tropic.Op.maxX Mist.kit q19 q22) q134 (Mist.Rule.bridge_nn q25 q22 true q236 q246) :) :); have q249 := (Mist.Rule.bridge_l q36 q10 false (Tropic.Op.maxY Mist.kit q35 q10) q248 :);
     have q250 := (Tropic.Lin.ofGood _ _ true q48 false _ _ (Tropic.spot_intro Mist.kit q49 21 q38 75 rfl rfl) q249 :); have q251 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 34))) q215 (Tropic.Pack.spot
     (Nat.pow 75 21)) q250 :); have q252 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q206 _ q244) _ (Tropic.Lin.plus _ _ _ _ _ q251 _ q232) :);
     (Tropic.Lin.finish Mist.kit q49 true q48 true (Tropic.Pack.spot (Nat.pow 75 36)) (Tropic.spot_intro Mist.kit q49 36 q48 75 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 1)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 2))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 3))))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 4)) (Tropic.Pack.spot (Nat.pow 75 2))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 75 5)))) 2) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 6)) (Tropic.Pack.spot (Nat.pow 75 7))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 75 5))))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 7)) 2))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 8)) (Tropic.Pack.spot (Nat.pow 75 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 10))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 75 11)) (Tropic.Pack.spot (Nat.pow 75 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 13)) (Tropic.Pack.spot
        (Nat.pow 75 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 14))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 15))
        (Tropic.Pack.spot (Nat.pow 75 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 33))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 34)) (Tropic.Pack.spot (Nat.pow 75 35))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 75 33))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 36)) (Tropic.Pack.spot (Nat.pow 75 35))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 75 14))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 4)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 21)) (Tropic.Pack.spot (Nat.pow 75 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 22))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 75 20)) (Tropic.Pack.spot (Nat.pow 75 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 23)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 24))
        (Tropic.Pack.spot (Nat.pow 75 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 23)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 37)) (Tropic.Pack.spot (Nat.pow 75 15)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 25)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 3)) 2)))))))) (Tropic.Pack.times
        (Tropic.Pack.spot (Nat.pow 75 6)) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 75 34))) (Tropic.Pack.spot (Nat.pow 75 21))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 37)))))) q252 0
        (@Tropic.checked _ q49 _ 75 rfl rfl) q184 :)
   have q256 := fun (q172 : ¬Tropic.Good Mist.kit true true q173) => Mist.Rule.bridge_s _ _ false q172 q183 (Classical.byContradiction q254)
   have q257 := @Iff.mpr (q11 ≤ q13) (Tropic.Good Mist.kit true true q173) (Tropic.Op.leSub Mist.kit q25 q45) (Classical.byContradiction q256)
   have q261 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Theta.x E.T q3)
   have q262 := Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q22) false false (Tropic.Step.pow_even Mist.kit q17 q19 1 rfl) (And.left q261)
   have q263 := Mist.Rule.bridge_nn q25 q22 false (Tropic.Op.maxY Mist.kit q19 q22) q262
   have q264 := Tropic.Step.prod_sign _ _ q25 q30 rfl _ false (Classical.byContradiction q98) q263
   have q266 := fun (q260 : Tropic.Good Mist.kit true true q30) => Tropic.Step.prod_nz Mist.kit q6 q25 q30 (@Eq.refl ℝ q30) q141 q144 (Tropic.Step.sign_zero _ _ q264 q260)
   have q286 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 24)) q159 _ q168
   have q289 := fun (q1 : ¬(q5 ≤ q12 ∧ q11 ≤ q13)) => have q259 := (fun (q170 : Tropic.Good Mist.kit true true q171) => have q258 := (@Iff.mpr (q5 ≤ q12) (Tropic.Good Mist.kit true true q171) (Tropic.Op.leSub Mist.kit q15 q30) q170 :); (q1
     (And.intro q258 q257) :) :); have q268 := (fun (q118 : Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q36 q35)) => have q161 := (Mist.Rule.bridge_lr q36 q35 false (Tropic.Step.of_zero _ _ true q118) q160 :);
     have q162 := (Tropic.Lin.ofGood _ _ true q33 true _ _ q125 q161 :); have q163 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 32))) q162 (Tropic.Pack.spot (Nat.pow 75 24)) q159 :);
     have q169 := (Tropic.Lin.plus _ _ _ _ _ q149 _ (Tropic.Lin.plus _ _ _ _ _ q163 _ q168) :); (Tropic.Lin.finish Mist.kit q49 true q33 true (Tropic.Pack.spot (Nat.pow 75 19)) (Tropic.spot_intro Mist.kit q49 19 q33 75 rfl rfl)
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 0)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 1))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 3)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 4)) (Tropic.Pack.spot (Nat.pow 75 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 5))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 6))
     (Tropic.Pack.spot (Nat.pow 75 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 5)))) 2))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 8)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 7)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 31)) (Tropic.Pack.spot (Nat.pow 75 8))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 14)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 15)) (Tropic.Pack.spot (Nat.pow 75 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 16)))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 17)) (Tropic.Pack.spot (Nat.pow 75 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 19)) (Tropic.Pack.spot (Nat.pow 75 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 0))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times
     (Tropic.Pack.spot (Nat.pow 75 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 4)) 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 32)) (Tropic.Pack.spot
     (Nat.pow 75 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 20)) (Tropic.Pack.spot (Nat.pow 75 22))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 23)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 24)) (Tropic.Pack.spot (Nat.pow 75 25))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 15)) (Tropic.Pack.spot (Nat.pow 75 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 26))))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 27)) (Tropic.Pack.spot (Nat.pow 75 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 75 29)) (Tropic.Pack.spot (Nat.pow 75 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 30)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 1)) 1) (Tropic.Pack.swap
     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 3)) 2))))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 6))) 2)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 31)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 32))) (Tropic.Pack.spot (Nat.pow 75 24))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 27)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 29)))))) q169 0 (@Tropic.checked _ q49 _ 75 rfl rfl) (Mist.Rule.bridge_s q15 q30 false q259 q266) :) :); have q269 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp _ _ _ q268) :); have q272 := (fun
     (q117 : Tropic.Good Mist.kit false false q10) => have q270 := (Mist.Rule.bridge_nn q36 q10 true q269 (Tropic.Step.of_zero Mist.kit q10 true q117) :); (Mist.Rule.bridge_np q36 q35 false (Tropic.Op.maxX Mist.kit q35 q10)
     (Tropic.Step.pos_one Mist.kit) q270 :) :); have q273 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q116 q272) :); have q274 := (Tropic.Lin.ofGood _ _ _ q33 _ _ _ (Tropic.spot_intro Mist.kit q49 11 q24 75 rfl rfl)
     (Tropic.Step.of_zero Mist.kit q24 true q273) :); have q277 := (fun (q275 : Tropic.Good Mist.kit true true q22) => Tropic.Step.prod_nz _ _ _ _ rfl q116 q272 (Tropic.Step.sign_zero _ _ q262 q275) :);
     have q278 := (Mist.Rule.bridge_l q25 q22 false (Tropic.Op.maxY Mist.kit q19 q22) q277 :); have q279 := (Tropic.Lin.ofGood _ _ true q33 false _ _ (Tropic.spot_intro Mist.kit q49 13 q27 75 rfl rfl) q278 :);
     have q280 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 75 13)) q279 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 17))) q147 :); have q281 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 75 11))) q274 _ q280 :); have q282 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q89 _ q111) _ q281 :); have q283 := (Mist.Rule.bridge_eq _ _ (Tropic.Op.maxComp _ _ _ q268) :);
     have q284 := (Tropic.Lin.ofGood Mist.kit q49 true q33 true q38 (Tropic.Pack.spot (Nat.pow 75 21)) (Tropic.spot_intro Mist.kit q49 21 q38 75 rfl rfl) (Tropic.Step.of_zero Mist.kit q38 true q283) :);
     have q285 := (Tropic.Lin.plus Mist.kit q49 true q33 (Tropic.Pack.spot (Nat.pow 75 30)) (Tropic.Lin.ofGood _ _ _ q33 _ _ _ q79 q221) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 21))) q284 :);
     have q287 := (Tropic.Lin.plus _ _ _ _ _ q282 _ (Tropic.Lin.plus _ _ _ _ _ q285 _ q286) :);
     (Tropic.Lin.finish Mist.kit q49 true q33 true (Tropic.Pack.spot (Nat.pow 75 19)) (@Tropic.spot_intro _ _ 19 _ 75 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 1))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 2)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 75 3)))) 2)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 4)) (Tropic.Pack.spot (Nat.pow 75 2))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 75 5))))) 2) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 6)) (Tropic.Pack.spot (Nat.pow 75 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 5)))) 2)))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 8)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 7)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 8)) (Tropic.Pack.spot (Nat.pow 75 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 10)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 11))
        (Tropic.Pack.spot (Nat.pow 75 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 10)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 13)) (Tropic.Pack.spot
        (Nat.pow 75 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 15)) (Tropic.Pack.spot (Nat.pow 75 14))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 75 16))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 17)) (Tropic.Pack.spot (Nat.pow 75 18))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 75 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 19)) (Tropic.Pack.spot (Nat.pow 75 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 0))))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 20)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 4)) 2)))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 21)) (Tropic.Pack.spot (Nat.pow 75 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 22)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 20)) (Tropic.Pack.spot
        (Nat.pow 75 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 23))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 24)) (Tropic.Pack.spot
        (Nat.pow 75 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 15)) (Tropic.Pack.spot (Nat.pow 75 25))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 75 26))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 27)) (Tropic.Pack.spot (Nat.pow 75 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 26)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 29)) (Tropic.Pack.spot (Nat.pow 75 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 30)))) (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 1)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 75 3)) 2))))))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 6))) 2)) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 11))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 75 30)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 75 21)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 24)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 75 27)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 75 29))))))) q287 0 (@Tropic.checked _ q49 _ 75 rfl rfl) (Mist.Rule.bridge_s q15 q30 false q259 q266) :)
   exact Classical.byContradiction q289)

lemma Y_bound (z) : w.v (E.T.Y z) ≤ E.slack w ^ 5 * Real.exp (3 * E.logN w (pr z)) := by
  rcases eq_or_ne (pr z) 0 with h|h
  · rw [E.T.Y_period h,h,logN_zero]; (set_option backward.isDefEq.respectTransparency false in
                                      let q2 := DFunLike.coe (World.v w) (-eps z)
                                      let q3 := slack E w
                                      have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
                                      let q5 := q3 ^ 5 * Real.exp (3 * 0)
                                      let q6 : ℝ := Tropic.Op.pow Mist.kit q3 5
                                      let q7 : ℝ := Tropic.Op.mul Mist.kit (Mist.Rule.nat 3) (Tropic.Step.zero Mist.kit)
                                      let q8 : ℝ := Tropic.Op.add Mist.kit (Real.log q6) (Real.log (Real.exp q7))
                                      let q9 : ℝ := Tropic.Op.mul Mist.kit q6 (Real.exp q7)
                                      let q10 := Real.log q9
                                      let q11 : ℝ := Tropic.Op.sub Mist.kit q8 q10
                                      let q12 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) q10
                                      let q13 := DFunLike.coe (World.v w) (eps z)
                                      let q14 : ℝ := Tropic.Step.one Mist.kit
                                      let q15 : (Tropic.Basis Mist.kit) := { base := 49, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) (Tropic.fork Mist.kit 1 (fun h => Real.log q3)
                                                                               fun h => Real.log (Real.exp q7))) (Tropic.fork Mist.kit 3 (fun h => q7) (Tropic.fork Mist.kit 4 (fun h => q8) fun h => q11))) (Tropic.fork Mist.kit 8
                                        (Tropic.fork Mist.kit 6 (fun h => q10) (Tropic.fork Mist.kit 7 (fun h => q12) fun h => Real.log q2)) (Tropic.fork Mist.kit 9 (fun h => Real.log q13) (Tropic.fork Mist.kit 10 (fun h => Real.log q14)
                                        fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q3)))) }
                                      have q16 := Tropic.spot_intro Mist.kit q15 0 (Real.log q6) 49 rfl rfl
                                      have q17 := Tropic.spot_intro Mist.kit q15 2 (Real.log (Real.exp q7)) 49 rfl rfl
                                      have q18 := Tropic.Lin.radd _ _ _ _ q16 _ _ q17 _ _ (Tropic.spot_intro Mist.kit q15 4 q8 49 rfl rfl) (@Eq.refl ℝ q8)
                                      have q19 := Tropic.Lin.radd Mist.kit q15 q11 (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.spot_intro Mist.kit q15 5 q11 49 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 49 6))
                                        (Tropic.spot_intro Mist.kit q15 6 q10 49 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 49 4)) (Tropic.spot_intro Mist.kit q15 4 q8 49 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q10)
                                      have q20 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q18) _ q19
                                      have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 49 rfl rfl) 1 5
                                        (@Mist.Rule.log_pow q3 5)) _ (@Tropic.Lin.req _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 49 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 49 rfl rfl) (@Real.log_exp _))) _ q20
                                      have q22 := Tropic.spot_intro Mist.kit q15 9 (Real.log q13) 49 rfl rfl
                                      have q23 := Tropic.spot_intro Mist.kit q15 10 (Real.log q14) 49 rfl rfl
                                      have q24 := Tropic.Lin.req Mist.kit q15 (Real.log q13) (Tropic.Pack.spot (Nat.pow 49 9)) q22 (Real.log q14) (Tropic.Pack.spot (Nat.pow 49 10)) q23 (Mist.Rule.eq_log _ q14 (World.v_eps w h))
                                      have q25 := Tropic.Lin.rzNeg Mist.kit q15 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10)))) q24
                                      have q26 := Tropic.spot_intro Mist.kit q15 8 (Real.log q2) 49 rfl rfl
                                      have q27 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q15 7 q12 49 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q15 6 q10 49 rfl rfl) _ _ q26 (Tropic.Op.subRow Mist.kit (Real.log q2) q10)
                                      have q28 := Tropic.Lin.rzNeg Mist.kit q15 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Pack.spot (Nat.pow 49 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 49 8)))) q27
                                      have q29 := @Mist.Abs.neg ℂ Complex.instField (World.v w) (eps z)
                                      have q30 := Tropic.Lin.req _ _ _ _ q26 _ _ q22 (Mist.Rule.eq_log _ _ q29)
                                      have q31 := Tropic.spot_intro Mist.kit q15 1 (Real.log q3) 49 rfl rfl
                                      have q32 := Tropic.Op.subRow Mist.kit (Real.log q14) (Real.log q3)
                                      have q33 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q15 11 _ 49 rfl rfl) _ _ q31 _ _ q23 q32
                                      have q34 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q30) _ (Tropic.Lin.rzTimes _ _ _ q33 5)
                                      have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q28 _ q25) _ q34
                                      have q36 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q35)
                                      have q37 := Tropic.Step.prod_right _ (Mist.Rule.nat 3) _ q7 (@Eq.refl ℝ q7) (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                      have q38 := Tropic.Lin.ofGood Mist.kit q15 true q12 false q7 (Tropic.Pack.spot (Nat.pow 49 3)) (Tropic.spot_intro Mist.kit q15 3 q7 49 rfl rfl) (Tropic.Step.of_zero Mist.kit q7 false q37)
                                      have q39 := Tropic.Lin.plus Mist.kit q15 true q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 0)) 1) (Tropic.Pack.swap
                                        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 1)) 5))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 3))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0)) (Tropic.Pack.spot (Nat.pow 49 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                        (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.Pack.spot (Nat.pow 49 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Pack.spot (Nat.pow 49 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
                                        (Nat.pow 49 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 49 9))))) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                        (Nat.pow 49 10)))) 5)))) q36 (Tropic.Pack.spot (Nat.pow 49 3)) q38
                                      let q42 : ℝ := Tropic.Op.sub Mist.kit q2 q9
                                      have q46 := @Iff.mp (1 ≤ q3) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q14 q3)) (Tropic.Op.leSub Mist.kit q14 q3) (And.left (slack_basic E w))
                                      have q47 := @Iff.mp (Tropic.Good Mist.kit true false q13) (Tropic.Good Mist.kit true false q14) (Mist.Rule.eq_sign _ q14 false (World.v_eps w h)) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                                      have q48 := fun (q45 : ¬Tropic.Good Mist.kit true false q3) => Mist.Rule.bridge_np q14 q3 true q46 q45 q47
                                      have q49 := Iff.mpr (Tropic.Step.pow_odd Mist.kit q3 q6 2 rfl false) (Classical.byContradiction q48)
                                      have q52 := fun (q50 : ¬Tropic.Good Mist.kit true false (Real.exp q7)) => Mist.Rule.exp_pos _ (Tropic.Step.sign_cover _ _ q50)
                                      have q53 := Tropic.Step.prod_sign _ _ _ _ rfl _ _ q49 (Classical.byContradiction q52)
                                      have q60 := fun (q58 : Tropic.Good Mist.kit false false (Real.exp q7)) => have q59 := (Tropic.Step.of_zero Mist.kit (Real.exp q7) true q58 :); (Mist.Rule.exp_pos _ q59 :)
                                      have q64 := Tropic.Step.of_zero Mist.kit (Real.log q14) false Real.log_one
                                      have q65 := Tropic.Lin.times Mist.kit q15 true q12 (Tropic.Pack.spot (Nat.pow 49 10)) (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q23 q64) 4
                                      have q69 := Tropic.spot_intro Mist.kit q15 11 (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log q3)) 49 rfl rfl
                                      have q78 := fun (q1 : ¬q2 ≤ q5) => have q44 := (fun (q41 : Tropic.Good Mist.kit true true q42) => have q43 := (@Iff.mpr (q2 ≤ q5) (Tropic.Good Mist.kit true true q42)
                                        (Tropic.Op.leSub Mist.kit q2 q9) q41 :); (q1 q43 :) :); have q57 := (fun (q40 : Tropic.Good Mist.kit false false q6) => have q54 := (Iff.mp (Tropic.Step.pow_odd Mist.kit q3 q6 2 rfl true)
                                        (Tropic.Step.of_zero Mist.kit q6 true q40) :); have q55 := (@Iff.mpr (Tropic.Good Mist.kit true true q13) (Tropic.Good Mist.kit true true q14) (Mist.Rule.eq_sign _ q14 true (World.v_eps w h))
                                        (Mist.Rule.bridge_nn q14 q3 true q46 q54) :); have q56 := (@Iff.mpr (Tropic.Good Mist.kit true true q2) (Tropic.Good Mist.kit true true q13) (Mist.Rule.eq_sign _ _ true q29) q55 :);
                                        (Mist.Rule.bridge_pn q2 q9 false q44 q53 q56 :) :); have q61 := (Tropic.Step.prod_nz Mist.kit q6 (Real.exp q7) q9 (@Eq.refl ℝ q9) q57 q60 :); have q62 := (Tropic.Step.of_zero Mist.kit q11 true
                                        (Mist.Rule.log_mul _ _ _ rfl q61) :); have q63 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro Mist.kit q15 5 q11 49 rfl rfl) q62 :); have q68 := (fun
                                        (q66 : Tropic.Good Mist.kit true true q14) => Mist.Rule.bridge_pn q2 q9 false q44 q53 (@Iff.mpr _ _ (Mist.Rule.eq_sign _ _ true q29) (@Iff.mpr _ _ (Mist.Rule.eq_sign _ q14 true
                                        (World.v_eps w h)) q66)) :); have q70 := (Tropic.Lin.ofGood _ _ true q12 true _ _ q69 (Mist.Rule.bridge_lr q14 q3 false q46 q68) :); have q71 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 49 11))) q70 5 :); have q72 := (Tropic.Lin.plus Mist.kit q15 true q12 (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 10)) 4) q65 (Tropic.Pack.times (Tropic.Pack.swap
                                        (Tropic.Pack.spot (Nat.pow 49 11))) 5) q71 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 5))) q63 _ q72 :); have q76 := (fun
                                        (q74 : Tropic.Good Mist.kit true true q9) => Tropic.Step.prod_nz Mist.kit q6 (Real.exp q7) q9 (@Eq.refl ℝ q9) q57 q60 (Tropic.Step.sign_zero _ _ q53 q74) :);
                                        (Tropic.Lin.finish Mist.kit q15 true q12 true (Tropic.Pack.spot (Nat.pow 49 7)) (@Tropic.spot_intro _ _ 7 _ 49 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 1)) 5))) (Tropic.Pack.plus
                                           (Tropic.Pack.spot (Nat.pow 49 2)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 3))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 0))
                                           (Tropic.Pack.spot (Nat.pow 49 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 5)) (Tropic.Pack.spot (Nat.pow 49 6)))
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 7)) (Tropic.Pack.spot
                                           (Nat.pow 49 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 8))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 9)) (Tropic.Pack.swap (Tropic.Pack.spot
                                           (Nat.pow 49 10)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 9))))) (Tropic.Pack.times
                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 49 11)) (Tropic.Pack.spot (Nat.pow 49 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 10)))) 5)))) (Tropic.Pack.spot
                                           (Nat.pow 49 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 5))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 49 10)) 4) (Tropic.Pack.times
                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 49 11))) 5)))) (Tropic.Lin.plus _ _ _ _ _ q39 _ q73) 0 (@Tropic.checked _ q15 _ 49 rfl rfl) (Mist.Rule.bridge_s q2 q9 false q44 q76) :)
                                      exact Classical.byContradiction q78)
  rw [E.T.Y_of_ne h,map_mul,map_pow,metric]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := DFunLike.coe pr z
   let q3 := E.delta w q2
   let q4 := E.logN w q2
   let q5 := Real.exp q4
   let q6 := DFunLike.coe (World.v w) (Theta.y E.T q2)
   let q7 := (q3 * q5) ^ 3 * q6
   let q8 := slack E w
   have q9 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q10 := q8 ^ 5 * Real.exp (3 * q4)
   let q11 : ℝ := Tropic.Op.add Mist.kit (Real.log q3) (Real.log q5)
   let q12 : ℝ := Tropic.Op.mul Mist.kit q3 q5
   let q13 := Real.log q12
   let q14 : ℝ := Tropic.Op.sub Mist.kit q11 q13
   let q15 : ℝ := Tropic.Op.pow Mist.kit q12 3
   let q16 := Real.log q6
   let q17 : ℝ := Tropic.Op.add Mist.kit (Real.log q15) q16
   let q18 : ℝ := Tropic.Op.mul Mist.kit q15 q6
   let q19 := Real.log q18
   let q20 : ℝ := Tropic.Op.sub Mist.kit q17 q19
   let q21 : ℝ := Tropic.Op.mul Mist.kit (Mist.Rule.nat 3) q4
   let q22 := Real.exp q21
   let q23 := Real.log q22
   let q24 : ℝ := Tropic.Op.pow Mist.kit q8 5
   let q25 := Real.log q24
   let q26 : ℝ := Tropic.Op.add Mist.kit q25 q23
   let q27 : ℝ := Tropic.Op.mul Mist.kit q24 q22
   let q28 := Real.log q27
   let q29 : ℝ := Tropic.Op.sub Mist.kit q26 q28
   let q30 : ℝ := Tropic.Op.sub Mist.kit q19 q28
   let q31 : ℝ := Tropic.Op.pow Mist.kit q3 3
   let q32 := Real.log q31
   let q33 : ℝ := Tropic.Op.mul Mist.kit q31 q6
   let q34 := Real.log q33
   let q35 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q32 q16) q34
   let q36 : (Tropic.Basis Mist.kit) := { base := 71, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => q4) (Tropic.fork Mist.kit 2 (fun h => Real.log q3)
                                            (Tropic.fork Mist.kit 3 (fun h => q11) fun h => q14))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => q13) (Tropic.fork Mist.kit 6 (fun h => Real.log q15) fun h => q16))
                                            (Tropic.fork Mist.kit 8 (fun h => q17) (Tropic.fork Mist.kit 9 (fun h => q20) fun h => q19)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 11 (fun h => q23)
     (Tropic.fork Mist.kit 12 (fun h => q21) fun h => q25)) (Tropic.fork Mist.kit 14 (fun h => q26) (Tropic.fork Mist.kit 15 (fun h => q29) fun h => q28))) (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (fun h => q30)
     (Tropic.fork Mist.kit 18 (fun h => q32) fun h => Tropic.Op.add Mist.kit q32 q16)) (Tropic.fork Mist.kit 20 (fun h => q35) (Tropic.fork Mist.kit 21 (fun h => q34) fun h => Tropic.Op.sub Mist.kit q34 q25)))) }
   have q37 := Tropic.spot_intro Mist.kit q36 0 (Real.log q5) 71 rfl rfl
   have q38 := Tropic.Lin.req _ _ _ _ q37 _ _ (Tropic.spot_intro Mist.kit q36 1 q4 71 rfl rfl) (Real.log_exp q4)
   have q39 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q38) 3
   have q40 := Tropic.Lin.radd Mist.kit q36 q14 (Tropic.Pack.spot (Nat.pow 71 4)) (Tropic.spot_intro Mist.kit q36 4 q14 71 rfl rfl) q13 (Tropic.Pack.spot (Nat.pow 71 5)) (Tropic.spot_intro Mist.kit q36 5 q13 71 rfl rfl) q11
     (Tropic.Pack.spot (Nat.pow 71 3)) (Tropic.spot_intro Mist.kit q36 3 q11 71 rfl rfl) (Tropic.Op.subRow Mist.kit q11 q13)
   have q41 := Tropic.Lin.rzNeg Mist.kit q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 4)) (Tropic.Pack.spot (Nat.pow 71 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 3)))) q40
   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q36 _ (@Tropic.Lin.radd _ q36 _ _ (@Tropic.spot_intro _ q36 2 _ 71 rfl rfl) _ _ q37 q11 _ (@Tropic.spot_intro _ q36 3 q11 71 rfl rfl) rfl) 3) _ (Tropic.Lin.rzTimes _ _ _ q41 3)
   have q43 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q36 _ (@Tropic.Lin.rscale _ q36 _ _ (@Tropic.spot_intro _ q36 6 _ 71 rfl rfl) q13 _ (Tropic.spot_intro Mist.kit q36 5 q13 71 rfl rfl) 1 3 (@Mist.Rule.log_pow q12 3))) _
     (@Tropic.Lin.radd _ q36 _ _ (@Tropic.spot_intro _ q36 6 _ 71 rfl rfl) q16 _ (@Tropic.spot_intro _ q36 7 q16 71 rfl rfl) q17 _ (@Tropic.spot_intro _ q36 8 q17 71 rfl rfl) rfl)
   have q44 := Tropic.Lin.req Mist.kit q36 q23 (Tropic.Pack.spot (Nat.pow 71 11)) (Tropic.spot_intro Mist.kit q36 11 q23 71 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 71 12)) (Tropic.spot_intro Mist.kit q36 12 q21 71 rfl rfl)
     (Real.log_exp q21)
   have q45 := Tropic.Lin.radd Mist.kit q36 q20 (Tropic.Pack.spot (Nat.pow 71 9)) (Tropic.spot_intro Mist.kit q36 9 q20 71 rfl rfl) q19 (Tropic.Pack.spot (Nat.pow 71 10)) (Tropic.spot_intro Mist.kit q36 10 q19 71 rfl rfl) q17
     (Tropic.Pack.spot (Nat.pow 71 8)) (Tropic.spot_intro Mist.kit q36 8 q17 71 rfl rfl) (Tropic.Op.subRow Mist.kit q17 q19)
   have q46 := Tropic.Lin.rzNeg Mist.kit q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 9)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 8)))) q45
   have q47 := Tropic.Lin.rzPlus _ _ _ q43 _ (Tropic.Lin.rzPlus _ _ _ q46 _ q44)
   have q48 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q39 _ q42) _ q47
   have q49 := Tropic.Lin.radd Mist.kit q36 q29 (Tropic.Pack.spot (Nat.pow 71 15)) (Tropic.spot_intro Mist.kit q36 15 q29 71 rfl rfl) q28 (Tropic.Pack.spot (Nat.pow 71 16)) (Tropic.spot_intro Mist.kit q36 16 q28 71 rfl rfl) q26
     (Tropic.Pack.spot (Nat.pow 71 14)) (Tropic.spot_intro Mist.kit q36 14 q26 71 rfl rfl) (Tropic.Op.subRow Mist.kit q26 q28)
   have q50 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q36 13 q25 71 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q36 11 q23 71 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q36 14 q26 71 rfl rfl) rfl
   have q51 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q50) _ q49
   have q52 := Tropic.spot_intro Mist.kit q36 2 (Real.log q3) 71 rfl rfl
   have q53 := Tropic.Lin.rscale Mist.kit q36 q32 (Tropic.Pack.spot (Nat.pow 71 18)) (Tropic.spot_intro Mist.kit q36 18 q32 71 rfl rfl) (Real.log q3) (Tropic.Pack.spot (Nat.pow 71 2)) q52 1 3 (Mist.Rule.log_pow q3 3)
   have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q36 17 q30 71 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q36 16 q28 71 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q36 10 q19 71 rfl rfl) (Tropic.Op.subRow Mist.kit q19 q28)
   have q55 := Tropic.Lin.rzNeg Mist.kit q36 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 17)) (Tropic.Pack.spot (Nat.pow 71 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 10)))) q54
   have q56 := Tropic.Lin.rzPlus _ _ _ q51 _ (Tropic.Lin.rzPlus _ _ _ q55 _ q53)
   have q57 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q36 q32 _ (Tropic.spot_intro Mist.kit q36 18 q32 71 rfl rfl) q16 _ (@Tropic.spot_intro _ q36 7 q16 71 rfl rfl) _ _ (@Tropic.spot_intro _ q36 19 _ 71 rfl rfl) rfl)
   have q58 := Tropic.spot_intro Mist.kit q36 19 (Tropic.Op.add Mist.kit q32 q16) 71 rfl rfl
   have q59 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q32 q16) q34
   have q60 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q36 20 q35 71 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q36 21 q34 71 rfl rfl) _ _ q58 q59
   have q61 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro Mist.kit q36 12 q21 71 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q36 1 q4 71 rfl rfl) _ _ (Mist.Rule.scaleLeft _ _ _ (@Eq.refl ℝ q21))
   have q62 := Tropic.spot_intro Mist.kit q36 22 (Tropic.Op.sub Mist.kit q34 q25) 71 rfl rfl
   have q63 := Tropic.Lin.radd _ _ _ _ q62 _ _ (Tropic.spot_intro Mist.kit q36 13 q25 71 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q36 21 q34 71 rfl rfl) (Tropic.Op.subRow Mist.kit q34 q25)
   have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q57 _ q60) _ (Tropic.Lin.rzPlus _ _ _ q63 _ q61)
   have q65 := Tropic.Lin.rzPlus _ _ _ q48 _ (Tropic.Lin.rzPlus _ _ _ q56 _ q64)
   let q68 : ℝ := Tropic.Op.sub Mist.kit q18 q27
   let q73 : ℝ := Tropic.Step.one Mist.kit
   let q74 := Model.rho E.toModel w q2
   have q75 := @Iff.mp (q74 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q74 q73)) (Tropic.Op.leSub Mist.kit q74 q73) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w q2)))
   have q77 := fun (q72 : ¬Tropic.Good Mist.kit true false q73) => Mist.Rule.bridge_np q74 q73 true q75 q72 (@And.left _ _ (@Model.rho_basic _ w q2))
   have q78 := @Iff.mp (1 ≤ q8) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q73 q8)) (Tropic.Op.leSub Mist.kit q73 q8) (And.left (slack_basic E w))
   have q80 := fun (q71 : ¬Tropic.Good Mist.kit true false q8) => Mist.Rule.bridge_np q73 q8 true q78 q71 (Classical.byContradiction q77)
   have q81 := Iff.mpr (Tropic.Step.pow_odd Mist.kit q8 q24 2 rfl false) (Classical.byContradiction q80)
   have q84 := fun (q82 : ¬Tropic.Good Mist.kit true false q22) => Mist.Rule.exp_pos _ (Tropic.Step.sign_cover _ _ q82)
   have q85 := Tropic.Step.prod_sign _ _ _ _ rfl _ _ q81 (Classical.byContradiction q84)
   have q87 := @Mist.Abs.basic ℂ Complex.instField (World.v w) (Theta.y E.T q2)
   have q94 := Tropic.Step.pow_zero_link Mist.kit q12 q15 2 (@Eq.refl ℝ q15)
   have q122 := fun (q120 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.exp_pos _ (Tropic.Step.sign_cover _ _ q120)
   have q131 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q33 q24)) (Tropic.Op.leSub Mist.kit q33 q24) (@And.right _ _ (@delta_xy E w q2))
   have q137 := fun (q135 : Tropic.Good Mist.kit false false q22) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q22 true q135)
   have q154 := fun (q1 : ¬q7 ≤ q10) => have q70 := (fun (q67 : Tropic.Good Mist.kit true true q68) => have q69 := (@Iff.mpr (q7 ≤ q10) (Tropic.Good Mist.kit true true q68) (Tropic.Op.leSub Mist.kit q18 q27) q67 :); (q1 q69 :) :);
     have q89 := (fun (q66 : Tropic.Good Mist.kit false false q12) => have q86 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q12 q15 1 rfl true) (Tropic.Step.of_zero Mist.kit q12 true q66) :); have q88 := (Tropic.Step.prod_sign _ _ _ _
     (@Eq.refl ℝ q18) _ false q86 (And.left q87) :); (Mist.Rule.bridge_pn q18 q27 false q70 q85 q88 :) :); have q90 := (Tropic.Step.of_zero Mist.kit q14 false (Mist.Rule.log_mul _ _ _ rfl q89) :);
     have q91 := (Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro Mist.kit q36 4 q14 71 rfl rfl) q90 :); have q92 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 4)) q91 3 :); have q98 := (fun
     (q93 : Tropic.Good Mist.kit false false q15) => have q95 := (@Iff.mp (Tropic.Good Mist.kit false false q15) (Tropic.Good Mist.kit false false q12) q94 q93 :); have q96 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q12 q15 1 rfl true)
     (Tropic.Step.of_zero Mist.kit q12 true q95) :); have q97 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false q96 (And.left q87) :); (Mist.Rule.bridge_pn q18 q27 false q70 q85 q97 :) :); have q103 := (fun
     (q100 : ¬Tropic.Good Mist.kit true false q12) => have q101 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q12 q15 1 rfl true) (Tropic.Step.sign_cover _ _ q100) :); have q102 := (Tropic.Step.prod_sign _ _ _ _ (@Eq.refl ℝ q18) _ false q101
     (And.left q87) :); (Mist.Rule.bridge_pn q18 q27 false q70 q85 q102 :) :); have q104 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q12 q15 1 rfl false) (Classical.byContradiction q103) :); have q106 := (fun
     (q99 : Tropic.Good Mist.kit false false q6) => have q105 := (Tropic.Step.prod_sign _ _ _ _ rfl _ _ q104 (Tropic.Step.of_zero Mist.kit q6 true q99) :); (Mist.Rule.bridge_pn q18 q27 false q70 q85 q105 :) :);
     have q107 := (Tropic.Step.prod_nz Mist.kit q15 q6 q18 (@Eq.refl ℝ q18) q98 q106 :); have q108 := (Tropic.Step.of_zero Mist.kit q20 false (Mist.Rule.log_mul _ _ _ rfl q107) :); have q109 := (Tropic.Lin.ofGood _ _ _ q30 _ _ _
     (Tropic.spot_intro Mist.kit q36 9 q20 71 rfl rfl) q108 :); have q110 := (Tropic.Lin.plus _ _ _ _ _ q92 (Tropic.Pack.spot (Nat.pow 71 9)) q109 :); have q111 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q30 _ q65) _ q110 :);
     have q118 := (fun (q113 : Tropic.Good Mist.kit false false q31) => have q114 := (@Iff.mp (Tropic.Good Mist.kit false false q31) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q31 2 rfl) q113 :);
     have q115 := (Tropic.Step.prod_left Mist.kit q3 q5 q12 (@Eq.refl ℝ q12) q114 :); have q116 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q12 q15 1 rfl true) (Tropic.Step.of_zero Mist.kit q12 true q115) :);
     have q117 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false q116 (And.left q87) :); (Mist.Rule.bridge_pn q18 q27 false q70 q85 q117 :) :); have q127 := (fun (q119 : ¬Tropic.Good Mist.kit true false q31) => have q123 := (Iff.mp
     (Tropic.Step.pow_odd Mist.kit q3 q31 1 rfl true) (Tropic.Step.sign_cover _ _ q119) :); have q124 := (Tropic.Step.prod_sign _ _ _ q12 (@Eq.refl ℝ q12) _ _ q123 (Classical.byContradiction q122) :); have q125 := (Iff.mpr
     (Tropic.Step.pow_odd Mist.kit q12 q15 1 rfl true) q124 :); have q126 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false q125 (And.left q87) :); (Mist.Rule.bridge_pn q18 q27 false q70 q85 q126 :) :);
     have q128 := (Tropic.Step.prod_sign _ _ _ _ rfl _ false (Classical.byContradiction q127) (And.left q87) :); have q134 := (fun (q112 : Tropic.Good Mist.kit false false q24) => have q129 := (@Iff.mp (Tropic.Good Mist.kit false false q24)
     (Tropic.Good Mist.kit false false q8) (Tropic.Step.pow_zero_link Mist.kit q8 q24 4 rfl) q112 :); have q130 := (Iff.mpr (Tropic.Step.pow_odd Mist.kit q8 q24 2 rfl true) (Tropic.Step.of_zero Mist.kit q8 true q129) :);
     have q132 := (Tropic.Step.sign_zero _ _ q128 (Mist.Rule.bridge_nn q33 q24 true q131 q130) :); (Tropic.Step.prod_nz Mist.kit q31 q6 q33 (@Eq.refl ℝ q33) q118 q106 q132 :) :); have q138 := (Tropic.Step.prod_nz Mist.kit q24 q22 q27
     (@Eq.refl ℝ q27) q134 q137 :); have q139 := (Tropic.Step.of_zero Mist.kit q29 true (Mist.Rule.log_mul _ _ _ rfl q138) :); have q140 := (Tropic.Lin.ofGood _ _ _ q30 _ _ _ (Tropic.spot_intro Mist.kit q36 15 q29 71 rfl rfl) q139 :);
     have q141 := (Tropic.Step.prod_nz Mist.kit q31 q6 q33 (@Eq.refl ℝ q33) q118 q106 :); have q142 := (Tropic.Step.of_zero Mist.kit q35 true (Mist.Rule.log_mul _ _ _ rfl q141) :);
     have q143 := (Tropic.Lin.ofGood Mist.kit q36 true q30 true q35 (Tropic.Pack.spot (Nat.pow 71 20)) (Tropic.spot_intro Mist.kit q36 20 q35 71 rfl rfl) q142 :); have q146 := (fun (q144 : Tropic.Good Mist.kit true true q33) =>
     Tropic.Step.prod_nz Mist.kit q31 q6 q33 (@Eq.refl ℝ q33) q118 q106 (Tropic.Step.sign_zero _ _ q128 q144) :); have q147 := (Tropic.Lin.ofGood _ _ true q30 true _ _ q62 (Mist.Rule.bridge_lr q33 q24 false q131 q146) :);
     have q148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))) q143 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 22))) q147 :); have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 71 15))) q140 _ q148 :); have q152 := (fun (q150 : Tropic.Good Mist.kit true true q27) => Tropic.Step.prod_nz Mist.kit q24 q22 q27 (@Eq.refl ℝ q27) q134 q137 (Tropic.Step.sign_zero _ _ q85 q150) :);
     (Tropic.Lin.finish Mist.kit q36 true q30 true (Tropic.Pack.spot (Nat.pow 71 17)) (@Tropic.spot_intro _ _ 17 _ 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 1))))) 3) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 71 2)) (Tropic.Pack.spot (Nat.pow 71 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 3)))) 3) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 4)) (Tropic.Pack.spot
        (Nat.pow 71 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 3))))) 3))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 6)) 1) (Tropic.Pack.swap
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 5)) 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 6)) (Tropic.Pack.spot (Nat.pow 71 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 8)))))
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 9)) (Tropic.Pack.spot (Nat.pow 71 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 8))))) (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 71 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 13))
        (Tropic.Pack.spot (Nat.pow 71 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 15)) (Tropic.Pack.spot (Nat.pow 71 16))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 71 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 17)) (Tropic.Pack.spot (Nat.pow 71 16))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 71 10))))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 2)) 3))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 18)) (Tropic.Pack.spot (Nat.pow 71 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 20))
        (Tropic.Pack.spot (Nat.pow 71 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 19))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 22)) (Tropic.Pack.spot (Nat.pow 71 13)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 21)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 12)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 1)) 3))))))) (Tropic.Pack.plus
        (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 4)) 3) (Tropic.Pack.spot (Nat.pow 71 9)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 15))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 71 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 22)))))) (Tropic.Lin.plus _ _ _ _ _ q111 _ q149) 0 (@Tropic.checked _ q36 _ 71 rfl rfl) (Mist.Rule.bridge_s q18 q27 false q70 q152) :)
   exact Classical.byContradiction q154)

end OAI.NumberTheory.RankCircuits.EC.Geo
