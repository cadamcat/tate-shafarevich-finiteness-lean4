-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.RankCircuits.EC.Metric
public import OAI.NumberTheory.RankCircuits.EC.Factor

/-!
# Metric on sections

Normalize a value by dividing its absolute value by the weight of the
fiber. Weight is quadratic/linear, and trivial on torsion arguments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Geo

variable (E : Geo) (w : World)

def polarN (P) := (E.quad w).diff P

lemma polarN_def (P Q) :
    E.polarN w P Q = E.logN w (P+Q) - E.logN w P - E.logN w Q := rfl

lemma polarN_swap (P Q) : E.polarN w P Q = E.polarN w Q P := (E.quad w).symm P Q

lemma polarN_tors {P} (hp : IsOfFinAddOrder P) (Q) : E.polarN w P Q = 0 := by
  rw [polarN_swap,polarN_def,E.logN_add_tors w Q hp,E.logN_tors w hp]; ring

def weight (d : ℤ) (z x : Z) := Real.exp (d * E.logN w (pr x) + E.polarN w (pr x) (pr z))

lemma weight_pos (d z x) : 0 < E.weight w d z x := Real.exp_pos _

lemma weight_add (d e z t x) :
    E.weight w (d+e) (z+t) x = E.weight w d z x * E.weight w e t x := by
  simp only [weight,Int.cast_add,map_add,←Real.exp_add]; congr 1; ring

lemma weight_zero (d x) : E.weight w d 0 x = Real.exp (d * E.logN w (pr x)) := by simp [weight]

@[simp] lemma weight_zero_zero (x) : E.weight w 0 0 x = 1 := by simp [weight_zero]

lemma weight_tors (d z) {x} (hx : IsOfFinAddOrder (pr x)) : E.weight w d z x = 1 := by
  simp [weight,E.polarN_tors w hx,E.logN_tors w hx]

@[simp] lemma weight_at_zero (d z) : E.weight w d z 0 = 1 := E.weight_tors w d z (by simp)

lemma weight_sub (d e z t x) :
    E.weight w (d-e) (z-t) x = E.weight w d z x / E.weight w e t x := by
  rw [eq_div_iff (E.weight_pos ..).ne',←weight_add,sub_add_cancel,sub_add_cancel]

lemma weight_relabel {z t} (h : pr z = pr t) (d x) :
    E.weight w d z x = E.weight w d t x := by rw [weight,weight,h]

lemma weight_translate (d z x y) :
    E.weight w d z (x+y) = E.weight w d (z+d • y) x * E.weight w d z y := by
  simp only [weight,map_add,map_zsmul,zsmul_eq_mul,←Real.exp_add]
  rw [polarN_swap,map_add,←E.polarN_swap w (pr x),←E.polarN_swap w (pr y),
    E.polarN_def w (pr x) (pr y)]
  congr 1; ring

lemma weight_pull (m : ℤ) (d z x) :
    E.weight w d z (m • x) = E.weight w (m^2*d) (m • z) x := by
  simp only [weight,map_zsmul,(E.quad w).zsmul]
  rw [polarN_swap,map_zsmul,polarN_swap]; push_cast; ring_nf

lemma weight_pow (n : ℕ) (d z x) :
    E.weight w (n*d) (n • z) x = E.weight w d z x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,←ih,←weight_add,succ_nsmul,Nat.cast_succ,add_mul,one_mul]

lemma cost_psi (z x) :
    w.v (E.T.psi z x) / E.weight w 1 z x =
    Real.exp (E.logN w (pr z)) * E.delta w (pr x + pr z) := by
  rw [E.v_psi,weight,polarN_def,Int.cast_one]; (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := DFunLike.coe pr x + DFunLike.coe pr z
                                                let q3 := E.delta w q2
                                                let q4 := E.logN w q2
                                                let q5 := Real.exp q4
                                                let q6 := E.logN w (DFunLike.coe pr x)
                                                let q7 := E.logN w (DFunLike.coe pr z)
                                                let q8 := q3 * q5 / Real.exp (1 * q6 + (q4 - q6 - q7))
                                                let q9 := Real.exp q7
                                                let q10 := q9 * q3
                                                let q11 := Real.log q3
                                                let q12 : ℝ := Tropic.Op.mul Mist.kit q3 q5
                                                let q13 := Real.log q12
                                                let q14 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q5)) q13
                                                let q15 : ℝ := Tropic.Step.one Mist.kit
                                                let q16 := Real.exp (Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit q15 q6) (Tropic.Op.sub Mist.kit (Tropic.Op.sub Mist.kit q4 q6) q7))
                                                let q17 : ℝ := Tropic.Op.inv Mist.kit q16
                                                let q18 : ℝ := Tropic.Op.div Mist.kit q12 q16
                                                let q19 := Real.log q18
                                                let q20 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q13 (Real.log q17)) q19
                                                let q21 : ℝ := Tropic.Op.mul Mist.kit q9 q3
                                                let q22 := Real.log q21
                                                let q23 : ℝ := Tropic.Op.sub Mist.kit q19 q22
                                                let q24 : (Tropic.Basis Mist.kit) := { base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => q4)
                                                                                         (Tropic.fork Mist.kit 2 (fun h => q11) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.add Mist.kit q11 (Real.log q5)) fun h => q14)))
                                                                                         (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => q13) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.mul Mist.kit q15 q6) fun h =>
                                                                                         Tropic.Op.sub Mist.kit (Tropic.Op.sub Mist.kit q4 q6) q7)) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.add Mist.kit (Tropic.Op.mul Mist.kit q15 q6)
                                                                                         (Tropic.Op.sub Mist.kit (Tropic.Op.sub Mist.kit q4 q6) q7)) (Tropic.fork Mist.kit 9 (fun h => Real.log q16) fun h => Real.log q17))))
                                                                                         (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 11 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 12 (fun h =>
                                                  Tropic.Op.add Mist.kit q13 (Real.log q17)) fun h => q20)) (Tropic.fork Mist.kit 14 (fun h => q19) (Tropic.fork Mist.kit 15 (fun h => Real.log q9) fun h => q7))) (Tropic.fork Mist.kit 19
                                                  (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.add Mist.kit (Real.log q9) q11) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) q11) q22)
                                                  fun h => q22)) (Tropic.fork Mist.kit 20 (fun h => q23) (Tropic.fork Mist.kit 21 (fun h => q6) fun h => Tropic.Op.sub Mist.kit q4 q6)))) }
                                                have q25 := Tropic.spot_intro Mist.kit q24 0 (Real.log q5) 47 rfl rfl
                                                have q26 := Tropic.spot_intro Mist.kit q24 3 (Tropic.Op.add Mist.kit q11 (Real.log q5)) 47 rfl rfl
                                                have q27 := @Eq.refl ℝ (Tropic.Op.add Mist.kit q11 (Real.log q5))
                                                have q28 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q24 2 q11 47 rfl rfl) _ _ q25 _ _ q26 q27
                                                have q29 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q11 (Real.log q5)) q13
                                                have q30 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q24 4 q14 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 5 q13 47 rfl rfl) _ _ q26 q29
                                                have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q28) _ q30
                                                have q32 := Tropic.Lin.req _ _ _ _ q25 _ _ (Tropic.spot_intro Mist.kit q24 1 q4 47 rfl rfl) (Real.log_exp q4)
                                                have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q24 _ _ (@Tropic.spot_intro _ q24 6 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q24 7 _ 47 rfl rfl) _ _
                                                  (@Tropic.spot_intro _ q24 8 _ 47 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q24 _ (@Tropic.Lin.req _ q24 _ _ (@Tropic.spot_intro _ q24 9 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q24 8 _ 47 rfl rfl)
                                                  (@Real.log_exp _)))
                                                have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q24 _ _ (@Tropic.spot_intro _ q24 10 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q24 9 _ 47 rfl rfl) _ _
                                                  (@Tropic.spot_intro _ q24 11 _ 47 rfl rfl) (@Mist.Rule.log_inv q16)) _ (@Tropic.Lin.rzNeg _ q24 _ (@Tropic.Lin.radd _ q24 q13 _ (Tropic.spot_intro Mist.kit q24 5 q13 47 rfl rfl) _ _
                                                  (@Tropic.spot_intro _ q24 10 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q24 12 _ 47 rfl rfl) rfl))
                                                have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q32 _ q31) _ (Tropic.Lin.rzPlus _ _ _ q33 _ q34)
                                                have q36 := Tropic.spot_intro Mist.kit q24 12 (Tropic.Op.add Mist.kit q13 (Real.log q17)) 47 rfl rfl
                                                have q37 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q13 (Real.log q17)) q19
                                                have q38 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q24 13 q20 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 14 q19 47 rfl rfl) _ _ q36 q37
                                                have q39 := Tropic.spot_intro Mist.kit q24 15 (Real.log q9) 47 rfl rfl
                                                have q40 := Tropic.Lin.req _ _ _ _ q39 _ _ (Tropic.spot_intro Mist.kit q24 16 q7 47 rfl rfl) (Real.log_exp q7)
                                                have q41 := Tropic.Lin.rzPlus _ _ _ q38 _ (Tropic.Lin.rzNeg _ _ _ q40)
                                                have q42 := Tropic.Lin.radd _ _ _ _ q39 _ _ (Tropic.spot_intro Mist.kit q24 2 q11 47 rfl rfl) _ _ (@Tropic.spot_intro _ q24 17 _ 47 rfl rfl) rfl
                                                have q43 := Tropic.spot_intro Mist.kit q24 18 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) q11) q22) 47 rfl rfl
                                                have q44 := Tropic.spot_intro Mist.kit q24 17 (Tropic.Op.add Mist.kit (Real.log q9) q11) 47 rfl rfl
                                                have q45 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) q11) q22
                                                have q46 := Tropic.Lin.radd _ _ _ _ q43 _ _ (Tropic.spot_intro Mist.kit q24 19 q22 47 rfl rfl) _ _ q44 q45
                                                have q47 := Tropic.Lin.rzPlus _ _ _ q42 _ (Tropic.Lin.rzNeg _ _ _ q46)
                                                have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q24 20 q23 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 19 q22 47 rfl rfl) _ _
                                                  (Tropic.spot_intro Mist.kit q24 14 q19 47 rfl rfl) (Tropic.Op.subRow Mist.kit q19 q22)
                                                have q49 := Tropic.Lin.rzPlus _ _ _ q48 _ (@Tropic.Lin.rzNeg _ q24 _ (@Tropic.Lin.req _ q24 _ _ (@Tropic.spot_intro _ q24 6 _ 47 rfl rfl) q6 _ (@Tropic.spot_intro _ q24 21 q6 47 rfl rfl)
                                                  (@Mist.Rule.oneLeft q6 _ rfl)))
                                                have q50 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q24 22 _ 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 21 q6 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q24 1 q4 47 rfl rfl)
                                                  (Tropic.Op.subRow Mist.kit q4 q6)
                                                have q51 := Tropic.spot_intro Mist.kit q24 7 (Tropic.Op.sub Mist.kit (Tropic.Op.sub Mist.kit q4 q6) q7) 47 rfl rfl
                                                have q52 := Tropic.spot_intro Mist.kit q24 22 (Tropic.Op.sub Mist.kit q4 q6) 47 rfl rfl
                                                have q53 := Tropic.Op.subRow Mist.kit (Tropic.Op.sub Mist.kit q4 q6) q7
                                                have q54 := Tropic.Lin.radd _ _ _ _ q51 _ _ (Tropic.spot_intro Mist.kit q24 16 q7 47 rfl rfl) _ _ q52 q53
                                                have q55 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q50) _ (Tropic.Lin.rzNeg _ _ _ q54)
                                                have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q41 _ q47) _ (Tropic.Lin.rzPlus _ _ _ q49 _ q55)
                                                have q57 := Tropic.Lin.ofZero _ _ true q23 _ (Tropic.Lin.rzPlus _ _ _ q35 _ q56)
                                                have q58 := Tropic.spot_intro Mist.kit q24 11 (Tropic.Step.zero Mist.kit) 47 rfl rfl
                                                have q59 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                                have q60 := Tropic.Lin.plus _ _ _ _ _ q57 (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q58 q59)
                                                let q63 : ℝ := Tropic.Op.sub Mist.kit q18 q21
                                                have q65 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q24 _ (@Tropic.Lin.radd _ q24 _ _ (@Tropic.spot_intro _ q24 6 _ 47 rfl rfl) _ _ q51 _ _
                                                  (@Tropic.spot_intro _ q24 8 _ 47 rfl rfl) rfl)) _ (@Tropic.Lin.req _ q24 _ _ (@Tropic.spot_intro _ q24 9 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q24 8 _ 47 rfl rfl) (@Real.log_exp _))
                                                have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q24 _ (@Tropic.Lin.radd _ q24 _ _ (@Tropic.spot_intro _ q24 10 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q24 9 _ 47 rfl rfl) _ _ q58
                                                  (@Mist.Rule.log_inv q16))) _ (@Tropic.Lin.radd _ q24 q13 _ (Tropic.spot_intro Mist.kit q24 5 q13 47 rfl rfl) _ _ (@Tropic.spot_intro _ q24 10 _ 47 rfl rfl) _ _ q36 rfl)
                                                have q67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q24 _ (@Tropic.Lin.rzNeg _ q24 _ q32) _ (@Tropic.Lin.rzPlus _ q24 _ q28 _ (@Tropic.Lin.rzNeg _ q24 _ q30))) _
                                                  (Tropic.Lin.rzPlus _ _ _ q65 _ q66)
                                                have q68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q24 _ (@Tropic.Lin.rzNeg _ q24 _ q48) _ (@Tropic.Lin.req _ q24 _ _ (@Tropic.spot_intro _ q24 6 _ 47 rfl rfl) q6 _
                                                  (Tropic.spot_intro Mist.kit q24 21 q6 47 rfl rfl) (@Mist.Rule.oneLeft q6 _ rfl))) _ (@Tropic.Lin.rzPlus _ q24 _ q50 _ q54)
                                                have q69 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q24 _ (@Tropic.Lin.rzPlus _ q24 _ (@Tropic.Lin.rzNeg _ q24 _ q38) _ q40) _ (@Tropic.Lin.rzPlus _ q24 _
                                                  (@Tropic.Lin.rzNeg _ q24 _ q42) _ q46)) _ q68
                                                have q70 := Tropic.Lin.ofZero _ _ true q23 _ (Tropic.Lin.rzPlus _ _ _ q67 _ q69)
                                                have q71 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                                have q72 := Tropic.Lin.plus _ _ _ _ _ q70 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 11))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q58 q71)
                                                let q76 := slack E w
                                                let q78 := Model.rho E.toModel w (DFunLike.coe pr z)
                                                have q79 := @Iff.mp (q78 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q78 q15)) (Tropic.Op.leSub Mist.kit q78 q15) (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
                                                have q81 := fun (q77 : ¬Tropic.Good Mist.kit true false q15) => Mist.Rule.bridge_np q78 q15 true q79 q77 (@And.left _ _ (@Model.rho_basic _ w _))
                                                have q82 := @Iff.mp (1 ≤ q76) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 q76)) (Tropic.Op.leSub Mist.kit q15 q76) (And.left (slack_basic E w))
                                                have q84 := fun (q75 : ¬Tropic.Good Mist.kit true false q76) => Mist.Rule.bridge_np q15 q76 true q82 q75 (Classical.byContradiction q81)
                                                let q85 := Model.rho E.toModel w q2
                                                let q86 : ℝ := Tropic.Op.mul Mist.kit q76 q3
                                                have q87 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q85 q86)) (Tropic.Op.leSub Mist.kit q85 q86) (@And.right _ _ (@delta_compare E w q2))
                                                let q90 : ℝ := Tropic.Op.mul Mist.kit q76 q85
                                                have q92 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q90)) (Tropic.Op.leSub Mist.kit q3 q90) (@And.left _ _ (@delta_compare E w q2))
                                                have q95 := fun (q93 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.exp_pos _ (Tropic.Step.sign_cover _ _ q93)
                                                have q98 := Tropic.Step.inv_good Mist.kit q16 q17 rfl true true
                                                have q100 := fun (q97 : ¬Tropic.Good Mist.kit true false q17) => Mist.Rule.exp_pos _ (Iff.mp q98 (Tropic.Step.sign_cover _ _ q97))
                                                have q106 := fun (q104 : Tropic.Good Mist.kit false false q5) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q5 true q104)
                                                have q112 := fun (q110 : Tropic.Good Mist.kit false false q17) => have q111 := (Iff.mp q98 (Tropic.Step.of_zero Mist.kit q17 true q110) :); (Mist.Rule.exp_pos _ q111 :)
                                                have q118 := fun (q116 : Tropic.Good Mist.kit false false q9) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q9 true q116)
                                                have q126 := fun (q124 : ¬Tropic.Good Mist.kit true false q9) => Mist.Rule.exp_pos _ (Tropic.Step.sign_cover _ _ q124)
                                                have q130 := fun (q128 : Tropic.Good Mist.kit false false q76) => have q129 := (Mist.Rule.bridge_nn q15 q76 true q82 (Tropic.Step.of_zero Mist.kit q76 true q128) :);
                                                  (Tropic.Step.pos_one _ q129 :)
                                                have q133 := fun (q131 : ¬Tropic.Good Mist.kit true false q86) => Mist.Rule.bridge_np q85 q86 true q87 q131 (@And.left _ _ (@Model.rho_basic _ w q2))
                                                have q142 := fun (q64 : ¬Tropic.Good Mist.kit true true q63) => have q103 := (fun (q73 : Tropic.Good Mist.kit false false q3) =>
                                                  have q74 := (Tropic.Step.prod_right Mist.kit q9 q3 q21 rfl q73 :); have q88 := (Tropic.Step.prod_right Mist.kit q76 q3 q86 rfl q73 :); have q89 := (Mist.Rule.bridge_nn q85 q86 true q87
                                                  (Tropic.Step.of_zero Mist.kit q86 true q88) :); have q91 := (Tropic.Step.prod_sign Mist.kit q76 q85 q90 (@Eq.refl ℝ q90) false true (Classical.byContradiction q84) q89 :);
                                                  have q96 := (Tropic.Step.prod_sign Mist.kit q3 q5 q12 (@Eq.refl ℝ q12) true false (Mist.Rule.bridge_nn q3 q90 true q92 q91) (Classical.byContradiction q95) :);
                                                  have q101 := (Tropic.Step.prod_sign _ _ _ q18 (Tropic.Op.divRow Mist.kit q12 q16) true _ q96 (Classical.byContradiction q100) :); (Mist.Rule.bridge_pn q18 q21 false q64
                                                  (Tropic.Step.of_zero Mist.kit q21 false q74) q101 :) :); have q107 := (Tropic.Step.prod_nz Mist.kit q3 q5 q12 rfl q103 q106 :); have q108 := (Tropic.Step.of_zero Mist.kit q14 false
                                                  (Mist.Rule.log_mul _ _ _ rfl q107) :); have q109 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro Mist.kit q24 4 q14 47 rfl rfl) q108 :);
                                                  have q113 := (Tropic.Step.prod_nz Mist.kit q12 q17 q18 (Tropic.Op.divRow Mist.kit q12 q16) q107 q112 :); have q114 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q12 q16) q113 :);
                                                  have q115 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro Mist.kit q24 13 q20 47 rfl rfl) (Tropic.Step.of_zero Mist.kit q20 false q114) :);
                                                  have q119 := (Tropic.Step.prod_nz Mist.kit q9 q3 q21 rfl q118 q103 :); have q120 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) q11) q22) true
                                                  (Mist.Rule.log_mul _ _ _ rfl q119) :); have q121 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 13)) q115 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 18)))
                                                  (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q43 q120) :); have q122 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 4)) q109 _ q121 :); have q137 := (fun
                                                  (q127 : ¬Tropic.Good Mist.kit true false q3) => have q134 := (Tropic.Step.prod_sign _ _ q3 q86 rfl _ true (Classical.byContradiction q84) (Tropic.Step.sign_cover _ _ q127) :);
                                                  have q135 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q133) q134 :); (Tropic.Step.prod_nz Mist.kit q76 q3 q86 rfl q130 q103 q135 :) :);
                                                  have q138 := (Tropic.Step.prod_sign _ _ _ q21 rfl _ _ (Classical.byContradiction q126) (Classical.byContradiction q137) :); have q140 := (fun (q123 : Tropic.Good Mist.kit true true q21) =>
                                                  Tropic.Step.prod_nz Mist.kit q9 q3 q21 rfl q118 q103 (Tropic.Step.sign_zero _ _ q138 q123) :);
                                                  (Tropic.Lin.finish Mist.kit q24 true q23 true (Tropic.Pack.spot (Nat.pow 47 20)) (Tropic.spot_intro Mist.kit q24 20 q23 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 2)) (Tropic.Pack.spot (Nat.pow 47 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))) (Tropic.Pack.swap
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 4)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 6)) (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 47 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 10)) (Tropic.Pack.spot (Nat.pow 47 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 11))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Pack.spot (Nat.pow 47 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.Pack.spot (Nat.pow 47 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12)))))
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.spot (Nat.pow 47 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 47 18)) (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 20)) (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 47 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 22)) (Tropic.Pack.spot
                                                     (Nat.pow 47 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Pack.spot (Nat.pow 47 16)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 22)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 4)) (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 18)))))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q122) 0 (@Tropic.checked _ q24 _ 47 rfl rfl)
                                                     (Mist.Rule.bridge_s q18 q21 false q64 q140) :)
                                                have q184 := fun (q1 : ¬q8 = q10) => have q145 := (fun (q62 : Tropic.Good Mist.kit true false q63) => have q143 := (Tropic.Step.sign_zero _ _ q62 (Classical.byContradiction q142) :);
                                                  have q144 := (@Iff.mpr (q8 = q10) (Tropic.Good Mist.kit false false q63) (Tropic.Op.eqSub Mist.kit q18 q21) q143 :); (q1 q144 :) :); have q150 := (fun
                                                  (q61 : Tropic.Good Mist.kit false false q3) => have q146 := (Tropic.Step.prod_right Mist.kit q9 q3 q21 rfl q61 :); have q147 := (Tropic.Step.prod_sign _ _ _ q12 rfl _ _
                                                  (Tropic.Step.of_zero Mist.kit q3 false q61) (Classical.byContradiction q95) :); have q148 := (Tropic.Step.prod_sign _ _ _ q18 (Tropic.Op.divRow Mist.kit q12 q16) false _ q147
                                                  (Classical.byContradiction q100) :); (Mist.Rule.bridge_pn q18 q21 true q145 (Tropic.Step.of_zero Mist.kit q21 true q146) q148 :) :);
                                                  have q151 := (Tropic.Step.prod_nz Mist.kit q3 q5 q12 rfl q150 q106 :); have q152 := (Tropic.Step.of_zero Mist.kit q14 true (Mist.Rule.log_mul _ _ _ rfl q151) :);
                                                  have q153 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro Mist.kit q24 4 q14 47 rfl rfl) q152 :); have q154 := (Tropic.Step.prod_nz Mist.kit q12 q17 q18
                                                  (Tropic.Op.divRow Mist.kit q12 q16) q151 q112 :); have q155 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q12 q16) q154 :); have q156 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _
                                                  (Tropic.spot_intro Mist.kit q24 13 q20 47 rfl rfl) (Tropic.Step.of_zero Mist.kit q20 true q155) :); have q157 := (Tropic.Step.prod_nz Mist.kit q9 q3 q21 rfl q118 q150 :);
                                                  have q158 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) q11) q22) false (Mist.Rule.log_mul _ _ _ rfl q157) :);
                                                  have q159 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) q156 (Tropic.Pack.spot (Nat.pow 47 18)) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q43 q158) :);
                                                  have q160 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4))) q153 _ q159 :); have q165 := (Tropic.Step.of_zero Mist.kit q14 false
                                                  (Mist.Rule.log_mul _ _ _ rfl q151) :); have q166 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro Mist.kit q24 4 q14 47 rfl rfl) q165 :);
                                                  have q167 := (Tropic.Lin.ofGood _ _ _ q23 _ _ _ (Tropic.spot_intro Mist.kit q24 13 q20 47 rfl rfl) (Tropic.Step.of_zero Mist.kit q20 false q155) :);
                                                  have q168 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q9) q11) q22) true (Mist.Rule.log_mul _ _ _ rfl q157) :);
                                                  have q169 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 13)) q167 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Lin.ofGood _ _ _ q23 _ _ _ q43 q168) :);
                                                  have q170 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 4)) q166 _ q169 :); have q172 := (fun (q164 : ¬Tropic.Good Mist.kit true true q23) =>
                                                  Tropic.Lin.finish Mist.kit q24 true q23 true (Tropic.Pack.spot (Nat.pow 47 20)) (Tropic.spot_intro Mist.kit q24 20 q23 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1))))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 2)) (Tropic.Pack.spot (Nat.pow 47 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))) (Tropic.Pack.swap
                                                  (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 4)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))))))) (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 6)) (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                  (Nat.pow 47 8))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 10)) (Tropic.Pack.spot (Nat.pow 47 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 11))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Pack.spot (Nat.pow 47 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.Pack.spot (Nat.pow 47 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12)))))
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 16))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.spot (Nat.pow 47 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 47 18)) (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 17)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                  (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 20)) (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14))))) (Tropic.Pack.plus (Tropic.Pack.spot
                                                  (Nat.pow 47 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 22)) (Tropic.Pack.spot
                                                  (Nat.pow 47 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Pack.spot (Nat.pow 47 16)))
                                                  (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 22)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 11)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 4)) (Tropic.Pack.plus
                                                  (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 18)))))) (Tropic.Lin.plus _ _ _ _ _ q72 _ q170) 0 (@Tropic.checked _ q24 _ 47 rfl rfl) q164 :);
                                                  have q174 := (fun (q163 : ¬Tropic.Good Mist.kit true false q21) => Mist.Rule.bridge_s _ _ true q145 q163 (Classical.byContradiction q172) :); have q178 := (fun
                                                  (q162 : ¬Tropic.Good Mist.kit true false q3) => have q175 := (Tropic.Step.prod_sign _ _ q3 q21 rfl _ true (Classical.byContradiction q126) (Tropic.Step.sign_cover _ _ q162) :);
                                                  have q176 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q174) q175 :); (Tropic.Step.prod_nz Mist.kit q9 q3 q21 rfl q118 q150 q176 :) :);
                                                  have q179 := (Tropic.Step.prod_sign _ _ _ q12 rfl _ _ (Classical.byContradiction q178) (Classical.byContradiction q95) :); have q180 := (Tropic.Step.prod_sign _ _ _ q18
                                                  (Tropic.Op.divRow Mist.kit q12 q16) false _ q179 (Classical.byContradiction q100) :); have q182 := (fun (q161 : Tropic.Good Mist.kit true true q18) =>
                                                  Tropic.Step.prod_nz Mist.kit q12 q17 q18 (Tropic.Op.divRow Mist.kit q12 q16) q151 q112 (Tropic.Step.sign_zero _ _ q180 q161) :);
                                                  (Tropic.Lin.finish Mist.kit q24 true q23 false (Tropic.Pack.spot (Nat.pow 47 20)) (@Tropic.spot_intro _ _ 20 _ 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 2)) (Tropic.Pack.spot (Nat.pow 47 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 4)) (Tropic.Pack.spot (Nat.pow 47 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 6)) (Tropic.Pack.spot (Nat.pow 47 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8)))) (Tropic.Pack.swap
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 9)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 47 10)) (Tropic.Pack.spot (Nat.pow 47 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 47 5)) (Tropic.Pack.spot (Nat.pow 47 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.Pack.spot (Nat.pow 47 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 15))
                                                     (Tropic.Pack.spot (Nat.pow 47 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 17)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 18))
                                                     (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 17))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 47 20)) (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 6))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 21)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 22)) (Tropic.Pack.spot
                                                     (Nat.pow 47 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Pack.spot
                                                     (Nat.pow 47 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 22))))))))) (Tropic.Pack.spot (Nat.pow 47 11))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4)))
                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) (Tropic.Pack.spot (Nat.pow 47 18))))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q160) 0 (@Tropic.checked _ q24 _ 47 rfl rfl)
                                                     (Mist.Rule.bridge_sr q18 q21 false q145 q182) :)
                                                exact Classical.byContradiction q184)

lemma cost_psi_ratio {z} (nz : pr z ≠ 0) (x) :
    w.v (E.T.psi z x / E.T.sigma z) / E.weight w 1 z x =
    E.delta w (pr x + pr z) / E.delta w (pr z) := by
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Theta.sigma E.T z
   let q3 := DFunLike.coe (World.v w) (Theta.psi E.T z x / q2)
   let q4 := weight E w 1 z x
   let q5 := E.delta w (DFunLike.coe pr x + DFunLike.coe pr z)
   let q6 := E.delta w (DFunLike.coe pr z)
   let q7 : ℝ := Tropic.Op.inv Mist.kit q4
   let q8 : ℝ := Tropic.Op.div Mist.kit q3 q4
   let q9 := Real.log q8
   let q10 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9
   let q11 : ℝ := Tropic.Op.inv Mist.kit q6
   let q12 : ℝ := Tropic.Op.div Mist.kit q5 q6
   let q13 := Real.log q12
   let q14 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q11)) q13
   let q15 : ℝ := Tropic.Op.sub Mist.kit q9 q13
   let q16 := DFunLike.coe (World.v w) (Theta.psi E.T z x)
   let q17 := Real.log q16
   let q18 : ℝ := Tropic.Op.div Mist.kit q16 q4
   let q19 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q7)) (Real.log q18)
   let q20 := Real.exp (E.logN w (DFunLike.coe pr z))
   let q21 : ℝ := Tropic.Op.mul Mist.kit q20 q5
   let q22 : ℝ := Tropic.Op.mul Mist.kit q6 q20
   let q23 : ℝ := Tropic.Op.inv Mist.kit (DFunLike.coe (World.v w) q2)
   let q24 : ℝ := Tropic.Op.div Mist.kit q16 (DFunLike.coe (World.v w) q2)
   let q25 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q17 (Real.log q23)) (Real.log q24)
   let q26 : (Tropic.Basis Mist.kit) := { base := 59, env := Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log q7) fun h =>
                                            Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7))) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q10) fun h => q9) (Tropic.fork Mist.kit 5 (fun h => Real.log q11) fun h =>
                                            Real.log q6))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 8 (fun h => Real.log q5) fun h => Tropic.Op.add Mist.kit (Real.log q5)
                                            (Real.log q11))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q14) fun h => q13) (Tropic.fork Mist.kit 12 (fun h => q15) fun h => q17)))) (Tropic.fork Mist.kit 20
     (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.add Mist.kit q17 (Real.log q7)) (Tropic.fork Mist.kit 15 (fun h => q19) fun h => Real.log q18)) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h =>
     Real.log q20) fun h => Tropic.Op.add Mist.kit (Real.log q20) (Real.log q5)) (Tropic.fork Mist.kit 19 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q5)) (Real.log q21)) fun h => Real.log q21)))
     (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q20)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q20))
     (Real.log q22)) (Tropic.fork Mist.kit 23 (fun h => Real.log q22) fun h => Real.log (DFunLike.coe (World.v w) q2))) (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => Real.log q23) fun h => Tropic.Op.add Mist.kit q17
     (Real.log q23)) (Tropic.fork Mist.kit 27 (fun h => q25) fun h => Real.log q24)))) }
   have q27 := Tropic.spot_intro Mist.kit q26 0 (Real.log q3) 59 rfl rfl
   have q28 := Tropic.spot_intro Mist.kit q26 1 (Real.log q7) 59 rfl rfl
   have q29 := Tropic.spot_intro Mist.kit q26 2 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) 59 rfl rfl
   have q30 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7))
   have q31 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q27 _ _ q28 _ _ q29 q30)
   have q32 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log q7)) q9
   have q33 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q26 3 q10 59 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q26 4 q9 59 rfl rfl) _ _ q29 q32
   have q34 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 5 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 6 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 7 _ 59 rfl rfl)
     (@Mist.Rule.log_inv q6))) _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 8 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 5 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 9 _ 59 rfl rfl) rfl)
   have q35 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q31 _ q33) _ q34
   have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q26 12 q15 59 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q26 11 q13 59 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q26 4 q9 59 rfl rfl) (Tropic.Op.subRow Mist.kit q9 q13)
   have q37 := Tropic.spot_intro Mist.kit q26 9 (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q11)) 59 rfl rfl
   have q38 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q11)) q13
   have q39 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q26 10 q14 59 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q26 11 q13 59 rfl rfl) _ _ q37 q38
   have q40 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q39) _ q36
   have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 q19 _ (@Tropic.spot_intro _ q26 15 q19 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 16 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 14 _ 59 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 17 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 8 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 18 _ 59 rfl rfl) rfl))
   have q42 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q26 q17 _ (@Tropic.spot_intro _ q26 13 q17 59 rfl rfl) _ _ q28 _ _ (@Tropic.spot_intro _ q26 14 _ 59 rfl rfl) rfl) _ q41
   have q43 := Tropic.Lin.rzPlus _ _ _ q35 _ (Tropic.Lin.rzPlus _ _ _ q40 _ q42)
   have q44 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 19 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 20 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 18 _ 59 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
     (@Tropic.Lin.req _ q26 _ _ (@Tropic.spot_intro _ q26 16 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 20 _ 59 rfl rfl) (@Mist.Rule.eq_log q18 q21 (@cost_psi E w z x)))
   have q45 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 6 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 17 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 21 _ 59 rfl rfl) rfl) _ (@Tropic.Lin.rzNeg _ q26 _
     (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 22 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 23 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 21 _ 59 rfl rfl) (@Tropic.Op.subRow _ _ _)))
   have q46 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q26 _ _ (@Tropic.spot_intro _ q26 24 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 23 _ 59 rfl rfl) (@Mist.Rule.eq_log _ q22 (@metric E w z)))
   have q47 := Tropic.Lin.rzPlus _ _ _ q46 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 25 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 24 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 7 _ 59 rfl rfl) (@Mist.Rule.log_inv _))
   have q48 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q26 q25 _ (@Tropic.spot_intro _ q26 27 q25 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 28 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 26 _ 59 rfl rfl) (@Tropic.Op.subRow _ _ _)) _
     (@Tropic.Lin.req _ q26 _ _ q27 _ _ (@Tropic.spot_intro _ q26 28 _ 59 rfl rfl) (@Mist.Rule.eq_log q3 q24 (@Mist.Abs.div _ _ _ _ q2)))
   have q49 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 q17 _ (@Tropic.spot_intro _ q26 13 q17 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 25 _ 59 rfl rfl) _ _
     (@Tropic.spot_intro _ q26 26 _ 59 rfl rfl) rfl)) _ q48
   have q50 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q44 _ q45) _ (Tropic.Lin.rzPlus _ _ _ q47 _ q49)
   have q51 := Tropic.Lin.ofZero _ _ true q15 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q50)
   have q56 := fun (q54 : Tropic.Good Mist.kit false false q20) => Mist.Rule.exp_pos _ (Tropic.Step.of_zero Mist.kit q20 true q54)
   let q59 : ℝ := Tropic.Op.sub Mist.kit q8 q12
   have q61 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 5 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 6 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 7 _ 59 rfl rfl) (@Mist.Rule.log_inv q6)) _
     (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 8 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 5 _ 59 rfl rfl) _ _ q37 rfl))
   have q62 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q26 _ (Tropic.Lin.radd _ _ _ _ q27 _ _ q28 _ _ q29 q30) _ (@Tropic.Lin.rzNeg _ q26 _ q33)) _ q61
   have q63 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 q17 _ (@Tropic.spot_intro _ q26 13 q17 59 rfl rfl) _ _ q28 _ _ (@Tropic.spot_intro _ q26 14 _ 59 rfl rfl) rfl)) _ (@Tropic.Lin.rzPlus _ q26 _
     (@Tropic.Lin.radd _ q26 q19 _ (@Tropic.spot_intro _ q26 15 q19 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 16 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 14 _ 59 rfl rfl) (@Tropic.Op.subRow _ _ _)) _ (@Tropic.Lin.radd _ q26 _ _
     (@Tropic.spot_intro _ q26 17 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 8 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 18 _ 59 rfl rfl) rfl))
   have q64 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q26 _ q39 _ (@Tropic.Lin.rzNeg _ q26 _ q36)) _ q63
   have q65 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q26 _ _ (@Tropic.spot_intro _ q26 16 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 20 _ 59 rfl rfl) (@Mist.Rule.eq_log q18 q21 (@cost_psi E w z x)))
   have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 19 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 20 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 18 _ 59 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q65
   have q67 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 6 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 17 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 21 _ 59 rfl rfl) rfl)) _
     (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 22 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 23 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 21 _ 59 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q68 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q26 _ _ (@Tropic.spot_intro _ q26 24 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 23 _ 59 rfl rfl) (@Mist.Rule.eq_log _ q22 (@metric E w z))) _ (@Tropic.Lin.rzNeg _ q26 _
     (@Tropic.Lin.radd _ q26 _ _ (@Tropic.spot_intro _ q26 25 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 24 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 7 _ 59 rfl rfl) (@Mist.Rule.log_inv _)))
   have q69 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q26 _ _ q27 _ _ (@Tropic.spot_intro _ q26 28 _ 59 rfl rfl) (@Mist.Rule.eq_log q3 q24 (@Mist.Abs.div _ _ _ _ q2)))
   have q70 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q26 _ (@Tropic.Lin.radd _ q26 q25 _ (@Tropic.spot_intro _ q26 27 q25 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 28 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 26 _ 59 rfl rfl)
     (@Tropic.Op.subRow _ _ _))) _ q69
   have q71 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q26 q17 _ (@Tropic.spot_intro _ q26 13 q17 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 25 _ 59 rfl rfl) _ _ (@Tropic.spot_intro _ q26 26 _ 59 rfl rfl) rfl) _ q70
   have q72 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q66 _ q67) _ (Tropic.Lin.rzPlus _ _ _ q68 _ q71)
   have q73 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q62 _ q64) _ q72
   have q78 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q4
   have q79 := Tropic.Step.inv_good Mist.kit q4 q7 rfl true true
   have q81 := fun (q77 : ¬Tropic.Good Mist.kit true false q7) => @Iff.mp (0 < q4) (¬Tropic.Good Mist.kit true true q4) q78 (weight_pos E w 1 z x) (Iff.mp q79 (Tropic.Step.sign_cover _ _ q77))
   have q82 := Tropic.Step.prod_sign _ q16 _ q18 (Tropic.Op.divRow Mist.kit q16 q4) false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Classical.byContradiction q81)
   have q83 := @Iff.mp (Tropic.Good Mist.kit true false q18) (Tropic.Good Mist.kit true false q21) (Mist.Rule.eq_sign _ _ false (cost_psi E w z x)) q82
   have q86 := fun (q84 : ¬Tropic.Good Mist.kit true false q20) => Mist.Rule.exp_pos _ (Tropic.Step.sign_cover _ _ q84)
   have q89 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q6
   have q90 := Tropic.Step.inv_good Mist.kit q6 q11 rfl true true
   have q92 := fun (q88 : ¬Tropic.Good Mist.kit true false q11) => @Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q89 (delta_pos E w nz) (Iff.mp q90 (Tropic.Step.sign_cover _ _ q88))
   have q99 := fun (q75 : ¬Tropic.Good Mist.kit true false q12) => have q94 := (fun (q87 : Tropic.Good Mist.kit true false q5) => have q93 := (Tropic.Step.prod_sign _ _ _ q12 (Tropic.Op.divRow Mist.kit q5 q6) _ _ q87
     (Classical.byContradiction q92) :); (q75 q93 :) :); have q95 := (Tropic.Step.prod_sign _ _ q5 q21 rfl _ true (Classical.byContradiction q86) (Tropic.Step.sign_cover _ _ q94) :); have q97 := (fun
     (q76 : ¬Tropic.Good Mist.kit false false q5) => Tropic.Step.prod_nz Mist.kit q20 q5 q21 rfl q56 q76 (Tropic.Step.sign_zero _ _ q83 q95) :); have q98 := (Tropic.Step.prod_left Mist.kit q5 q11 q12 (Tropic.Op.divRow Mist.kit q5 q6)
     (Classical.byContradiction q97) :); (q75 (Tropic.Step.of_zero Mist.kit q12 false q98) :)
   have q106 := fun (q103 : Tropic.Good Mist.kit false false q7) => have q104 := (Iff.mp q79 (Tropic.Step.of_zero Mist.kit q7 true q103) :); (@Iff.mp (0 < q4) (¬Tropic.Good Mist.kit true true q4) q78 (weight_pos E w 1 z x) q104 :)
   have q112 := @Mist.Abs.div ℂ Complex.instField (World.v w) (Theta.psi E.T z x) q2
   have q113 := Tropic.Op.divRow Mist.kit q16 (DFunLike.coe (World.v w) q2)
   have q114 := Tropic.Step.inv_good Mist.kit (DFunLike.coe (World.v w) q2) q23 rfl true false
   have q115 := @Mist.Abs.basic ℂ Complex.instField (World.v w) q2
   let q123 := Model.rho E.toModel w (DFunLike.coe pr x)
   have q124 := Tropic.Op.leSub Mist.kit q123 (Tropic.Step.one Mist.kit)
   have q125 := @Iff.mp (q123 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q123 (Tropic.Step.one Mist.kit))) q124 (@And.left _ _ (@And.right _ _ (@Model.rho_basic _ w _)))
   have q127 := fun (q122 : ¬Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => Mist.Rule.bridge_np q123 (Tropic.Step.one Mist.kit) true q125 q122 (@And.left _ _ (@Model.rho_basic _ w _))
   have q129 := fun (q121 : ¬Tropic.Good Mist.kit true false (slack E w)) => Mist.Rule.bridge_np (Tropic.Step.one Mist.kit) (slack E w) true (@Iff.mp _ _ (@Tropic.Op.leSub _ _ _) (@And.left _ _ (@slack_basic E w))) q121
     (Classical.byContradiction q127)
   let q130 := Model.rho E.toModel w (DFunLike.coe pr x + DFunLike.coe pr z)
   let q131 : ℝ := Tropic.Op.mul Mist.kit (slack E w) q5
   have q132 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q130 q131)) (Tropic.Op.leSub Mist.kit q130 q131) (@And.right _ _ (@delta_compare E w _))
   let q135 : ℝ := Tropic.Op.mul Mist.kit (slack E w) q130
   have q137 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q135)) (Tropic.Op.leSub Mist.kit q5 q135) (@And.left _ _ (@delta_compare E w _))
   have q145 := fun (q142 : Tropic.Good Mist.kit false false q11) => have q143 := (Iff.mp q90 (Tropic.Step.of_zero Mist.kit q11 true q142) :); (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q89 (delta_pos E w nz) q143 :)
   have q154 := Tropic.spot_intro Mist.kit q26 19 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q5)) (Real.log q21)) 59 rfl rfl
   have q159 := Tropic.Step.inv_good Mist.kit q6 q11 rfl false false
   have q162 := fun (q158 : Tropic.Good Mist.kit false false q6) => have q160 := (Tropic.Step.of_zero Mist.kit q11 true (Iff.mpr q159 q158) :);
     (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q89 (delta_pos E w nz) (Iff.mp q90 q160) :)
   have q163 := Tropic.Step.prod_nz Mist.kit q6 q20 q22 rfl q162 q56
   have q164 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q20)) (Real.log q22)) true (Mist.Rule.log_mul _ _ _ rfl q163)
   have q165 := Tropic.Lin.ofGood _ _ _ q15 _ _ _ (@Tropic.spot_intro _ q26 22 _ 59 rfl rfl) q164
   have q167 := @Iff.mp (Tropic.Good Mist.kit true false (DFunLike.coe (World.v w) q2)) (Tropic.Good Mist.kit true false q22) (Mist.Rule.eq_sign _ _ false (metric E w z)) (And.left q115)
   have q168 := Tropic.Step.inv_good Mist.kit (DFunLike.coe (World.v w) q2) q23 rfl true true
   have q172 := fun (q166 : Tropic.Good Mist.kit false false q23) => have q169 := (Iff.mp q168 (Tropic.Step.of_zero Mist.kit q23 true q166) :); have q170 := (@Iff.mp (Tropic.Good Mist.kit true true (DFunLike.coe (World.v w) q2))
     (Tropic.Good Mist.kit true true q22) (Mist.Rule.eq_sign _ _ true (metric E w z)) q169 :); (Tropic.Step.prod_nz Mist.kit q6 q20 q22 rfl q162 q56 (Tropic.Step.sign_zero _ _ q167 q170) :)
   have q183 := fun (q60 : ¬Tropic.Good Mist.kit true true q59) => have q102 := (fun (q74 : Tropic.Good Mist.kit false false q3) => have q100 := (Tropic.Step.prod_sign _ _ _ q8 (Tropic.Op.divRow Mist.kit q3 q4) _ _
     (Tropic.Step.of_zero Mist.kit q3 true q74) (Classical.byContradiction q81) :); (Mist.Rule.bridge_pn q8 q12 false q60 (Classical.byContradiction q99) q100 :) :); have q107 := (Tropic.Step.prod_nz Mist.kit q3 q7 q8
     (Tropic.Op.divRow Mist.kit q3 q4) q102 q106 :); have q108 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q3 q4) q107 :); have q109 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro Mist.kit q26 3 q10 59 rfl rfl)
     (Tropic.Step.of_zero Mist.kit q10 false q108) :); have q120 := (fun (q111 : Tropic.Good Mist.kit false false q16) => have q116 := (Tropic.Step.prod_sign _ _ _ q24 q113 _ _ (Tropic.Step.of_zero Mist.kit q16 true q111) (Iff.mpr q114
     (And.left q115)) :); have q117 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q24) (Mist.Rule.eq_sign _ _ true q112) q116 :); have q118 := (Tropic.Step.prod_sign _ _ _ q8
     (Tropic.Op.divRow Mist.kit q3 q4) _ _ q117 (Classical.byContradiction q81) :); (Mist.Rule.bridge_pn q8 q12 false q60 (Classical.byContradiction q99) q118 :) :); have q141 := (fun (q110 : Tropic.Good Mist.kit false false q5) =>
     have q133 := (Tropic.Step.prod_right Mist.kit (slack E w) q5 q131 rfl q110 :); have q134 := (Mist.Rule.bridge_nn q130 q131 true q132 (Tropic.Step.of_zero Mist.kit q131 true q133) :); have q136 := (Tropic.Step.prod_sign Mist.kit
     (slack E w) q130 q135 (@Eq.refl ℝ q135) false true (Classical.byContradiction q129) q134 :); have q138 := (Tropic.Step.prod_sign Mist.kit q20 q5 q21 (@Eq.refl ℝ q21) false true (Classical.byContradiction q86)
     (Mist.Rule.bridge_nn q5 q135 true q137 q136) :); have q139 := (@Iff.mpr (Tropic.Good Mist.kit true true q18) (Tropic.Good Mist.kit true true q21) (Mist.Rule.eq_sign _ _ true (cost_psi E w z x)) q138 :);
     (Tropic.Step.prod_nz Mist.kit q16 q7 q18 (Tropic.Op.divRow Mist.kit q16 q4) q120 q106 (Tropic.Step.sign_zero _ _ q82 q139) :) :); have q146 := (Tropic.Step.prod_nz Mist.kit q5 q11 q12 (Tropic.Op.divRow Mist.kit q5 q6) q141 q145 :);
     have q147 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q5 q6) q146 :); have q148 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro Mist.kit q26 10 q14 59 rfl rfl) (Tropic.Step.of_zero Mist.kit q14 true q147) :);
     have q149 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 59 3)) q109 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 10))) q148 :); have q150 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q73) _ q149 :);
     have q151 := (Tropic.Step.prod_nz Mist.kit q16 q7 q18 (Tropic.Op.divRow Mist.kit q16 q4) q120 q106 :); have q152 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q16 q4) q151 :); have q153 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _
     (Tropic.spot_intro Mist.kit q26 15 q19 59 rfl rfl) (Tropic.Step.of_zero Mist.kit q19 true q152) :); have q155 := (Tropic.Step.prod_nz Mist.kit q20 q5 q21 rfl q56 q141 :); have q156 := (Tropic.Step.of_zero Mist.kit
     (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q20) (Real.log q5)) (Real.log q21)) false (Mist.Rule.log_mul _ _ _ rfl q155) :); have q157 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 15))) q153
     (Tropic.Pack.spot (Nat.pow 59 19)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q154 q156) :); have q173 := (Tropic.Step.prod_nz Mist.kit q16 q23 q24 q113 q120 q172 :); have q174 := (Tropic.Step.of_zero Mist.kit q25 false
     (Mist.Rule.log_mul _ _ _ q113 q173) :); have q175 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro Mist.kit q26 27 q25 59 rfl rfl) q174 :); have q176 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 59 22))) q165 (Tropic.Pack.spot (Nat.pow 59 27)) q175 :); have q177 := (Tropic.Lin.plus _ _ _ _ _ q150 _ (Tropic.Lin.plus _ _ _ _ _ q157 _ q176) :); have q181 := (fun (q178 : Tropic.Good Mist.kit true true q12) =>
     have q179 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q99) q178 :); (Tropic.Step.prod_nz Mist.kit q5 q11 q12 (Tropic.Op.divRow Mist.kit q5 q6) q141 q145 q179 :) :);
     (Tropic.Lin.finish Mist.kit q26 true q15 true (Tropic.Pack.spot (Nat.pow 59 12)) (Tropic.spot_intro Mist.kit q26 12 q15 59 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 0)) (Tropic.Pack.spot (Nat.pow 59 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.Pack.spot (Nat.pow 59 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 5)) (Tropic.Pack.spot
        (Nat.pow 59 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 8)) (Tropic.Pack.spot (Nat.pow 59 5))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 59 9))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 10)) (Tropic.Pack.spot (Nat.pow 59 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 9))))
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 12)) (Tropic.Pack.spot (Nat.pow 59 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 4)))))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 13)) (Tropic.Pack.spot (Nat.pow 59 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 59 15)) (Tropic.Pack.spot (Nat.pow 59 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 14)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 17)) (Tropic.Pack.spot (Nat.pow 59 8)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 18)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 19)) (Tropic.Pack.spot
        (Nat.pow 59 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 18))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 20)))))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 6)) (Tropic.Pack.spot (Nat.pow 59 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 21))))) (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 59 22)) (Tropic.Pack.spot (Nat.pow 59 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 21)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 24))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 23)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 25)) (Tropic.Pack.spot (Nat.pow 59 24))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 59 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 13)) (Tropic.Pack.spot (Nat.pow 59 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 26)))) (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 27)) (Tropic.Pack.spot (Nat.pow 59 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 26))))) (Tropic.Pack.swap (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 59 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 28)))))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 10))))) (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 15))) (Tropic.Pack.spot (Nat.pow 59 19))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 22))) (Tropic.Pack.spot (Nat.pow 59 27))))) q177 0
        (@Tropic.checked _ q26 _ 59 rfl rfl) (Mist.Rule.bridge_s q8 q12 false q60 q181) :)
   have q191 := Tropic.Step.prod_sign _ q16 _ q24 q113 false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Iff.mpr q114 (And.left q115))
   have q192 := @Iff.mpr (Tropic.Good Mist.kit true false q3) (Tropic.Good Mist.kit true false q24) (Mist.Rule.eq_sign _ _ false q112) q191
   have q193 := Tropic.Step.prod_sign _ _ _ q8 (Tropic.Op.divRow Mist.kit q3 q4) _ _ q192 (Classical.byContradiction q81)
   have q218 := Tropic.spot_intro Mist.kit q26 22 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q20)) (Real.log q22)) 59 rfl rfl
   have q219 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q20)) (Real.log q22)) false (Mist.Rule.log_mul _ _ _ rfl q163)
   have q226 := fun (q1 : ¬q3 / q4 = q5 / q6) => have q186 := (fun (q58 : Tropic.Good Mist.kit true false q59) => have q184 := (Tropic.Step.sign_zero _ _ q58 (Classical.byContradiction q183) :); have q185 := (@Iff.mpr _
     (Tropic.Good Mist.kit false false q59) (Tropic.Op.eqSub Mist.kit q8 q12) q184 :); (q1 q185 :) :); have q194 := (fun (q57 : Tropic.Good Mist.kit false false q5) => have q187 := (Tropic.Step.prod_right Mist.kit
     (slack E w) q5 q131 rfl q57 :); have q188 := (Mist.Rule.bridge_nn q130 q131 true q132 (Tropic.Step.of_zero Mist.kit q131 true q187) :); have q189 := (Tropic.Step.prod_sign Mist.kit (slack E w) q130 q135 (@Eq.refl ℝ q135) false true
     (Classical.byContradiction q129) q188 :); have q190 := (Tropic.Step.prod_sign Mist.kit q5 q11 q12 (Tropic.Op.divRow Mist.kit q5 q6) true false (Mist.Rule.bridge_nn q5 q135 true q137 q189) (Classical.byContradiction q92) :);
     (Mist.Rule.bridge_pn q8 q12 true q186 q190 q193 :) :); have q198 := (fun (q53 : Tropic.Good Mist.kit false false q16) => have q195 := (Tropic.Step.prod_sign _ _ _ q18 (Tropic.Op.divRow Mist.kit q16 q4) _ _
     (Tropic.Step.of_zero Mist.kit q16 true q53) (Classical.byContradiction q81) :); have q196 := (@Iff.mp (Tropic.Good Mist.kit true true q18) (Tropic.Good Mist.kit true true q21) (Mist.Rule.eq_sign _ _ true (cost_psi E w z x)) q195 :);
     (Tropic.Step.prod_nz Mist.kit q20 q5 q21 rfl q56 q194 (Tropic.Step.sign_zero _ _ q83 q196) :) :); have q201 := (fun (q52 : Tropic.Good Mist.kit false false q3) => have q199 := (@Iff.mp (Tropic.Good Mist.kit true true q3)
     (Tropic.Good Mist.kit true true q24) (Mist.Rule.eq_sign _ _ true q112) (Tropic.Step.of_zero Mist.kit q3 true q52) :); (Tropic.Step.prod_nz Mist.kit q16 q23 q24 q113 q198 q172 (Tropic.Step.sign_zero _ _ q191 q199) :) :);
     have q202 := (Tropic.Step.prod_nz Mist.kit q3 q7 q8 (Tropic.Op.divRow Mist.kit q3 q4) q201 q106 :); have q203 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q3 q4) q202 :); have q204 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _
     (Tropic.spot_intro Mist.kit q26 3 q10 59 rfl rfl) (Tropic.Step.of_zero Mist.kit q10 true q203) :); have q205 := (Tropic.Step.prod_nz Mist.kit q5 q11 q12 (Tropic.Op.divRow Mist.kit q5 q6) q194 q145 :);
     have q206 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q5 q6) q205 :); have q207 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro Mist.kit q26 10 q14 59 rfl rfl) (Tropic.Step.of_zero Mist.kit q14 false q206) :);
     have q208 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 3))) q204 (Tropic.Pack.spot (Nat.pow 59 10)) q207 :); have q209 := (Tropic.Step.prod_nz Mist.kit q16 q7 q18
     (Tropic.Op.divRow Mist.kit q16 q4) q198 q106 :); have q210 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q16 q4) q209 :); have q211 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro Mist.kit q26 15 q19 59 rfl rfl)
     (Tropic.Step.of_zero Mist.kit q19 false q210) :); have q212 := (Tropic.Step.prod_nz Mist.kit q20 q5 q21 rfl q56 q194 :); have q213 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q20)
     (Real.log q5)) (Real.log q21)) true (Mist.Rule.log_mul _ _ _ rfl q212) :); have q214 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 59 15)) q211 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 19)))
     (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q154 q213) :); have q215 := (Tropic.Step.prod_nz Mist.kit q16 q23 q24 q113 q198 q172 :); have q216 := (Tropic.Step.of_zero Mist.kit q25 true (Mist.Rule.log_mul _ _ _ q113 q215) :);
     have q217 := (Tropic.Lin.ofGood _ _ _ q15 _ _ _ (Tropic.spot_intro Mist.kit q26 27 q25 59 rfl rfl) q216 :); have q220 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 59 22)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q218 q219)
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 27))) q217 :); have q221 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q51 _ q208) _ (Tropic.Lin.plus _ _ _ _ _ q214 _ q220) :); have q224 := (fun
     (q222 : Tropic.Good Mist.kit true true q8) => Tropic.Step.prod_nz Mist.kit q3 q7 q8 (Tropic.Op.divRow Mist.kit q3 q4) q201 q106 (Tropic.Step.sign_zero _ _ q193 q222) :);
     (Tropic.Lin.finish Mist.kit q26 true q15 false (Tropic.Pack.spot (Nat.pow 59 12)) (@Tropic.spot_intro _ _ 12 _ 59 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 0)) (Tropic.Pack.spot (Nat.pow 59 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
        (Nat.pow 59 3)) (Tropic.Pack.spot (Nat.pow 59 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 5)) (Tropic.Pack.spot
        (Nat.pow 59 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 8)) (Tropic.Pack.spot (Nat.pow 59 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 9))))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 10)) (Tropic.Pack.spot (Nat.pow 59 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 9)))))
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 12)) (Tropic.Pack.spot (Nat.pow 59 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 4))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 59 13)) (Tropic.Pack.spot (Nat.pow 59 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 15))
        (Tropic.Pack.spot (Nat.pow 59 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 14))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 17)) (Tropic.Pack.spot (Nat.pow 59 8)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 18))))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 19)) (Tropic.Pack.spot (Nat.pow 59 20)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 18)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 16)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 59 6)) (Tropic.Pack.spot (Nat.pow 59 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 22)) (Tropic.Pack.spot
        (Nat.pow 59 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 21))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 24)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 59 23))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 25)) (Tropic.Pack.spot (Nat.pow 59 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 7))))) (Tropic.Pack.plus (Tropic.Pack.swap
        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 13)) (Tropic.Pack.spot (Nat.pow 59 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 26))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 59 27)) (Tropic.Pack.spot (Nat.pow 59 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 26)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 0)) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 59 28))))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 3))) (Tropic.Pack.spot (Nat.pow 59 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 15)) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 59 19)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 22)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 27)))))) q221 0 (@Tropic.checked _ q26 _ 59 rfl rfl)
        (Mist.Rule.bridge_sr q8 q12 false q186 q224) :)
   exact Classical.byContradiction q226)

lemma weight_prod_psi {n} (a : Fin n → Z) (x) :
    E.weight w n (∑ i, a i) x = ∏ i, E.weight w 1 (a i) x := by
  simp [weight,map_sum, ←Real.exp_sum, Finset.sum_add_distrib]

lemma cost_factor {d z f} (hf : E.T.Sec d z f) (ne : f ≠ 0) :
    ∃ (n : ℕ) (P : Fin n → Pt) (c : ℝ), d = n ∧ 0 < c ∧
      ∀ x, w.v (f x) / E.weight w d z x = c * ∏ i, E.delta w (pr x - P i) := by
  obtain ⟨n,a,l,c,rfl,h,rfl,hc,e⟩ := hf.factor ne
  refine ⟨n, fun i ↦ -pr (a i), w.v c * ∏ i, Real.exp (E.logN w (pr (a i))), rfl,
    mul_pos (w.v.pos hc) (Finset.prod_pos fun _ _ ↦ Real.exp_pos _),fun x ↦ ?_⟩
  rw [E.weight_relabel w (show pr (l + ∑ i, a i) = pr (∑ i, a i) by rw [map_add,h,zero_add]),
    weight_prod_psi,e,map_mul,map_mul,map_pow,World.v_phase,one_pow,mul_one,map_prod,
    mul_div_assoc,←Finset.prod_div_distrib]
  simp only [cost_psi,Finset.prod_mul_distrib,sub_neg_eq_add,mul_assoc]

lemma cost_zero (d z x) (v : ℂ) :
    w.v v / E.weight w d z x = 0 ↔ v = 0 := by (set_option backward.isDefEq.respectTransparency false in
                                                let q2 := DFunLike.coe (World.v w) v
                                                let q3 := weight E w d z x
                                                have q7 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q3
                                                have q8 := Tropic.Step.inv_good Mist.kit q3 (Tropic.Op.inv Mist.kit q3) rfl true true
                                                have q10 := fun (q6 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit q3)) => @Iff.mp (0 < q3) (¬Tropic.Good Mist.kit true true q3) q7 (weight_pos E w d z x) (Iff.mp q8
                                                  (Tropic.Step.of_zero _ _ true q6))
                                                let q12 : ℝ := Tropic.Op.div Mist.kit q2 q3
                                                have q18 := @Mist.Abs.basic ℂ Complex.instField (World.v w) v
                                                have q22 := fun (q1 : ¬(q2 / q3 = 0 ↔ v = 0)) => have q17 := (fun (q4 : ¬v = 0) => have q13 := (fun (q11 : ¬Tropic.Good Mist.kit false false q12) => q1 (@Tropic.Op.iffNeg _ _ q11 q4) :);
                                                  have q15 := (fun (q5 : ¬Tropic.Good Mist.kit false false q2) => Tropic.Step.prod_nz Mist.kit q2 (Tropic.Op.inv Mist.kit q3) q12 (Tropic.Op.divRow Mist.kit q2 q3) q5 q10
                                                  (Classical.byContradiction q13) :); have q16 := (Iff.mp (@And.right _ _ (@Mist.Abs.basic _ _ _ v)) (Classical.byContradiction q15) :); (q4 q16 :) :); have q19 := (Iff.mpr (And.right q18)
                                                  (Classical.byContradiction q17) :); have q20 := (Tropic.Step.prod_left Mist.kit q2 (Tropic.Op.inv Mist.kit q3) q12 (Tropic.Op.divRow Mist.kit q2 q3) q19 :);
                                                  have q21 := (Tropic.Op.iffPos _ _ q20 (Classical.byContradiction q17) :); (q1 q21 :)
                                                exact Classical.byContradiction q22)

lemma cost_bound_factor {d z f} (hf : E.T.Sec d z f) :
    ∃ (P : Fin d.toNat → Pt) (c : ℝ), 0 ≤ c ∧
      ∀ x, w.v (f x) / E.weight w d z x = c * ∏ i, E.delta w (pr x - P i) := by
  by_cases ne : f = 0
  · exact ⟨0,0,le_rfl,by simp [ne]⟩
  · obtain ⟨n,P,c,rfl,h,e⟩ := E.cost_factor w hf ne
    rw [Int.toNat_natCast]
    exact ⟨P,c,h.le,e⟩

end OAI.NumberTheory.RankCircuits.EC.Geo
