-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.Metric.Height

/-!
# Separation and Northcott

The product formula bounds the proximity of distinct points over a
fixed field in terms of their heights. Archimedean packing then gives
finiteness for bounded height.
-/

public section
noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Real Module

lemma OAI.NumberTheory.ShaFiniteness.WFinite.single_le {K : Amb} [NumberField K] {f : World → ℝ}
    (hf : WFinite f) (hK : Over K f) (h : ∀ w, 0 ≤ f w) (w : World) :
    f w ≤ finrank ℚ K * asum f := by
  have hpos : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rw [asum_lift hf hK, psum, mul_div_cancel₀ _ hpos.ne', ← hK.lift_place w]
  exact single_le_finsum _ (hf.lift_cofinite hK) (fun _ => h _)

namespace SAV

variable {K : Amb} [NumberField K]

namespace PV

variable (X : PV) {x y : X}

/-- Naive (logarithmic projective) height of an algebraic point. -/
@[expose] def naiveHeight (x : X) : ℝ := asum (fun w => log (X.size w x))

lemma size_le_exp (hx : X.Rat K x) (w : World) :
    X.size w x ≤ exp (finrank ℚ K * X.naiveHeight x) :=
  (log_le_iff_le_exp (X.size_pos ..)).mp
    ((X.wFinite_log_size hx.alg).single_le
      (fun _ _ h => congrArg _ (hx.over_size h))
      (fun _ => log_nonneg (X.one_le_size ..)) w)

set_option maxHeartbeats 4000000 in
lemma chord_separation (hx : X.Rat K x) (hy : X.Rat K y) (hne : x ≠ y) (w : World) :
    exp (-(finrank ℚ K * (X.naiveHeight x + X.naiveHeight y + log 2))) ≤
      X.chord w x y := by
  obtain ⟨i, j, hij⟩ : ∃ i j, X.coord x i * X.coord y j ≠ X.coord x j * X.coord y i := by
    by_contra! h; exact hne (X.ext h)
  let z := X.coord x i * X.coord y j - X.coord x j * X.coord y i
  have hz : z ∈ K := K.sub_mem (K.mul_mem (hx _) (hy _)) (K.mul_mem (hx _) (hy _))
  have hzpos (u : World) : 0 < u.v z := u.v.pos (sub_ne_zero.mpr hij)
  have hminor (u : World) :
      u.v z ≤ X.chord u x y * X.size u x * X.size u y :=
    X.minor_le_chord ..
  let f u := log (X.size u x) + log (X.size u y) + winf (log 2) u - log (u.v z)
  have hf : WFinite f := (((X.wFinite_log_size hx.alg).add
    (X.wFinite_log_size hy.alg)).add (.winf _)).sub (.log_v (le_alg K hz))
  have hfK : Over K f := by
    intro u u' h
    dsimp only [f, winf]
    exact congrArg₂ (· - ·) (congrArg₂ (· + ·)
      (congrArg₂ (· + ·) (congrArg _ (hx.over_size h)) (congrArg _ (hy.over_size h)))
      (over_wbase _ _ h)) (congrArg _ (over_v hz h))

  have he (u : World) :
      exp (f u) = X.size u x * X.size u y * u.loss 2 / u.v z := by
    have hw : exp (winf (log 2) u) = u.loss 2 := by
      cases u <;> simp [winf, wbase]
      exact exp_log (by norm_num)
    dsimp only [f]
    rw [exp_sub, exp_add, exp_add, exp_log (X.size_pos ..), exp_log (X.size_pos ..),
      hw, exp_log (hzpos u)]
  have hn (u : World) : 0 ≤ f u := by
    rw [← one_le_exp_iff, he]
    (set_option backward.isDefEq.respectTransparency false in
     let q2 := size X u x
     let q3 := size X u y
     have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q5 := World.loss u 2
     let q6 := DFunLike.coe (World.v u) z
     let q7 := q2 * q3 * q5 / q6
     let q8 : ℝ := Tropic.Op.add Mist.kit (log q2) (log q3)
     let q9 : ℝ := Tropic.Op.mul Mist.kit q2 q3
     let q10 := log q9
     let q11 : ℝ := Tropic.Op.sub Mist.kit q8 q10
     let q12 := log q5
     let q13 : ℝ := Tropic.Op.add Mist.kit q10 q12
     let q14 : ℝ := Tropic.Op.mul Mist.kit q9 q5
     let q15 := log q14
     let q16 : ℝ := Tropic.Op.sub Mist.kit q13 q15
     let q17 : ℝ := Tropic.Op.inv Mist.kit q6
     let q18 := log q6
     let q19 : ℝ := Tropic.Op.add Mist.kit q15 (log q17)
     let q20 : ℝ := Tropic.Op.div Mist.kit q14 q6
     let q21 := log q20
     let q22 : ℝ := Tropic.Op.sub Mist.kit q19 q21
     let q23 : ℝ := Tropic.Step.one Mist.kit
     let q24 : ℝ := Tropic.Op.sub Mist.kit (log q23) q21
     let q25 := chord X u x y
     let q26 := log q25
     let q27 : ℝ := Tropic.Op.add Mist.kit q26 (log q2)
     let q28 : ℝ := Tropic.Op.mul Mist.kit q25 q2
     let q29 := log q28
     let q30 : ℝ := Tropic.Op.sub Mist.kit q27 q29
     let q31 : ℝ := Tropic.Op.add Mist.kit q29 (log q3)
     let q32 : ℝ := Tropic.Op.mul Mist.kit q28 q3
     let q33 := log q32
     let q34 : ℝ := Tropic.Op.sub Mist.kit q31 q33
     let q35 : (Tropic.Basis Mist.kit) := { base := 53, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => log q2) (Tropic.fork Mist.kit 1 (fun h => log q3) fun h => q8))
                                              (Tropic.fork Mist.kit 3 (fun h => q11) (Tropic.fork Mist.kit 4 (fun h => q10) fun h => q12))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => q13) (Tropic.fork Mist.kit 7 (fun h =>
                                              q16) fun h => q15)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => log q17) fun h => q18) (Tropic.fork Mist.kit 11 (fun h => Tropic.Step.zero Mist.kit) fun h => q19))))
                                              (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13 (fun h => q22) (Tropic.fork Mist.kit 14 (fun h => q21) fun h => q24)) (Tropic.fork Mist.kit 16 (fun h => log q23)
       (Tropic.fork Mist.kit 17 (fun h => q26) fun h => q27))) (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 19 (fun h => q30) (Tropic.fork Mist.kit 20 (fun h => q29) fun h => q31)) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 22
       (fun h => q34) fun h => q33) (Tropic.fork Mist.kit 24 (fun h => Tropic.Op.sub Mist.kit q18 q33) fun h => Tropic.Op.sub Mist.kit q26 q12)))) }
     have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q35 3 q11 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 4 q10 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 2 q8 53 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q10)
     have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q35 4 q10 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 5 q12 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 6 q13 53 rfl rfl) rfl
     have q38 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzNeg _ _ _ q37)
     have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 53 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 53 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 53 rfl rfl) rfl)) _ q38
     have q40 := Tropic.Lin.radd Mist.kit q35 q22 (Tropic.Pack.spot (Nat.pow 53 13)) (Tropic.spot_intro Mist.kit q35 13 q22 53 rfl rfl) q21 (Tropic.Pack.spot (Nat.pow 53 14)) (Tropic.spot_intro Mist.kit q35 14 q21 53 rfl rfl) q19
       (Tropic.Pack.spot (Nat.pow 53 12)) (Tropic.spot_intro Mist.kit q35 12 q19 53 rfl rfl) (Tropic.Op.subRow Mist.kit q19 q21)
     have q41 := Tropic.spot_intro Mist.kit q35 9 (log q17) 53 rfl rfl
     have q42 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q35 8 q15 53 rfl rfl) _ _ q41 _ _ (Tropic.spot_intro Mist.kit q35 12 q19 53 rfl rfl) (@Eq.refl ℝ q19)
     have q43 := Tropic.Lin.rzNeg Mist.kit q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 8)) (Tropic.Pack.spot (Nat.pow 53 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12)))) q42
     have q44 := Tropic.Lin.radd Mist.kit q35 q16 (Tropic.Pack.spot (Nat.pow 53 7)) (Tropic.spot_intro Mist.kit q35 7 q16 53 rfl rfl) q15 (Tropic.Pack.spot (Nat.pow 53 8)) (Tropic.spot_intro Mist.kit q35 8 q15 53 rfl rfl) q13
       (Tropic.Pack.spot (Nat.pow 53 6)) (Tropic.spot_intro Mist.kit q35 6 q13 53 rfl rfl) (Tropic.Op.subRow Mist.kit q13 q15)
     have q45 := Tropic.spot_intro Mist.kit q35 11 (Tropic.Step.zero Mist.kit) 53 rfl rfl
     have q46 := Tropic.Lin.radd _ _ _ _ q41 _ _ (Tropic.spot_intro Mist.kit q35 10 q18 53 rfl rfl) _ _ q45 (Mist.Rule.log_inv q6)
     have q47 := Tropic.Lin.rzPlus Mist.kit q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 7)) (Tropic.Pack.spot (Nat.pow 53 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6)))) q44 (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 9)) (Tropic.Pack.spot (Nat.pow 53 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 11)))) q46
     have q48 := Tropic.Lin.rzPlus _ _ _ q47 _ (Tropic.Lin.rzPlus _ _ _ q43 _ q40)
     have q49 := Tropic.spot_intro Mist.kit q35 0 (log q2) 53 rfl rfl
     have q50 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q35 17 q26 53 rfl rfl) _ _ q49 _ _ (Tropic.spot_intro Mist.kit q35 18 q27 53 rfl rfl) (@Eq.refl ℝ q27)
     have q51 := Tropic.Lin.radd Mist.kit q35 q30 (Tropic.Pack.spot (Nat.pow 53 19)) (Tropic.spot_intro Mist.kit q35 19 q30 53 rfl rfl) q29 (Tropic.Pack.spot (Nat.pow 53 20)) (Tropic.spot_intro Mist.kit q35 20 q29 53 rfl rfl) q27
       (Tropic.Pack.spot (Nat.pow 53 18)) (Tropic.spot_intro Mist.kit q35 18 q27 53 rfl rfl) (Tropic.Op.subRow Mist.kit q27 q29)
     have q52 := Tropic.Lin.rzNeg Mist.kit q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 19)) (Tropic.Pack.spot (Nat.pow 53 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 18)))) q51
     have q53 := Tropic.spot_intro Mist.kit q35 16 (log q23) 53 rfl rfl
     have q54 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q35 15 q24 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 14 q21 53 rfl rfl) _ _ q53 (Tropic.Op.subRow Mist.kit (log q23) q21)
     have q55 := Tropic.Lin.rzNeg Mist.kit q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 15)) (Tropic.Pack.spot (Nat.pow 53 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16)))) q54
     have q56 := Tropic.Lin.rzPlus _ _ _ q55 _ (Tropic.Lin.rzPlus _ _ _ q50 _ q52)
     have q57 := Tropic.spot_intro Mist.kit q35 1 (log q3) 53 rfl rfl
     have q58 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q35 20 q29 53 rfl rfl) _ _ q57 _ _ (Tropic.spot_intro Mist.kit q35 21 q31 53 rfl rfl) rfl
     have q59 := Tropic.Lin.radd Mist.kit q35 q34 (Tropic.Pack.spot (Nat.pow 53 22)) (Tropic.spot_intro Mist.kit q35 22 q34 53 rfl rfl) q33 (Tropic.Pack.spot (Nat.pow 53 23)) (Tropic.spot_intro Mist.kit q35 23 q33 53 rfl rfl) q31
       (Tropic.Pack.spot (Nat.pow 53 21)) (Tropic.spot_intro Mist.kit q35 21 q31 53 rfl rfl) (Tropic.Op.subRow Mist.kit q31 q33)
     have q60 := Tropic.Lin.rzNeg Mist.kit q35 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 22)) (Tropic.Pack.spot (Nat.pow 53 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 21)))) q59
     have q61 := Tropic.spot_intro Mist.kit q35 24 (Tropic.Op.sub Mist.kit q18 q33) 53 rfl rfl
     have q62 := Tropic.Lin.radd _ _ _ _ q61 _ _ (Tropic.spot_intro Mist.kit q35 23 q33 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 10 q18 53 rfl rfl) (Tropic.Op.subRow Mist.kit q18 q33)
     have q63 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q35 25 _ 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 5 q12 53 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q35 17 q26 53 rfl rfl) (Tropic.Op.subRow Mist.kit q26 q12)
     have q64 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q58 _ q60) _ (Tropic.Lin.rzPlus _ _ _ q62 _ q63)
     have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q39 _ q48) _ (Tropic.Lin.rzPlus _ _ _ q56 _ q64)
     have q66 := Tropic.Step.of_zero _ _ false (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
     have q67 := Tropic.Lin.ofGood Mist.kit q35 true q24 false (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 53 11)) q45 q66
     have q68 := Tropic.Lin.plus Mist.kit q35 true q24 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 0)) (Tropic.Pack.spot (Nat.pow 53 1)))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.Pack.spot (Nat.pow 53 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 2))))
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 4)) (Tropic.Pack.spot (Nat.pow 53 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 7)) (Tropic.Pack.spot (Nat.pow 53 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 9)) (Tropic.Pack.spot
       (Nat.pow 53 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 8)) (Tropic.Pack.spot (Nat.pow 53 9))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 53 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 13)) (Tropic.Pack.spot (Nat.pow 53 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 15)) (Tropic.Pack.spot (Nat.pow 53 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 17)) (Tropic.Pack.spot (Nat.pow 53 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 18)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
       (Nat.pow 53 19)) (Tropic.Pack.spot (Nat.pow 53 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 18))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 20))
       (Tropic.Pack.spot (Nat.pow 53 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 22)) (Tropic.Pack.spot (Nat.pow 53 23))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 53 21)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 24)) (Tropic.Pack.spot (Nat.pow 53 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 25)) (Tropic.Pack.spot (Nat.pow 53 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17)))))))) (Tropic.Lin.ofZero _ _ true q24 _ q65) (Tropic.Pack.spot
       (Nat.pow 53 11)) q67
     have q70 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q6
     have q71 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q32)) (Tropic.Op.leSub Mist.kit q6 q32) (hminor u)
     have q76 := fun (q69 : Tropic.Good Mist.kit false false q2) => have q72 := (Tropic.Step.prod_right Mist.kit q25 q2 q28 rfl q69 :); have q73 := (Tropic.Step.prod_left Mist.kit q28 q3 q32 (@Eq.refl ℝ q32) q72 :);
       have q74 := (Mist.Rule.bridge_nn q6 q32 true q71 (Tropic.Step.of_zero Mist.kit q32 true q73) :); (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q70 (hzpos u) q74 :)
     have q81 := fun (q77 : Tropic.Good Mist.kit false false q3) => have q78 := (Tropic.Step.prod_right Mist.kit q28 q3 q32 (@Eq.refl ℝ q32) q77 :); have q79 := (Mist.Rule.bridge_nn q6 q32 true q71
       (Tropic.Step.of_zero Mist.kit q32 true q78) :); (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q70 (hzpos u) q79 :)
     have q82 := Tropic.Step.prod_nz Mist.kit q2 q3 q9 rfl q76 q81
     have q83 := Tropic.Step.of_zero Mist.kit q11 true (Mist.Rule.log_mul _ _ _ rfl q82)
     have q84 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro Mist.kit q35 3 q11 53 rfl rfl) q83
     have q86 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q25 q5)) (Tropic.Op.leSub Mist.kit q25 q5) (chord_le X u x y)
     have q93 := fun (q85 : Tropic.Good Mist.kit false false q5) => have q87 := (Mist.Rule.bridge_nn q25 q5 true q86 (Tropic.Step.of_zero Mist.kit q5 true q85) :); have q88 := (Tropic.Step.sign_zero Mist.kit q25
       (chord_nonneg X u x y) q87 :); have q89 := (Tropic.Step.prod_left Mist.kit q25 q2 q28 rfl q88 :); have q90 := (Tropic.Step.prod_left Mist.kit q28 q3 q32 (@Eq.refl ℝ q32) q89 :); have q91 := (Mist.Rule.bridge_nn q6 q32 true q71
       (Tropic.Step.of_zero Mist.kit q32 true q90) :); (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q70 (hzpos u) q91 :)
     have q94 := Tropic.Step.prod_nz Mist.kit q9 q5 q14 (@Eq.refl ℝ q14) q82 q93
     have q95 := Tropic.Step.of_zero Mist.kit q16 true (Mist.Rule.log_mul _ _ _ rfl q94)
     have q96 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro Mist.kit q35 7 q16 53 rfl rfl) q95
     have q98 := Tropic.Step.inv_good Mist.kit q6 q17 rfl true true
     have q101 := fun (q97 : Tropic.Good Mist.kit false false q17) => have q99 := (Iff.mp q98 (Tropic.Step.of_zero Mist.kit q17 true q97) :); (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q70 (hzpos u) q99 :)
     have q102 := Tropic.Step.prod_nz Mist.kit q14 q17 q20 (Tropic.Op.divRow Mist.kit q14 q6) q94 q101
     have q103 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q14 q6) q102
     have q104 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro Mist.kit q35 13 q22 53 rfl rfl) (Tropic.Step.of_zero Mist.kit q22 true q103)
     have q105 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 7))) q96 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 13))) q104
     have q106 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 3))) q84 _ q105
     have q107 := Tropic.Step.of_zero Mist.kit (log q23) true log_one
     have q108 := Tropic.Lin.ofGood Mist.kit q35 true q24 true (log q23) (Tropic.Pack.spot (Nat.pow 53 16)) q53 q107
     have q113 := fun (q109 : Tropic.Good Mist.kit false false q28) => have q110 := (Tropic.Step.prod_left Mist.kit q28 q3 q32 (@Eq.refl ℝ q32) q109 :); have q111 := (Mist.Rule.bridge_nn q6 q32 true q71
       (Tropic.Step.of_zero Mist.kit q32 true q110) :); (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q70 (hzpos u) q111 :)
     have q114 := Tropic.Step.of_zero Mist.kit q30 false (Mist.Rule.log_mul _ _ _ rfl q113)
     have q115 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro Mist.kit q35 19 q30 53 rfl rfl) q114
     have q116 := Tropic.Lin.plus Mist.kit q35 true q24 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))) q108 (Tropic.Pack.spot (Nat.pow 53 19)) q115
     have q120 := fun (q117 : Tropic.Good Mist.kit false false q32) => have q118 := (Mist.Rule.bridge_nn q6 q32 true q71 (Tropic.Step.of_zero Mist.kit q32 true q117) :);
       (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q70 (hzpos u) q118 :)
     have q121 := Tropic.Step.of_zero Mist.kit q34 false (Mist.Rule.log_mul _ _ _ rfl q120)
     have q122 := Tropic.Lin.ofGood _ _ _ q24 _ _ _ (Tropic.spot_intro Mist.kit q35 22 q34 53 rfl rfl) q121
     have q129 := fun (q123 : Tropic.Good Mist.kit true true q25) => have q124 := (Tropic.Step.sign_zero Mist.kit q25 (chord_nonneg X u x y) q123 :); have q125 := (Tropic.Step.prod_left Mist.kit q25 q2 q28 rfl q124 :);
       have q126 := (Tropic.Step.prod_left Mist.kit q28 q3 q32 (@Eq.refl ℝ q32) q125 :); have q127 := (Mist.Rule.bridge_nn q6 q32 true q71 (Tropic.Step.of_zero Mist.kit q32 true q126) :);
       (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q70 (hzpos u) q127 :)
     have q130 := Tropic.spot_intro Mist.kit q35 25 (Tropic.Op.sub Mist.kit q26 q12) 53 rfl rfl
     have q131 := Tropic.Lin.ofGood _ _ true q24 true _ _ q130 (Mist.Rule.bridge_lr q25 q5 false q86 q129)
     have q132 := Mist.Rule.bridge_lr q6 q32 false q71 (@Iff.mp _ _ q70 (hzpos u))
     have q133 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 24))) (Tropic.Lin.ofGood _ _ true q24 true _ _ q61 q132) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 25))) q131
     have q134 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 53 22)) q122 _ q133
     have q135 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q68 _ q106) _ (Tropic.Lin.plus _ _ _ _ _ q116 _ q134)
     let q137 : ℝ := Tropic.Op.sub Mist.kit q23 q20
     have q142 := @Iff.mp (1 ≤ q2) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q23 q2)) (Tropic.Op.leSub Mist.kit q23 q2) (one_le_size X u x)
     have q144 := fun (q141 : ¬Tropic.Good Mist.kit true false q2) => have q143 := (Mist.Rule.bridge_nn q23 q2 true q142 (Tropic.Step.sign_cover _ _ q141) :); (Tropic.Step.pos_one _ q143 :)
     have q146 := Tropic.Step.prod_sign Mist.kit q25 q2 q28 (@Eq.refl ℝ q28) false false (chord_nonneg X u x y) (Classical.byContradiction q144)
     have q149 := fun (q145 : ¬Tropic.Good Mist.kit true false q3) => have q147 := (Tropic.Step.prod_sign _ _ _ _ rfl false true q146 (Tropic.Step.sign_cover _ _ q145) :);
       (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q70 (hzpos u) (Mist.Rule.bridge_nn q6 q32 true q71 q147) :)
     have q150 := Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Classical.byContradiction q144) (Classical.byContradiction q149)
     have q153 := fun (q151 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.bridge_np q25 q5 true q86 q151 (chord_nonneg X u x y)
     have q154 := Tropic.Step.prod_sign _ _ _ _ rfl false _ q150 (Classical.byContradiction q153)
     have q155 := Tropic.Step.inv_good Mist.kit q6 q17 rfl true false
     have q156 := Iff.mpr q155 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
     have q157 := Tropic.Step.prod_sign _ _ _ q20 (Tropic.Op.divRow Mist.kit q14 q6) false _ q154 q156
     have q159 := fun (q140 : Tropic.Good Mist.kit true true q20) => Tropic.Step.prod_nz Mist.kit q14 q17 q20 (Tropic.Op.divRow Mist.kit q14 q6) q94 q101 (Tropic.Step.sign_zero _ _ q157 q140)
     have q161 := fun (q1 : ¬1 ≤ q7) => have q139 := (fun (q136 : Tropic.Good Mist.kit true true q137) => have q138 := (@Iff.mpr (1 ≤ q7) (Tropic.Good Mist.kit true true q137) (Tropic.Op.leSub Mist.kit q23 q20) q136 :); (q1 q138 :) :);
       (Tropic.Lin.finish Mist.kit q35 true q24 true (Tropic.Pack.spot (Nat.pow 53 15)) (@Tropic.spot_intro _ _ 15 _ 53 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 0)) (Tropic.Pack.spot (Nat.pow 53 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 3)) (Tropic.Pack.spot (Nat.pow 53 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 4))
          (Tropic.Pack.spot (Nat.pow 53 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 7)) (Tropic.Pack.spot
          (Nat.pow 53 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 9)) (Tropic.Pack.spot (Nat.pow 53 10))) (Tropic.Pack.swap (Tropic.Pack.spot
          (Nat.pow 53 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 8)) (Tropic.Pack.spot (Nat.pow 53 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12)))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 13)) (Tropic.Pack.spot (Nat.pow 53 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 12))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 15)) (Tropic.Pack.spot (Nat.pow 53 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.spot (Nat.pow 53 17)) (Tropic.Pack.spot (Nat.pow 53 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 18)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 19))
          (Tropic.Pack.spot (Nat.pow 53 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 18))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 20)) (Tropic.Pack.spot
          (Nat.pow 53 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 22)) (Tropic.Pack.spot (Nat.pow 53 23))) (Tropic.Pack.swap
          (Tropic.Pack.spot (Nat.pow 53 21)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 24)) (Tropic.Pack.spot (Nat.pow 53 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 10))))
          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 25)) (Tropic.Pack.spot (Nat.pow 53 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 17)))))))) (Tropic.Pack.spot (Nat.pow 53 11))) (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 3))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 16))) (Tropic.Pack.spot (Nat.pow 53 19))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 53 22)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 24)))
          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 53 25))))))) q135 0 (@Tropic.checked _ q35 _ 53 rfl rfl) (Mist.Rule.bridge_s q23 q20 false q139 q159) :)
     exact Classical.byContradiction q161)
  have hh : asum f = X.naiveHeight x + X.naiveHeight y + log 2 := by
    unfold naiveHeight
    dsimp only [f]
    rw [asum_sub, asum_add, asum_add, asum_winf, asum_log_v (le_alg K hz), sub_zero]
  rw [← hh]
  refine (exp_le_exp.mpr (neg_le_neg (hf.single_le hfK hn w))).trans ?_
  rw [exp_neg, he]
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := size X w x
   let q3 := size X w y
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q5 := World.loss w 2
   let q6 := DFunLike.coe (World.v w) z
   let q7 := chord X w x y
   let q8 : ℝ := Tropic.Op.add Mist.kit (log q2) (log q3)
   let q9 : ℝ := Tropic.Op.mul Mist.kit q2 q3
   let q10 := log q5
   let q11 : ℝ := Tropic.Op.add Mist.kit (log q9) q10
   let q12 : ℝ := Tropic.Op.mul Mist.kit q9 q5
   let q13 := log q12
   let q14 : ℝ := Tropic.Op.sub Mist.kit q11 q13
   let q15 : ℝ := Tropic.Op.inv Mist.kit q6
   let q16 := log q6
   let q17 : ℝ := Tropic.Op.div Mist.kit q12 q6
   let q18 : ℝ := Tropic.Op.inv Mist.kit q17
   let q19 := log q18
   let q20 := log q7
   let q21 : ℝ := Tropic.Op.sub Mist.kit q19 q20
   let q22 : ℝ := Tropic.Op.add Mist.kit q20 (log q2)
   let q23 : ℝ := Tropic.Op.mul Mist.kit q7 q2
   let q24 := log q23
   let q25 : ℝ := Tropic.Op.sub Mist.kit q22 q24
   let q26 : ℝ := Tropic.Op.mul Mist.kit q23 q3
   let q27 := log q26
   let q28 : ℝ := Tropic.Step.one Mist.kit
   let q29 : (Tropic.Basis Mist.kit) := { base := 9615092967, env := Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log q2) fun h => log q3)
                                            (Tropic.fork Mist.kit 2 (fun h => q8) fun h => Tropic.Op.sub Mist.kit q8 (log q9))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => log q9) fun h => q10) (Tropic.fork Mist.kit 6
                                            (fun h => q11) fun h => q14))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => q13) fun h => log q15) (Tropic.fork Mist.kit 10 (fun h => q16) fun h =>
                                            Tropic.Step.zero Mist.kit)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit q13 (log q15)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q13 (log q15))
                                            (log q17)) (Tropic.fork Mist.kit 14 (fun h => log q17) (Tropic.fork Mist.kit 15 (fun h => q19) fun h => q21))))) (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 18
     (Tropic.fork Mist.kit 17 (fun h => q20) fun h => q22) (Tropic.fork Mist.kit 19 (fun h => q25) fun h => q24)) (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.add Mist.kit q24 (log q3)) fun h =>
     Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (log q3)) q27) (Tropic.fork Mist.kit 23 (fun h => q27) (Tropic.fork Mist.kit 24 (fun h => Tropic.Op.sub Mist.kit q16 q27) fun h => Mist.Rule.scale 100000 (log (Mist.Rule.nat 2))))))
     (Tropic.fork Mist.kit 29 (Tropic.fork Mist.kit 27 (Tropic.fork Mist.kit 26 (fun h => log (Mist.Rule.nat 2)) fun h => Mist.Rule.scale 69314 q28) (Tropic.fork Mist.kit 28 (fun h => q28) fun h => Tropic.Op.sub Mist.kit
     (Mist.Rule.scale 100000 (log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q28))) (Tropic.fork Mist.kit 31 (Tropic.fork Mist.kit 30 (fun h => Mist.Rule.scale 69315 q28) fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (log
     (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q28)) (Tropic.fork Mist.kit 32 (fun h => Tropic.Op.sub Mist.kit q10 (log (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 33 (fun h => Tropic.Op.sub Mist.kit q10 (log q28)) fun h => log q28))))) }
   have q30 := Tropic.spot_intro Mist.kit q29 0 (log q2) 9615092967 rfl rfl
   have q31 := Tropic.spot_intro Mist.kit q29 1 (log q3) 9615092967 rfl rfl
   have q32 := Tropic.spot_intro Mist.kit q29 2 q8 9615092967 rfl rfl
   have q33 := Tropic.Lin.radd _ _ _ _ q30 _ _ q31 _ _ q32 (@Eq.refl ℝ q8)
   have q34 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q33) 100000
   have q35 := Tropic.spot_intro Mist.kit q29 3 (Tropic.Op.sub Mist.kit q8 (log q9)) 9615092967 rfl rfl
   have q36 := Tropic.spot_intro Mist.kit q29 4 (log q9) 9615092967 rfl rfl
   have q37 := Tropic.Lin.radd _ _ _ _ q35 _ _ q36 _ _ q32 (Tropic.Op.subRow Mist.kit q8 (log q9))
   have q38 := Tropic.Lin.rzPlus _ _ _ q34 _ (Tropic.Lin.rzTimes _ _ _ q37 100000)
   have q39 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q29 _ (@Tropic.Lin.radd _ q29 _ _ q36 q10 _ (@Tropic.spot_intro _ q29 5 q10 9615092967 rfl rfl) q11 _ (@Tropic.spot_intro _ q29 6 q11 9615092967 rfl rfl) rfl)) 100000
   have q40 := Tropic.spot_intro Mist.kit q29 7 q14 9615092967 rfl rfl
   have q41 := Tropic.spot_intro Mist.kit q29 8 q13 9615092967 rfl rfl
   have q42 := Tropic.spot_intro Mist.kit q29 6 q11 9615092967 rfl rfl
   have q43 := Tropic.Lin.radd Mist.kit q29 q14 (Tropic.Pack.spot (Nat.pow 9615092967 7)) q40 q13 (Tropic.Pack.spot (Nat.pow 9615092967 8)) q41 q11 (Tropic.Pack.spot (Nat.pow 9615092967 6)) q42 (Tropic.Op.subRow Mist.kit q11 q13)
   have q44 := Tropic.Lin.rzTimes Mist.kit q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 7)) (Tropic.Pack.spot (Nat.pow 9615092967 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 6)))) q43 100000
   have q45 := Tropic.spot_intro Mist.kit q29 9 (log q15) 9615092967 rfl rfl
   have q46 := Tropic.spot_intro Mist.kit q29 10 q16 9615092967 rfl rfl
   have q47 := Tropic.spot_intro Mist.kit q29 11 (Tropic.Step.zero Mist.kit) 9615092967 rfl rfl
   have q48 := Tropic.Lin.radd _ _ _ _ q45 _ _ q46 _ _ q47 (Mist.Rule.log_inv q6)
   have q49 := Tropic.Lin.rzPlus _ _ _ q44 _ (Tropic.Lin.rzTimes _ _ _ q48 100000)
   have q50 := Tropic.Lin.rzPlus _ _ _ q38 _ (Tropic.Lin.rzPlus _ _ _ q39 _ q49)
   have q51 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q29 _ (@Tropic.Lin.radd _ q29 q13 _ q41 _ _ q45 _ _ (@Tropic.spot_intro _ q29 12 _ 9615092967 rfl rfl) rfl)) 100000
   have q52 := Tropic.Lin.rzPlus _ _ _ q51 _ (@Tropic.Lin.rzTimes _ q29 _ (@Tropic.Lin.radd _ q29 _ _ (@Tropic.spot_intro _ q29 13 _ 9615092967 rfl rfl) _ _ (@Tropic.spot_intro _ q29 14 _ 9615092967 rfl rfl) _ _
     (@Tropic.spot_intro _ q29 12 _ 9615092967 rfl rfl) (@Tropic.Op.subRow _ _ _)) 100000)
   have q53 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q29 _ (@Tropic.Lin.radd _ q29 q19 _ (@Tropic.spot_intro _ q29 15 q19 9615092967 rfl rfl) _ _ (@Tropic.spot_intro _ q29 14 _ 9615092967 rfl rfl) _ _ q47
     (@Mist.Rule.log_inv q17))) 100000
   have q54 := Tropic.spot_intro Mist.kit q29 16 q21 9615092967 rfl rfl
   have q55 := Tropic.spot_intro Mist.kit q29 17 q20 9615092967 rfl rfl
   have q56 := Tropic.spot_intro Mist.kit q29 15 q19 9615092967 rfl rfl
   have q57 := Tropic.Lin.radd Mist.kit q29 q21 (Tropic.Pack.spot (Nat.pow 9615092967 16)) q54 q20 (Tropic.Pack.spot (Nat.pow 9615092967 17)) q55 q19 (Tropic.Pack.spot (Nat.pow 9615092967 15)) q56 (Tropic.Op.subRow Mist.kit q19 q20)
   have q58 := Tropic.Lin.rzNeg Mist.kit q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 16)) (Tropic.Pack.spot (Nat.pow 9615092967 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 15)))) q57
   have q59 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q58 100000) _ (@Tropic.Lin.rzTimes _ q29 _ (@Tropic.Lin.radd _ q29 q20 _ q55 _ _ q30 q22 _ (@Tropic.spot_intro _ q29 18 q22 9615092967 rfl rfl) rfl) 100000)
   have q60 := Tropic.Lin.rzPlus _ _ _ q52 _ (Tropic.Lin.rzPlus _ _ _ q53 _ q59)
   have q61 := Tropic.spot_intro Mist.kit q29 19 q25 9615092967 rfl rfl
   have q62 := Tropic.spot_intro Mist.kit q29 20 q24 9615092967 rfl rfl
   have q63 := Tropic.spot_intro Mist.kit q29 18 q22 9615092967 rfl rfl
   have q64 := Tropic.Lin.radd Mist.kit q29 q25 (Tropic.Pack.spot (Nat.pow 9615092967 19)) q61 q24 (Tropic.Pack.spot (Nat.pow 9615092967 20)) q62 q22 (Tropic.Pack.spot (Nat.pow 9615092967 18)) q63 (Tropic.Op.subRow Mist.kit q22 q24)
   have q65 := Tropic.Lin.rzNeg Mist.kit q29 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 19)) (Tropic.Pack.spot (Nat.pow 9615092967 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 18)))) q64
   have q66 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q65 100000) _ (@Tropic.Lin.rzTimes _ q29 _ (@Tropic.Lin.radd _ q29 q24 _ q62 _ _ q31 _ _ (@Tropic.spot_intro _ q29 21 _ 9615092967 rfl rfl) rfl) 100000)
   have q67 := Tropic.spot_intro Mist.kit q29 23 q27 9615092967 rfl rfl
   have q68 := Tropic.spot_intro Mist.kit q29 22 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (log q3)) q27) 9615092967 rfl rfl
   have q69 := Tropic.spot_intro Mist.kit q29 21 (Tropic.Op.add Mist.kit q24 (log q3)) 9615092967 rfl rfl
   have q70 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q24 (log q3)) q27
   have q71 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q68 _ _ q67 _ _ q69 q70)
   have q72 := Tropic.spot_intro Mist.kit q29 24 (Tropic.Op.sub Mist.kit q16 q27) 9615092967 rfl rfl
   have q73 := Tropic.Lin.radd _ _ _ _ q72 _ _ q67 _ _ q46 (Tropic.Op.subRow Mist.kit q16 q27)
   have q74 := Tropic.spot_intro Mist.kit q29 25 (Mist.Rule.scale 100000 (log (Mist.Rule.nat 2))) 9615092967 rfl rfl
   have q75 := Tropic.spot_intro Mist.kit q29 26 (log (Mist.Rule.nat 2)) 9615092967 rfl rfl
   have q76 := Mist.Rule.scale_row (log (Mist.Rule.nat 2)) 100000
   have q77 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.rscale _ _ _ _ q74 _ _ q75 _ _ q76)
   have q78 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q73 100000) _ q77
   have q79 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q71 100000) _ q78
   have q80 := Tropic.spot_intro Mist.kit q29 27 (Mist.Rule.scale 69314 q28) 9615092967 rfl rfl
   have q81 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q28)
   have q82 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q29 29 _ 9615092967 rfl rfl) _ _ q80 _ _ q74 q81
   have q83 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q82) 69315
   have q84 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q29 _ (@Tropic.Lin.rscale _ q29 _ _ (@Tropic.spot_intro _ q29 27 _ 9615092967 rfl rfl) q28 _ (@Tropic.spot_intro _ q29 28 q28 9615092967 rfl rfl) 1 69314
     (@Mist.Rule.scale_row q28 69314)) 69315) _ q83
   have q85 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q29 _ (@Tropic.Lin.rscale _ q29 _ _ (@Tropic.spot_intro _ q29 30 _ 9615092967 rfl rfl) q28 _ (@Tropic.spot_intro _ q29 28 q28 9615092967 rfl rfl) 1 69315
     (@Mist.Rule.scale_row q28 69315))) 69314
   have q86 := Tropic.spot_intro Mist.kit q29 5 q10 9615092967 rfl rfl
   have q87 := Tropic.Op.subRow Mist.kit q10 (log (Mist.Rule.nat 2))
   have q88 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q29 32 _ 9615092967 rfl rfl) _ _ q75 _ _ q86 q87
   have q89 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q88) 100000
   have q90 := Tropic.spot_intro Mist.kit q29 30 (Mist.Rule.scale 69315 q28) 9615092967 rfl rfl
   have q91 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q28)
   have q92 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q29 31 _ 9615092967 rfl rfl) _ _ q90 _ _ q74 q91
   have q93 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzTimes _ _ _ q92 69314) _ q89
   have q94 := Tropic.Lin.rzPlus _ _ _ q84 _ (Tropic.Lin.rzPlus _ _ _ q85 _ q93)
   have q95 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q66 _ q79) _ q94
   have q96 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q50 _ q60) _ q95
   have q98 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q6
   have q99 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q26)) (Tropic.Op.leSub Mist.kit q6 q26) (hminor w)
   have q104 := fun (q97 : Tropic.Good Mist.kit false false q2) => have q100 := (Tropic.Step.prod_right Mist.kit q7 q2 q23 rfl q97 :); have q101 := (Tropic.Step.prod_left Mist.kit q23 q3 q26 (@Eq.refl ℝ q26) q100 :);
     have q102 := (Mist.Rule.bridge_nn q6 q26 true q99 (Tropic.Step.of_zero Mist.kit q26 true q101) :); (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q98 (hzpos w) q102 :)
   have q109 := fun (q105 : Tropic.Good Mist.kit false false q3) => have q106 := (Tropic.Step.prod_right Mist.kit q23 q3 q26 (@Eq.refl ℝ q26) q105 :); have q107 := (Mist.Rule.bridge_nn q6 q26 true q99
     (Tropic.Step.of_zero Mist.kit q26 true q106) :); (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q98 (hzpos w) q107 :)
   have q110 := Tropic.Step.prod_nz Mist.kit q2 q3 q9 rfl q104 q109
   have q111 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q8 (log q9)) true (Mist.Rule.log_mul _ _ _ rfl q110)
   have q112 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 3))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q35 q111) 100000
   have q113 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q96) _ q112
   have q115 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 q5)) (Tropic.Op.leSub Mist.kit q7 q5) (chord_le X w x y)
   have q122 := fun (q114 : Tropic.Good Mist.kit false false q5) => have q116 := (Mist.Rule.bridge_nn q7 q5 true q115 (Tropic.Step.of_zero Mist.kit q5 true q114) :); have q117 := (Tropic.Step.sign_zero Mist.kit q7
     (chord_nonneg X w x y) q116 :); have q118 := (Tropic.Step.prod_left Mist.kit q7 q2 q23 rfl q117 :); have q119 := (Tropic.Step.prod_left Mist.kit q23 q3 q26 (@Eq.refl ℝ q26) q118 :); have q120 := (Mist.Rule.bridge_nn q6 q26 true q99
     (Tropic.Step.of_zero Mist.kit q26 true q119) :); (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q98 (hzpos w) q120 :)
   have q123 := Tropic.Step.prod_nz Mist.kit q9 q5 q12 (@Eq.refl ℝ q12) q110 q122
   have q124 := Tropic.Step.of_zero Mist.kit q14 true (Mist.Rule.log_mul _ _ _ rfl q123)
   have q125 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 7))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q40 q124) 100000
   have q127 := Tropic.Step.inv_good Mist.kit q6 q15 rfl true true
   have q130 := fun (q126 : Tropic.Good Mist.kit false false q15) => have q128 := (Iff.mp q127 (Tropic.Step.of_zero Mist.kit q15 true q126) :); (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q98 (hzpos w) q128 :)
   have q131 := Tropic.Step.prod_nz Mist.kit q12 q15 q17 (Tropic.Op.divRow Mist.kit q12 q6) q123 q130
   have q132 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q12 q6) q131
   have q133 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q13 (log q15)) (log q17)) true q132
   have q134 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro _ q29 13 _ 9615092967 rfl rfl) q133
   have q135 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 13))) q134 100000
   have q140 := fun (q136 : Tropic.Good Mist.kit false false q23) => have q137 := (Tropic.Step.prod_left Mist.kit q23 q3 q26 (@Eq.refl ℝ q26) q136 :); have q138 := (Mist.Rule.bridge_nn q6 q26 true q99
     (Tropic.Step.of_zero Mist.kit q26 true q137) :); (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q98 (hzpos w) q138 :)
   have q141 := Tropic.Step.of_zero Mist.kit q25 false (Mist.Rule.log_mul _ _ _ rfl q140)
   have q142 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9615092967 19)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q61 q141) 100000
   have q143 := Tropic.Lin.plus _ _ _ _ _ q125 _ (Tropic.Lin.plus _ _ _ _ _ q135 _ q142)
   have q147 := fun (q144 : Tropic.Good Mist.kit false false q26) => have q145 := (Mist.Rule.bridge_nn q6 q26 true q99 (Tropic.Step.of_zero Mist.kit q26 true q144) :);
     (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q98 (hzpos w) q145 :)
   have q148 := Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q24 (log q3)) q27) false (Mist.Rule.log_mul _ _ _ rfl q147)
   have q149 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9615092967 22)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q68 q148) 100000
   have q150 := Mist.Rule.bridge_lr q6 q26 false q99 (@Iff.mp _ _ q98 (hzpos w))
   have q151 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 24))) (Tropic.Lin.ofGood _ _ true q21 true _ _ q72 q150) 100000
   have q154 := fun (q152 : ¬Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q28))) => Mist.Rule.log_two_lower (@Tropic.Step.sign_cover _ _ q152)
   have q155 := Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro _ q29 29 _ 9615092967 rfl rfl) (Classical.byContradiction q154)
   have q156 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9615092967 29)) q155 69315
   have q157 := Tropic.Lin.ofGood _ _ true q21 true _ _ (@Tropic.spot_intro _ q29 31 _ 9615092967 rfl rfl) (@Tropic.Step.sign_cover _ _ Mist.Rule.log_two_upper)
   have q158 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 31))) q157 69314
   have q160 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q33) _ (@Tropic.Lin.rzPlus _ q29 _ q37 _ (@Tropic.Lin.rzNeg _ q29 _ (@Tropic.Lin.radd _ q29 _ _ q36 q10 _ q86 q11 _ q42 rfl)))
   have q161 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q29 _ (@Tropic.Lin.radd _ q29 q13 _ q41 _ _ q45 _ _ (@Tropic.spot_intro _ q29 12 _ 9615092967 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q29 _ _
     (@Tropic.spot_intro _ q29 13 _ 9615092967 rfl rfl) _ _ (@Tropic.spot_intro _ q29 14 _ 9615092967 rfl rfl) _ _ (@Tropic.spot_intro _ q29 12 _ 9615092967 rfl rfl) (@Tropic.Op.subRow _ _ _))
   have q162 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q29 _ q43 _ q48) _ q161
   have q163 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q29 _ (@Tropic.Lin.radd _ q29 q19 _ q56 _ _ (@Tropic.spot_intro _ q29 14 _ 9615092967 rfl rfl) _ _ q47 (@Mist.Rule.log_inv q17))) _ q58
   have q164 := Tropic.Lin.rzPlus _ _ _ q163 _ (@Tropic.Lin.rzPlus _ q29 _ (@Tropic.Lin.radd _ q29 q20 _ q55 _ _ q30 q22 _ q63 rfl) _ q65)
   have q165 := Tropic.spot_intro Mist.kit q29 34 (log q28) 9615092967 rfl rfl
   have q166 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q29 33 _ 9615092967 rfl rfl) _ _ q165 _ _ q86 (Tropic.Op.subRow Mist.kit q10 (log q28))
   have q167 := Tropic.Lin.rzPlus _ _ _ q73 _ (Tropic.Lin.rzNeg _ _ _ q166)
   have q168 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q29 _ (@Tropic.Lin.radd _ q29 q24 _ q62 _ _ q31 _ _ q69 rfl) _ q71) _ q167
   have q169 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q160 _ q162) _ (Tropic.Lin.rzPlus _ _ _ q164 _ q168)
   have q170 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q21 _ q169) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 3))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q35 q111)
   have q171 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 7))) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q40 q124) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 13))) q134
   have q172 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9615092967 19)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q61 q141) (Tropic.Pack.spot (Nat.pow 9615092967 22)) (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q68 q148)
   have q173 := Tropic.Step.of_zero Mist.kit (log q28) false log_one
   let q182 : ℝ := Tropic.Op.sub Mist.kit q18 q7
   have q191 := fun (q185 : Tropic.Good Mist.kit true true q7) => have q186 := (Tropic.Step.sign_zero Mist.kit q7 (chord_nonneg X w x y) q185 :); have q187 := (Tropic.Step.prod_left Mist.kit q7 q2 q23 rfl q186 :);
     have q188 := (Tropic.Step.prod_left Mist.kit q23 q3 q26 (@Eq.refl ℝ q26) q187 :); have q189 := (Mist.Rule.bridge_nn q6 q26 true q99 (Tropic.Step.of_zero Mist.kit q26 true q188) :);
     (@Iff.mp (0 < q6) (¬Tropic.Good Mist.kit true true q6) q98 (hzpos w) q189 :)
   have q202 := fun (q1 : ¬(q2 * q3 * q5 / q6)⁻¹ ≤ q7) => have q184 := (fun (q181 : Tropic.Good Mist.kit true true q182) => have q183 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q182) (Tropic.Op.leSub Mist.kit q18 q7) q181 :);
     (q1 q183 :) :); have q193 := (fun (q159 : ¬(q5 = 2 ∧ ¬Mist.Ultra (World.v w))) => have q174 := (And.left (@Tropic.Op.orElim _ _ (@World.loss_cases w _) q159) :); have q175 := (@Iff.mp (q5 = 1) (Tropic.Good Mist.kit false false
     (Tropic.Op.sub Mist.kit q5 q28)) (Tropic.Op.eqSub Mist.kit q5 q28) q174 :); have q176 := (Mist.Rule.bridge_l q5 q28 false (Tropic.Step.of_zero _ _ false q175) (Tropic.Step.pos_one Mist.kit) :);
     have q177 := (Tropic.Lin.ofGood _ _ true q21 false _ _ (@Tropic.spot_intro _ q29 33 _ 9615092967 rfl rfl) q176 :); have q178 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9615092967 34))
     (Tropic.Lin.ofGood _ _ _ q21 _ _ _ q165 q173) (Tropic.Pack.spot (Nat.pow 9615092967 33)) q177 :); have q179 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 24)))
     (Tropic.Lin.ofGood _ _ true q21 true _ _ q72 q150) _ q178 :); have q180 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q170 _ q171) _ (Tropic.Lin.plus _ _ _ _ _ q172 _ q179) :); (Tropic.Lin.finish Mist.kit q29 true q21 true
     (Tropic.Pack.spot (Nat.pow 9615092967 16)) q54 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 9615092967 0)) (Tropic.Pack.spot (Nat.pow 9615092967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 3))
     (Tropic.Pack.spot (Nat.pow 9615092967 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 4)) (Tropic.Pack.spot
     (Nat.pow 9615092967 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 7)) (Tropic.Pack.spot
     (Nat.pow 9615092967 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 9)) (Tropic.Pack.spot (Nat.pow 9615092967 10))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9615092967 11))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 8)) (Tropic.Pack.spot (Nat.pow 9615092967 9))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9615092967 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 13)) (Tropic.Pack.spot (Nat.pow 9615092967 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 12)))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 15)) (Tropic.Pack.spot (Nat.pow 9615092967 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 9615092967 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 16)) (Tropic.Pack.spot (Nat.pow 9615092967 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 15))))))
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 17)) (Tropic.Pack.spot (Nat.pow 9615092967 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 18)))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 19)) (Tropic.Pack.spot (Nat.pow 9615092967 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 18))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 20)) (Tropic.Pack.spot (Nat.pow 9615092967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 21)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 22)) (Tropic.Pack.spot (Nat.pow 9615092967 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 21)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 9615092967 24)) (Tropic.Pack.spot (Nat.pow 9615092967 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 9615092967 33)) (Tropic.Pack.spot (Nat.pow 9615092967 34))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 5))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 3)))) (Tropic.Pack.plus (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 9615092967 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 13))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 19)) (Tropic.Pack.spot (Nat.pow 9615092967 22)))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 24))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 34)) (Tropic.Pack.spot (Nat.pow 9615092967 33)))))) q180 0
     (@Tropic.checked _ q29 _ 9615092967 rfl rfl) (Mist.Rule.bridge_s q18 q7 false q184 q191) :) :); have q194 := (@Iff.mp (q5 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q5 (Mist.Rule.nat 2)))
     (Tropic.Op.eqSub Mist.kit q5 (Mist.Rule.nat 2)) (And.left (Classical.byContradiction q193)) :); have q195 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q10 (log (Mist.Rule.nat 2))) false (Mist.Rule.bridge_eq _ _ q194) :);
     have q196 := (Tropic.Lin.ofGood _ _ _ q21 _ _ _ (@Tropic.spot_intro _ q29 32 _ 9615092967 rfl rfl) q195 :); have q197 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9615092967 32)) q196 100000 :);
     have q198 := (Tropic.Lin.plus _ _ _ _ _ q156 _ (Tropic.Lin.plus _ _ _ _ _ q158 _ q197) :); have q199 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q149 _ q151) _ q198 :); have q200 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.plus _ _ _ _ _ q113 _ q143) _ q199 :); (Tropic.Lin.finish Mist.kit q29 true q21 true (Tropic.Pack.spot (Nat.pow 9615092967 16)) (@Tropic.spot_intro _ _ 16 _ 9615092967 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 9615092967 0)) (Tropic.Pack.spot (Nat.pow 9615092967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 2))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 3)) (Tropic.Pack.spot (Nat.pow 9615092967 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 2)))) 100000))
                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 4)) (Tropic.Pack.spot (Nat.pow 9615092967 5)))
                                                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 6))))) 100000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 9615092967 7)) (Tropic.Pack.spot (Nat.pow 9615092967 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 6)))) 100000) (Tropic.Pack.times (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 9)) (Tropic.Pack.spot (Nat.pow 9615092967 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 11)))) 100000))))
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 8)) (Tropic.Pack.spot
                                                           (Nat.pow 9615092967 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 12))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 9615092967 13)) (Tropic.Pack.spot (Nat.pow 9615092967 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 12)))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 15)) (Tropic.Pack.spot (Nat.pow 9615092967 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 9615092967 11))))) 100000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 16))
                                                           (Tropic.Pack.spot (Nat.pow 9615092967 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 15))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus
                                                           (Tropic.Pack.spot (Nat.pow 9615092967 17)) (Tropic.Pack.spot (Nat.pow 9615092967 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 18)))) 100000))))) (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 19)) (Tropic.Pack.spot
                                                           (Nat.pow 9615092967 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 18))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                           (Nat.pow 9615092967 20)) (Tropic.Pack.spot (Nat.pow 9615092967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 21)))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times
                                                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 22)) (Tropic.Pack.spot (Nat.pow 9615092967 23))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 9615092967 21))))) 100000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 24)) (Tropic.Pack.spot
                                                           (Nat.pow 9615092967 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 10)))) 100000) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                           (Nat.pow 9615092967 25)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9615092967 26)) 100000))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                                           (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9615092967 27)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9615092967 28)) 69314))) 69315)
                                                           (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 29)) (Tropic.Pack.spot (Nat.pow 9615092967 27))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 9615092967 25))))) 69315)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                           (Nat.pow 9615092967 30)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9615092967 28)) 69315)))) 69314) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus
                                                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 31)) (Tropic.Pack.spot (Nat.pow 9615092967 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 25)))) 69314)
                                                           (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9615092967 32)) (Tropic.Pack.spot (Nat.pow 9615092967 26))) (Tropic.Pack.swap
                                                           (Tropic.Pack.spot (Nat.pow 9615092967 5))))) 100000)))))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 3))) 100000)) (Tropic.Pack.plus
                                                           (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 7))) 100000) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot
                                                           (Nat.pow 9615092967 13))) 100000) (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9615092967 19)) 100000)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                           (Nat.pow 9615092967 22)) 100000) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 24))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                           (Nat.pow 9615092967 29)) 69315) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9615092967 31))) 69314) (Tropic.Pack.times (Tropic.Pack.spot
                                                           (Nat.pow 9615092967 32)) 100000))))) q200 99999 (@Tropic.checked _ q29 _ 9615092967 rfl rfl) (Mist.Rule.bridge_s q18 q7 false q184 q191) :)
   exact Classical.byContradiction q202)

lemma northcott_naive (K : Amb) [NumberField K] (B : ℝ) :
    {x | X.Rat K x ∧ X.naiveHeight x ≤ B}.Finite := by
  let s := {x | X.Rat K x ∧ X.naiveHeight x ≤ B}
  have hb : TotallyBounded (X.coord '' s) := by
    refine (isCompact_closedBall 0 (exp (finrank ℚ K * B))).totallyBounded.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, ← World.sup_one_eq_norm]
    exact (X.size_le_exp hx.1 _).trans
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 (by positivity)))
  let r := exp (-(finrank ℚ K * (B + B + log 2)))
  have hr : 0 < r := exp_pos _
  obtain ⟨t, hts, ht, h⟩ := Metric.finite_approx_of_totallyBounded hb (r/2) (by positivity)
  refine Set.Finite.of_finite_image (ht.subset ?_) X.coord_injective.injOn
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨_, hyt, hd⟩ := Set.mem_iUnion₂.mp (h ⟨x, hx, rfl⟩)
  obtain ⟨y, hy, rfl⟩ := hts hyt
  rcases eq_or_ne x y with rfl | hne
  · exact hyt
  exfalso
  have hlow : r ≤ X.chord (.inf 1) x y := by
    refine le_trans ?_ (X.chord_separation hx.1 hy.1 hne _)
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
      (by linarith [hx.2, hy.2]) (by positivity)))
  rw [Metric.mem_ball, dist_eq_norm, ← World.sup_one_eq_norm] at hd
  have hu := X.chord_le_sub (.inf 1) x y 1 1
  rw [one_smul, one_smul] at hu
  (set_option backward.isDefEq.respectTransparency false in
   let q2 : ℝ := Tropic.Op.inv Mist.kit (Mist.Rule.nat 2)
   have q3 := @IsScalarTower.rat ℚ ℂ Rat.instDivisionRing.toRing Complex.addCommGroup ((NormedAlgebra.toNormedSpace ℂ).toModule) Semiring.toModule ((NormedAlgebra.toNormedSpace ℂ).toModule)
   let q4 := exp (Tropic.Op.neg Mist.kit (Tropic.Op.mul Mist.kit (@Nat.cast Real instNatCast (@finrank _root_.Rat (↥K) Rat.semiring (@Semiring.toAddCommMonoid (↥K) (@DivisionSemiring.toSemiring (↥K) (@Semifield.toDivisionSemiring (↥K)
     (@Field.toSemifield (↥K) (@IntermediateField.toField _root_.Rat Complex Rat.instField Complex.instField (@DivisionRing.toRatAlgebra Complex (@Field.toDivisionRing Complex Complex.instField) Complex.instCharZero) K)))))
     (@IntermediateField.module' _root_.Rat Complex Rat.instField Complex.instField (@DivisionRing.toRatAlgebra Complex (@Field.toDivisionRing Complex Complex.instField) Complex.instCharZero) K _root_.Rat Rat.semiring
     (@instSMulOfMul _root_.Rat Rat.instMul) (@NormedSpace.toModule _root_.Rat Complex Rat.instNormedField (@NonUnitalSeminormedRing.toSeminormedAddCommGroup Complex (@NonUnitalSeminormedCommRing.toNonUnitalSeminormedRing Complex
     (@SeminormedCommRing.toNonUnitalSeminormedCommRing Complex (@NormedCommRing.toSeminormedCommRing Complex (@CommCStarAlgebra.toNormedCommRing Complex instCommCStarAlgebraComplex)))))
     (@NormedAlgebra.toNormedSpace _root_.Rat Complex Rat.instNormedField (@SeminormedCommRing.toSeminormedRing Complex (@NormedCommRing.toSeminormedCommRing Complex (@CommCStarAlgebra.toNormedCommRing Complex instCommCStarAlgebraComplex)))
     (@normedAlgebraRat Complex (@NormedField.toNormedDivisionRing Complex Complex.instNormedField) Complex.instCharZero (@RCLike.toNormedAlgebra Complex Complex.instRCLike)))) q3))) (Tropic.Op.add Mist.kit (Tropic.Op.add Mist.kit B B) (log
     (Mist.Rule.nat (nat_lit 2))))))
   let q5 := log q4
   let q6 : ℝ := Tropic.Op.add Mist.kit q5 (log q2)
   let q7 : ℝ := Tropic.Op.div Mist.kit q4 (Mist.Rule.nat 2)
   let q8 := log q7
   let q9 : ℝ := Tropic.Op.sub Mist.kit q6 q8
   let q10 := World.sup (World.inf 1) (X.coord x - X.coord y)
   let q11 := log q10
   let q12 : ℝ := Tropic.Op.sub Mist.kit q8 q11
   let q13 := chord X (World.inf 1) x y
   let q14 := log q13
   let q15 := World.sup (World.inf 1) (X.coord x)
   let q16 : ℝ := Tropic.Op.mul Mist.kit q13 q15
   let q17 := log q16
   let q18 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q14 (log q15)) q17
   have q19 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q20 : ℝ := Tropic.Op.add Mist.kit (log (World.loss (World.inf 1) 2)) q11
   let q21 : ℝ := Tropic.Op.mul Mist.kit (World.loss (World.inf 1) 2) q10
   let q22 := log q21
   let q23 : ℝ := Tropic.Op.sub Mist.kit q20 q22
   let q24 := size X (World.inf 1) x
   let q25 := log q24
   let q26 : ℝ := Tropic.Step.one Mist.kit
   let q27 : (Tropic.Basis Mist.kit) := { base := 47, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => log q2) fun h => log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h =>
                                            Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => q5) fun h => q6))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => q9) (Tropic.fork Mist.kit 6 (fun h => q8) fun h => q12))
                                            (Tropic.fork Mist.kit 8 (fun h => q11) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit q5 q14) fun h => q14)))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 11
     (fun h => log q15) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit q14 (log q15)) fun h => q18)) (Tropic.fork Mist.kit 14 (fun h => q17) (Tropic.fork Mist.kit 15 (fun h => log (World.loss (World.inf 1) 2)) fun h => q20)))
     (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 17 (fun h => q23) (Tropic.fork Mist.kit 18 (fun h => q22) fun h => Tropic.Op.sub Mist.kit q17 q22)) (Tropic.fork Mist.kit 20 (fun h => q25) (Tropic.fork Mist.kit 21 (fun h =>
     Tropic.Op.sub Mist.kit (log q26) q25) fun h => log q26)))) }
   have q28 := Tropic.spot_intro Mist.kit q27 0 (log q2) 47 rfl rfl
   have q29 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q27 3 q5 47 rfl rfl) _ _ q28 _ _ (Tropic.spot_intro Mist.kit q27 4 q6 47 rfl rfl) (@Eq.refl ℝ q6)
   have q30 := Tropic.Lin.radd Mist.kit q27 q9 (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.spot_intro Mist.kit q27 5 q9 47 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 47 6)) (Tropic.spot_intro Mist.kit q27 6 q8 47 rfl rfl) q6 (Tropic.Pack.spot
     (Nat.pow 47 4)) (Tropic.spot_intro Mist.kit q27 4 q6 47 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
   have q31 := Tropic.Lin.rzNeg Mist.kit q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Pack.spot (Nat.pow 47 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4)))) q30
   have q32 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ _ 2 _ 47 rfl rfl)
     (@Mist.Rule.log_inv _))) _ (Tropic.Lin.rzPlus _ _ _ q29 _ q31)
   have q33 := Tropic.spot_intro Mist.kit q27 9 (Tropic.Op.sub Mist.kit q5 q14) 47 rfl rfl
   have q34 := Tropic.Lin.radd _ _ _ _ q33 _ _ (Tropic.spot_intro Mist.kit q27 10 q14 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 3 q5 47 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q14)
   have q35 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q27 q14 _ (Tropic.spot_intro Mist.kit q27 10 q14 47 rfl rfl) _ _ (@Tropic.spot_intro _ q27 11 _ 47 rfl rfl) _ _ (@Tropic.spot_intro _ q27 12 _ 47 rfl rfl) rfl)
   have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q27 7 q12 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 8 q11 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 6 q8 47 rfl rfl) (Tropic.Op.subRow Mist.kit q8 q11)
   have q37 := Tropic.Lin.rzNeg Mist.kit q27 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Pack.spot (Nat.pow 47 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6)))) q36
   have q38 := Tropic.Lin.rzPlus _ _ _ q37 _ (Tropic.Lin.rzPlus _ _ _ q34 _ q35)
   have q39 := Tropic.spot_intro Mist.kit q27 15 (log (World.loss (World.inf 1) 2)) 47 rfl rfl
   have q40 := Tropic.Lin.radd _ _ _ _ q39 _ _ (Tropic.spot_intro Mist.kit q27 8 q11 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 16 q20 47 rfl rfl) (@Eq.refl ℝ q20)
   have q41 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q27 17 q23 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 18 q22 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 16 q20 47 rfl rfl) (Tropic.Op.subRow Mist.kit q20 q22)
   have q42 := Tropic.Lin.rzPlus _ _ _ q40 _ (Tropic.Lin.rzNeg _ _ _ q41)
   have q43 := Tropic.spot_intro Mist.kit q27 12 (Tropic.Op.add Mist.kit q14 (log q15)) 47 rfl rfl
   have q44 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q14 (log q15)) q17
   have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q27 13 q18 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 14 q17 47 rfl rfl) _ _ q43 q44
   have q46 := Tropic.spot_intro Mist.kit q27 11 (log q15) 47 rfl rfl
   have q47 := Mist.Rule.eq_log _ _ (sup_coord X (World.inf 1) x)
   have q48 := Tropic.Lin.req Mist.kit q27 (log q15) (Tropic.Pack.spot (Nat.pow 47 11)) q46 q25 (Tropic.Pack.spot (Nat.pow 47 20)) (Tropic.spot_intro Mist.kit q27 20 q25 47 rfl rfl) q47
   have q49 := Tropic.spot_intro Mist.kit q27 19 (Tropic.Op.sub Mist.kit q17 q22) 47 rfl rfl
   have q50 := Tropic.Lin.radd _ _ _ _ q49 _ _ (Tropic.spot_intro Mist.kit q27 18 q22 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 14 q17 47 rfl rfl) (Tropic.Op.subRow Mist.kit q17 q22)
   have q51 := Tropic.spot_intro Mist.kit q27 1 (log (Mist.Rule.nat 2)) 47 rfl rfl
   have q52 := Mist.Rule.eq_log _ (Mist.Rule.nat 2) (World.loss_inf 1 2)
   have q53 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q39 _ _ q51 q52)
   have q54 := Tropic.spot_intro Mist.kit q27 22 (log q26) 47 rfl rfl
   have q55 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q27 21 _ 47 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q27 20 q25 47 rfl rfl) _ _ q54 (Tropic.Op.subRow Mist.kit (log q26) q25)
   have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q50 _ q48) _ (Tropic.Lin.rzPlus _ _ _ q53 _ q55)
   have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q45 _ q42) _ q56
   have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q32 _ q38) _ q57
   have q59 := Tropic.spot_intro Mist.kit q27 2 (Tropic.Step.zero Mist.kit) 47 rfl rfl
   have q60 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
   have q61 := Tropic.Lin.ofGood Mist.kit q27 true q12 true (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 47 2)) q59 q60
   have q62 := Tropic.Lin.plus Mist.kit q27 true q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.spot (Nat.pow 47 1)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.spot (Nat.pow 47 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Pack.spot (Nat.pow 47 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Pack.spot (Nat.pow 47 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 9))
     (Tropic.Pack.spot (Nat.pow 47 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 10)) (Tropic.Pack.spot (Nat.pow 47 11))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 12)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.Pack.spot (Nat.pow 47 14))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.spot (Nat.pow 47 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 16)))) (Tropic.Pack.swap (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.spot (Nat.pow 47 19)) (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 20)))))
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 15)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.Pack.spot
     (Nat.pow 47 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 22)))))))) (Tropic.Lin.ofZero _ _ true q12 _ q58) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))) q61
   let q65 : ℝ := Tropic.Op.sub Mist.kit q7 q10
   have q68 := fun (q64 : Tropic.Good Mist.kit true true q65) => have q66 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q65) (Tropic.Op.leSub Mist.kit q7 q10) q64 :); (@Iff.mp (q10 < r / 2) _ (Tropic.Op.ltNot Mist.kit q10 q7) hd q66 :)
   have q69 := @World.sup_nonneg (World.inf 1) _ (@Finite.of_fintype X.ι X.fin) (X.coord x - X.coord y)
   have q70 := Tropic.Step.inv_good Mist.kit (Mist.Rule.nat 2) q2 rfl true false
   have q71 := Mist.Rule.eq_sign _ (Mist.Rule.nat 2) false (World.loss_inf 1 2)
   have q73 := Tropic.Op.leSub Mist.kit q13 (World.loss (World.inf 1) 2)
   have q74 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 (World.loss (World.inf 1) 2))) q73 (chord_le X (World.inf 1) x y)
   have q76 := fun (q72 : ¬Tropic.Good Mist.kit true false (World.loss (World.inf 1) 2)) => Mist.Rule.bridge_np q13 (World.loss (World.inf 1) 2) true q74 q72 (chord_nonneg X (World.inf 1) x y)
   have q77 := @Iff.mp (Tropic.Good Mist.kit true false (World.loss (World.inf 1) 2)) (Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) q71 (Classical.byContradiction q76)
   have q79 := fun (q63 : Tropic.Good Mist.kit false false q4) => have q78 := (Tropic.Step.prod_sign _ _ _ q7 (Tropic.Op.divRow Mist.kit q4 (Mist.Rule.nat 2)) _ _ (Tropic.Step.of_zero Mist.kit q4 true q63) (Iff.mpr q70 q77) :);
     (Mist.Rule.bridge_pn q7 q10 false q68 q69 q78 :)
   have q81 := Mist.Rule.eq_sign _ (Mist.Rule.nat 2) true (World.loss_inf 1 2)
   have q82 := Tropic.Step.inv_good Mist.kit (Mist.Rule.nat 2) q2 rfl true true
   have q86 := @Iff.mp (r ≤ q13) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q13)) (Tropic.Op.leSub Mist.kit q4 q13) hlow
   have q88 := fun (q80 : Tropic.Good Mist.kit false false q2) => have q83 := (Iff.mp q82 (Tropic.Step.of_zero Mist.kit q2 true q80) :); have q84 := (@Iff.mpr (Tropic.Good Mist.kit true true (World.loss (World.inf 1) 2))
     (Tropic.Good Mist.kit true true (Mist.Rule.nat 2)) q81 q83 :); have q85 := (Mist.Rule.bridge_nn q13 (World.loss (World.inf 1) 2) true q74 q84 :); have q87 := (Tropic.Step.prod_sign Mist.kit q4 q2 q7 (Tropic.Op.divRow Mist.kit q4
     (Mist.Rule.nat 2)) true false (Mist.Rule.bridge_nn q4 q13 true q86 q85) (Iff.mpr q70 q77) :); (Mist.Rule.bridge_pn q7 q10 false q68 q69 q87 :)
   have q89 := Tropic.Step.prod_nz Mist.kit q4 q2 q7 (Tropic.Op.divRow Mist.kit q4 (Mist.Rule.nat 2)) q79 q88
   have q90 := Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q4 (Mist.Rule.nat 2)) q89
   have q91 := Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro Mist.kit q27 5 q9 47 rfl rfl) (Tropic.Step.of_zero Mist.kit q9 false q90)
   have q94 := fun (q92 : Tropic.Good Mist.kit true true q4) => have q93 := (Tropic.Step.prod_sign _ _ _ q7 (Tropic.Op.divRow Mist.kit q4 (Mist.Rule.nat 2)) _ _ q92 (Iff.mpr q70 q77) :); (Mist.Rule.bridge_pn q7 q10 false q68 q69 q93 :)
   have q95 := Tropic.Lin.ofGood _ _ true q12 true _ _ q33 (Mist.Rule.bridge_lr q4 q13 false q86 q94)
   have q96 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 5)) q91 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 9))) q95
   have q100 := fun (q97 : Tropic.Good Mist.kit false false q13) => have q98 := (Mist.Rule.bridge_nn q4 q13 true q86 (Tropic.Step.of_zero Mist.kit q13 true q97) :); have q99 := (Tropic.Step.prod_sign Mist.kit q4 q2 q7
     (Tropic.Op.divRow Mist.kit q4 (Mist.Rule.nat 2)) true false q98 (Iff.mpr q70 q77) :); (Mist.Rule.bridge_pn q7 q10 false q68 q69 q99 :)
   have q102 := @Iff.mp (1 ≤ q24) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q26 q24)) (Tropic.Op.leSub Mist.kit q26 q24) (one_le_size X (World.inf 1) x)
   have q103 := Mist.Rule.eq_sign _ _ true (sup_coord X (World.inf 1) x)
   have q106 := fun (q101 : Tropic.Good Mist.kit false false q15) => have q104 := (@Iff.mp (Tropic.Good Mist.kit true true q15) (Tropic.Good Mist.kit true true q24) q103 (Tropic.Step.of_zero Mist.kit q15 true q101) :);
     (Tropic.Step.pos_one _ (Mist.Rule.bridge_nn q26 q24 true q102 q104) :)
   have q107 := Tropic.Step.prod_nz Mist.kit q13 q15 q16 rfl q100 q106
   have q108 := Tropic.Step.of_zero Mist.kit q18 true (Mist.Rule.log_mul _ _ _ rfl q107)
   have q109 := Tropic.Lin.ofGood Mist.kit q27 true q12 true q18 (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.spot_intro Mist.kit q27 13 q18 47 rfl rfl) q108
   have q114 := fun (q110 : Tropic.Good Mist.kit false false (World.loss (World.inf 1) 2)) => have q111 := (Tropic.Step.of_zero Mist.kit (World.loss (World.inf 1) 2) true q110 :); have q112 := (Mist.Rule.bridge_nn q13 (World.loss
     (World.inf 1) 2) true q74 q111 :); have q113 := (Tropic.Step.prod_sign Mist.kit q4 q2 q7 (Tropic.Op.divRow Mist.kit q4 (Mist.Rule.nat 2)) true false (Mist.Rule.bridge_nn q4 q13 true q86 q112) (Iff.mpr q70 q77) :);
     (Mist.Rule.bridge_pn q7 q10 false q68 q69 q113 :)
   have q116 := @World.sup_nonneg (World.inf 1) _ (@Finite.of_fintype X.ι X.fin) (X.coord x)
   have q117 := Tropic.Step.prod_sign Mist.kit q13 q15 q16 rfl false false (chord_nonneg X (World.inf 1) x y) q116
   have q119 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q16 q21)) (Tropic.Op.leSub Mist.kit q16 q21) hu
   have q122 := fun (q115 : Tropic.Good Mist.kit false false q10) => have q118 := (Tropic.Step.prod_sign _ _ _ q21 rfl _ _ (Classical.byContradiction q76) (Tropic.Step.of_zero Mist.kit q10 true q115) :);
     have q120 := (Tropic.Step.sign_zero _ _ q117 (Mist.Rule.bridge_nn q16 q21 true q119 q118) :); (Tropic.Step.prod_nz Mist.kit q13 q15 q16 rfl q100 q106 q120 :)
   have q123 := Tropic.Step.prod_nz Mist.kit (World.loss (World.inf 1) 2) q10 q21 rfl q114 q122
   have q124 := Tropic.Step.of_zero Mist.kit q23 false (Mist.Rule.log_mul _ _ _ rfl q123)
   have q125 := Tropic.Lin.ofGood Mist.kit q27 true q12 false q23 (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.spot_intro Mist.kit q27 17 q23 47 rfl rfl) q124
   have q126 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 13))) q109 (Tropic.Pack.spot (Nat.pow 47 17)) q125
   have q129 := fun (q127 : Tropic.Good Mist.kit true true q16) => Tropic.Step.prod_nz Mist.kit q13 q15 q16 rfl q100 q106 (Tropic.Step.sign_zero _ _ q117 q127)
   have q130 := Tropic.Lin.ofGood _ _ true q12 true _ _ q49 (Mist.Rule.bridge_lr q16 q21 false q119 q129)
   have q131 := Tropic.Step.of_zero Mist.kit (log q26) false log_one
   have q132 := Tropic.Lin.ofGood Mist.kit q27 true q12 false (log q26) (Tropic.Pack.spot (Nat.pow 47 22)) q54 q131
   have q133 := Mist.Rule.bridge_lr q26 q24 false q102 (Tropic.Step.pos_one Mist.kit)
   have q134 := Tropic.spot_intro Mist.kit q27 21 (Tropic.Op.sub Mist.kit (log q26) q25) 47 rfl rfl
   have q135 := Tropic.Lin.ofGood _ _ true q12 true _ _ q134 q133
   have q136 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 47 22)) q132 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 21))) q135
   have q137 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 19))) q130 _ q136
   have q138 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q62 _ q96) _ (Tropic.Lin.plus _ _ _ _ _ q126 _ q137)
   have q143 := fun (q139 : Tropic.Good Mist.kit true true q10) => have q140 := (Tropic.Step.prod_sign _ _ _ q21 rfl _ _ (Classical.byContradiction q76) q139 :); have q141 := (Tropic.Step.sign_zero _ _ q117
     (Mist.Rule.bridge_nn q16 q21 true q119 q140) :); (Tropic.Step.prod_nz Mist.kit q13 q15 q16 rfl q100 q106 q141 :)
   have q144 := Tropic.Lin.finish Mist.kit q27 true q12 true (Tropic.Pack.spot (Nat.pow 47 7)) (@Tropic.spot_intro _ _ 7 _ 47 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 0)) (Tropic.Pack.spot (Nat.pow 47 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 3)) (Tropic.Pack.spot (Nat.pow 47 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 5))
     (Tropic.Pack.spot (Nat.pow 47 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 7)) (Tropic.Pack.spot (Nat.pow 47 8)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 9)) (Tropic.Pack.spot (Nat.pow 47 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 3))))
     (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 10)) (Tropic.Pack.spot (Nat.pow 47 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12)))))))) (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 13)) (Tropic.Pack.spot (Nat.pow 47 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 12)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 47 15)) (Tropic.Pack.spot (Nat.pow 47 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 16)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 17)) (Tropic.Pack.spot (Nat.pow 47 18)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 16))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 19)) (Tropic.Pack.spot (Nat.pow 47 18))) (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 47 14)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 15))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 21)) (Tropic.Pack.spot (Nat.pow 47 20))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 22))))))))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 5)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 9))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 13))) (Tropic.Pack.spot (Nat.pow 47 17))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 47 19))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 47 22)) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 47 21))))))) q138 0 (@Tropic.checked _ q27 _ 47 rfl rfl) (Mist.Rule.bridge_s q7 q10 false q68 q143)
   exact Classical.byContradiction (fun (q1 : ¬False) => q144))

end PV

namespace AV

variable [MetricKit] (X : AV) [X.Standard] [X.Algebraic]

lemma northcott (K : Amb) [NumberField K] (B : ℝ) :
    {x | X.Rat K x ∧ X.height x ≤ B}.Finite := by
  refine (X.northcott_naive K (B + asum (fun w => log (X.slack w)))).subset ?_
  rintro x ⟨hx, h⟩
  refine ⟨hx, ?_⟩
  unfold PV.naiveHeight
  linarith [(abs_le.mp (X.abs_height_sub hx.alg)).1]

end AV
end SAV
