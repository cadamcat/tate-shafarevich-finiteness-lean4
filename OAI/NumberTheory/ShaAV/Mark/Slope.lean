-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Analytic.Tail

/-!
# First jets and isolated transverse zeros

A quantitative first-jet condition at a point. It's stable under small
perturbations; if the tuple actually vanishes there, it has injective
linearization and (for integral series) no other zero in the residue disk.
-/

@[expose] public section
noncomputable section

namespace SAV.Mark

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC MvPowerSeries

variable {ι κ : Type*} [Fintype ι]

def slope (h : ι → ℂ) : MvPowerSeries ι ℂ →ₗ[ℂ] ℂ :=
  ∑ i, h i • coeff (Finsupp.single i 1)

lemma slope_apply (h : ι → ℂ) (F) :
    slope h F = ∑ i, h i * coeff (Finsupp.single i 1) F := by
  simp [slope]

lemma slope_smul (c : ℂ) (h : ι → ℂ) (F) :
    slope (c • h) F = c * slope h F := by
  simp [slope_apply, Finset.mul_sum, mul_assoc]

lemma sums_slope {w : World} [Mist.Ultra w.v] {F : MvPowerSeries ι ℂ}
    {x : ι → ℂ} {y : ℂ} (hs : w.Sums F x y)
    (hb : ∀ d, w.v (coeff d F) ≤ 1) (hx : w.sup x ≤ 1) :
    w.v (y - (constantCoeff F + slope x F)) ≤ w.sup x ^ 2 := by
  simpa only [slope_apply, mul_comm] using hs.ultra_linear hb hx

lemma slope_realize (w : World) [Mist.Ultra w.v] {h : ι → ℂ} (hh : w.sup h = 1)
    {a b : ℂ} (ha : w.v a ≤ 1) (hb : w.v b ≤ 1) :
    ∃ A : MvPowerSeries ι ℂ, (∀ d, w.v (coeff d A) ≤ 1) ∧
      constantCoeff A = a ∧ slope h A = b := by
  classical
  have : Nonempty ι := by
    by_contra! he
    rw [w.sup_of_isEmpty] at hh
    exact zero_ne_one hh
  obtain ⟨i,hi⟩ := w.exists_eq_sup h
  rw [hh] at hi
  have hn : h i ≠ 0 := by simpa [w.v.eq_zero] using (ne_of_eq_of_ne hi one_ne_zero)
  refine ⟨C a + (b / h i) • X i, ?_, by simp, ?_⟩
  · intro d
    rw [map_add, map_smul, coeff_C, coeff_X]
    split <;> split <;> simp <;> (first
                                  | (set_option backward.isDefEq.respectTransparency false in
                                     rename_i qi1 _ _
                                     let q2 := DFunLike.coe (World.v w) (a + b / h i)
                                     let q3 : ℝ := Tropic.Step.one Mist.kit
                                     let q4 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
                                     let q5 := DFunLike.coe (World.v w) a
                                     let q6 := DFunLike.coe (World.v w) b
                                     let q7 := DFunLike.coe (World.v w) (h i)
                                     let q8 := DFunLike.coe (World.v w) (b / h i)
                                     let q9 : ℝ := Tropic.Op.div Mist.kit q6 q7
                                     let q10 : (Tropic.Basis Mist.kit) := { base := 29, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q4) fun h => Real.log q3)
                                                                              (Tropic.fork Mist.kit 2 (fun h => Real.log q2) fun h => Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q3))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4
                                                                              (fun h => Real.log q5) fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q5)) (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Real.log q6)
                                                                              (Real.log q3)) fun h => Real.log q6))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8 (fun h => Real.log q7) fun h =>
                                       Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q2)) (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => Real.log (Tropic.Op.inv Mist.kit q7))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
                                       (fun h => Tropic.Step.zero Mist.kit) fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log (Tropic.Op.inv Mist.kit q7))) (Tropic.fork Mist.kit 14 (fun h => Tropic.Op.sub Mist.kit
                                       (Tropic.Op.add Mist.kit (Real.log q6) (Real.log (Tropic.Op.inv Mist.kit q7))) (Real.log q9)) fun h => Real.log q9))) }
                                     have q11 := Tropic.spot_intro Mist.kit q10 1 (Real.log q3) 29 rfl rfl
                                     have q12 := Tropic.spot_intro Mist.kit q10 2 (Real.log q2) 29 rfl rfl
                                     have q13 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
                                     have q14 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q10 0 q4 29 rfl rfl) _ _ q11 _ _ q12 q13
                                     have q15 := Tropic.spot_intro Mist.kit q10 4 (Real.log q5) 29 rfl rfl
                                     have q16 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q3)
                                     have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q10 3 _ 29 rfl rfl) _ _ q11 _ _ q15 q16
                                     have q18 := Tropic.spot_intro Mist.kit q10 5 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q5)) 29 rfl rfl
                                     have q19 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q5)
                                     have q20 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.radd _ _ _ _ q18 _ _ q15 _ _ q12 q19)
                                     have q21 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q20
                                     have q27 := Tropic.spot_intro Mist.kit q10 8 (Real.log q7) 29 rfl rfl
                                     have q28 := Tropic.Lin.req _ _ _ _ q27 _ _ q11 (Mist.Rule.eq_log _ q3 hi)
                                     have q29 := Tropic.spot_intro Mist.kit q10 10 (Real.log q8) 29 rfl rfl
                                     have q30 := Tropic.spot_intro Mist.kit q10 9 (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q2)) 29 rfl rfl
                                     have q31 := Tropic.Op.subRow Mist.kit (Real.log q8) (Real.log q2)
                                     have q32 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q30 _ _ q12 _ _ q29 q31)
                                     have q33 := Tropic.spot_intro Mist.kit q10 7 (Real.log q6) 29 rfl rfl
                                     have q34 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q3)
                                     have q35 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q10 6 _ 29 rfl rfl) _ _ q11 _ _ q33 q34
                                     have q36 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q14) _ q35
                                     have q37 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzPlus _ _ _ q28 _ q32)
                                     have q38 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q10 _ (@Tropic.Lin.radd _ q10 _ _ (@Tropic.spot_intro _ q10 11 _ 29 rfl rfl) _ _ q27 _ _ (@Tropic.spot_intro _ q10 12 _ 29 rfl rfl)
                                       (@Mist.Rule.log_inv q7))) _ (@Tropic.Lin.radd _ q10 _ _ q33 _ _ (@Tropic.spot_intro _ q10 11 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ q10 13 _ 29 rfl rfl) rfl)
                                     have q39 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q10 _ _ q29 _ _ (@Tropic.spot_intro _ q10 15 _ 29 rfl rfl) (@Mist.Rule.eq_log q8 q9 (@Mist.Abs.div _ _ _ b _)))
                                     have q40 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q10 _ (@Tropic.Lin.radd _ q10 _ _ (@Tropic.spot_intro _ q10 14 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ q10 15 _ 29 rfl rfl) _ _
                                       (@Tropic.spot_intro _ q10 13 _ 29 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ q39
                                     have q41 := Tropic.Lin.rzPlus _ _ _ q37 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q40)
                                     have q42 := Tropic.spot_intro Mist.kit q10 12 (Tropic.Step.zero Mist.kit) 29 rfl rfl
                                     have q43 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                     have q44 := Tropic.Step.of_zero Mist.kit (Real.log q3) false Real.log_one
                                     have q45 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q42 q43) (Tropic.Pack.spot (Nat.pow 29 1))
                                       (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q11 q44)
                                     have q46 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q41) _ q45
                                     have q50 := @Mist.Abs.div ℂ Complex.instField (World.v w) b (h i)
                                     have q51 := Tropic.Step.inv_good Mist.kit q7 (Tropic.Op.inv Mist.kit q7) rfl true false
                                     have q52 := Iff.mpr q51 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                                     have q57 := @Iff.mp (q6 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q3)) (Tropic.Op.leSub Mist.kit q6 q3) hb
                                     have q65 := Tropic.Step.inv_good Mist.kit q7 (Tropic.Op.inv Mist.kit q7) rfl true true
                                     have q67 := fun (q64 : Tropic.Good Mist.kit false false (Tropic.Op.inv Mist.kit q7)) => have q66 := (@Iff.mp (Tropic.Good Mist.kit true true q7) (Tropic.Good Mist.kit true true q3)
                                       (Mist.Rule.eq_sign _ q3 true hi) (Iff.mp q65 (Tropic.Step.of_zero _ _ true q64)) :); (Tropic.Step.pos_one _ q66 :)
                                     have q81 := @Iff.mp (q5 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q3)) (Tropic.Op.leSub Mist.kit q5 q3) ha
                                     have q87 := fun (q1 : ¬q2 ≤ 1) => have q25 := (fun (q23 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) => have q24 := (@Iff.mpr (q2 ≤ 1) (Tropic.Good Mist.kit true true
                                       (Tropic.Op.sub Mist.kit q2 q3)) (Tropic.Op.leSub Mist.kit q2 q3) q23 :); (q1 q24 :) :); have q49 := (Mist.Rule.bridge_pn q2 q3 false q25 (@Iff.mp _ _ (@Mist.Rule.eq_sign q7 q3 _ hi) (@And.left _ _
                                       (@Mist.Abs.basic _ _ _ _))) :); have q75 := (Mist.Rule.bridge_s q2 q3 false q25 (Tropic.Step.pos_one Mist.kit) :); have q77 := (fun (q26 : ¬DFunLike.coe (World.v w) (a + b / h i) ≤ DFunLike.coe
                                       (World.v w) a) => have q48 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q8 q2)) (Tropic.Op.eqSub Mist.kit q8 q2) (@Tropic.Op.orElim _ _ (@And.left _ _
                                       (@Mist.Ultra.add _ _ _ a _ qi1)) q26) :); have q56 := (fun (q47 : Tropic.Good Mist.kit true true q6) => have q53 := (Tropic.Step.prod_sign _ _ _ q9 (Tropic.Op.divRow Mist.kit q6 q7) _ _ q47 q52 :);
                                       have q54 := (@Iff.mpr (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ _ true q50) q53 :); (Mist.Rule.bridge_np q8 q2 false
                                       (Tropic.Step.of_zero _ _ false q48) q49 q54 :) :); have q58 := (Tropic.Lin.ofGood _ _ true q4 true _ _ (@Tropic.spot_intro _ q10 6 _ 29 rfl rfl) (Mist.Rule.bridge_lr q6 q3 false q57 q56) :);
                                       have q63 := (fun (q59 : Tropic.Good Mist.kit false false q6) => have q60 := (Tropic.Step.prod_sign _ _ _ q9 (Tropic.Op.divRow Mist.kit q6 q7) _ _ (Tropic.Step.of_zero Mist.kit q6 true q59) q52 :);
                                       have q61 := (@Iff.mpr (Tropic.Good Mist.kit true true q8) (Tropic.Good Mist.kit true true q9) (Mist.Rule.eq_sign _ _ true q50) q60 :); (Mist.Rule.bridge_np q8 q2 false
                                       (Tropic.Step.of_zero _ _ false q48) q49 q61 :) :); have q68 := (Tropic.Step.prod_nz Mist.kit q6 (Tropic.Op.inv Mist.kit q7) q9 (Tropic.Op.divRow Mist.kit q6 q7) q63 q67 :);
                                       have q69 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q6 q7) q68 :); have q70 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log
                                       (Tropic.Op.inv Mist.kit q7))) (Real.log q9)) false q69 :); have q71 := (Tropic.Lin.ofGood _ _ _ q4 _ _ _ (@Tropic.spot_intro _ q10 14 _ 29 rfl rfl) q70 :); have q72 := (Tropic.Step.of_zero Mist.kit
                                       (Tropic.Op.sub Mist.kit (Real.log q8) (Real.log q2)) false (Mist.Rule.bridge_eq _ _ q48) :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 29 9))
                                       (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q30 q72) (Tropic.Pack.spot (Nat.pow 29 14)) q71 :); have q74 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) q58 _ q73 :);
                                       (Tropic.Lin.finish Mist.kit q10 true q4 true (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.spot_intro Mist.kit q10 0 q4 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))
                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot
                                       (Nat.pow 29 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 10))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 11))
                                       (Tropic.Pack.spot (Nat.pow 29 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 11)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 14)) (Tropic.Pack.spot (Nat.pow 29 15)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 15))))))))
                                       (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 12))) (Tropic.Pack.spot (Nat.pow 29 1)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))) (Tropic.Pack.plus
                                       (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 14))))) (Tropic.Lin.plus _ _ _ _ _ q46 _ q74) 0 (@Tropic.checked _ q10 _ 29 rfl rfl) q75 :) :); have q78 := (@Iff.mp _
                                       (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q5)) (Tropic.Op.leSub Mist.kit q2 q5) (Classical.byContradiction q77) :); have q80 := (fun (q22 : Tropic.Good Mist.kit true true q5) =>
                                       Mist.Rule.bridge_pn q2 q3 false q25 (@Iff.mp _ _ (@Mist.Rule.eq_sign q7 q3 _ hi) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))) (Mist.Rule.bridge_nn q2 q5 true q78 q22) :);
                                       have q82 := (Tropic.Lin.ofGood _ _ true q4 true _ _ (@Tropic.spot_intro _ q10 3 _ 29 rfl rfl) (Mist.Rule.bridge_lr q5 q3 false q81 q80) :); have q83 := (Tropic.Lin.ofGood _ _ true q4 true _ _ q18
                                       (Mist.Rule.bridge_lr q2 q5 false q78 q49) :); have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 5))) q83 :);
                                       have q85 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q21) _ q84 :);
                                       (Tropic.Lin.finish Mist.kit q10 true q4 true (Tropic.Pack.spot (Nat.pow 29 0)) (@Tropic.spot_intro _ _ 0 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 4)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5))
                                          (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 29 5))))) q85 0 (@Tropic.checked _ q10 _ 29 rfl rfl) q75 :)
                                     exact Classical.byContradiction q87)
                                  | (set_option backward.isDefEq.respectTransparency false in
                                     have q2 := fun (q1 : ¬DFunLike.coe (World.v w) a ≤ 1) => q1 ha
                                     exact Classical.byContradiction q2)
                                  | (set_option backward.isDefEq.respectTransparency false in
                                     let q2 := DFunLike.coe (World.v w) b
                                     let q3 := DFunLike.coe (World.v w) (h i)
                                     let q4 := q2 / q3
                                     let q5 : ℝ := Tropic.Op.inv Mist.kit q3
                                     let q6 := Real.log q2
                                     let q7 : ℝ := Tropic.Op.add Mist.kit q6 (Real.log q5)
                                     let q8 : ℝ := Tropic.Op.div Mist.kit q2 q3
                                     let q9 := Real.log q8
                                     let q10 : ℝ := Tropic.Op.sub Mist.kit q7 q9
                                     let q11 : ℝ := Tropic.Step.one Mist.kit
                                     let q12 : ℝ := Tropic.Op.sub Mist.kit q9 (Real.log q11)
                                     let q13 : (Tropic.Basis Mist.kit) := { base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q5) fun h => Real.log q3) (Tropic.fork Mist.kit 2
                                                                              (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 3 (fun h => q6) fun h => q7))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => q10) fun h =>
                                       q9) (Tropic.fork Mist.kit 7 (fun h => q12) (Tropic.fork Mist.kit 8 (fun h => Real.log q11) fun h => Tropic.Op.sub Mist.kit q6 (Real.log q11)))) }
                                     have q14 := Tropic.spot_intro Mist.kit q13 0 (Real.log q5) 23 rfl rfl
                                     have q15 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 3 q6 23 rfl rfl) _ _ q14 _ _ (Tropic.spot_intro Mist.kit q13 4 q7 23 rfl rfl) (@Eq.refl ℝ q7)
                                     have q16 := Tropic.Lin.radd Mist.kit q13 q10 (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.spot_intro Mist.kit q13 5 q10 23 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 23 6))
                                       (Tropic.spot_intro Mist.kit q13 6 q9 23 rfl rfl) q7 (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.spot_intro Mist.kit q13 4 q7 23 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q9)
                                     have q17 := Tropic.Lin.rzNeg Mist.kit q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 23 4)))) q16
                                     have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) _ _
                                       (@Tropic.spot_intro _ _ 2 _ 23 rfl rfl) (@Mist.Rule.log_inv q3))) _ (Tropic.Lin.rzPlus _ _ _ q15 _ q17)
                                     have q19 := Tropic.spot_intro Mist.kit q13 8 (Real.log q11) 23 rfl rfl
                                     have q20 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 7 q12 23 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro Mist.kit q13 6 q9 23 rfl rfl) (Tropic.Op.subRow Mist.kit q9 (Real.log q11))
                                     have q21 := Tropic.Lin.rzNeg Mist.kit q13 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 23 6)))) q20
                                     have q22 := Tropic.spot_intro Mist.kit q13 1 (Real.log q3) 23 rfl rfl
                                     have q23 := Tropic.Lin.req Mist.kit q13 (Real.log q3) (Tropic.Pack.spot (Nat.pow 23 1)) q22 (Real.log q11) (Tropic.Pack.spot (Nat.pow 23 8)) q19 (Mist.Rule.eq_log _ q11 hi)
                                     have q24 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q13 9 _ 23 rfl rfl) _ _ q19 _ _ (Tropic.spot_intro Mist.kit q13 3 q6 23 rfl rfl) (Tropic.Op.subRow Mist.kit q6 (Real.log q11))
                                     have q25 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q23)
                                     have q26 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q18 _ q25)
                                     have q27 := Tropic.spot_intro Mist.kit q13 2 (Tropic.Step.zero Mist.kit) 23 rfl rfl
                                     have q28 := Tropic.Step.of_zero _ _ true (@Eq.refl ℝ (Tropic.Step.zero Mist.kit))
                                     have q29 := Tropic.Lin.ofGood Mist.kit q13 true q12 true (Tropic.Step.zero Mist.kit) (Tropic.Pack.spot (Nat.pow 23 2)) q27 q28
                                     have q30 := Tropic.Lin.plus Mist.kit q13 true q12 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot
                                       (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0)))
                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 23 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap
                                       (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                       (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 8))))))) q26 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))) q29
                                     let q33 : ℝ := Tropic.Op.sub Mist.kit q8 q11
                                     have q36 := Tropic.Step.inv_good Mist.kit q3 q5 rfl true false
                                     have q37 := Iff.mpr q36 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
                                     have q42 := Tropic.Step.inv_good Mist.kit q3 q5 rfl true true
                                     have q43 := Tropic.Step.inv_good Mist.kit q3 q5 rfl false false
                                     have q51 := Tropic.Step.of_zero Mist.kit (Real.log q11) false Real.log_one
                                     have q56 := @Iff.mp (q2 ≤ 1) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q11)) (Tropic.Op.leSub Mist.kit q2 q11) hb
                                     have q57 := Tropic.spot_intro Mist.kit q13 9 (Tropic.Op.sub Mist.kit q6 (Real.log q11)) 23 rfl rfl
                                     have q62 := @Mist.Abs.basic ℂ Complex.instField (World.v w) b
                                     have q68 := fun (q1 : ¬q4 ≤ 1) => have q35 := (fun (q32 : Tropic.Good Mist.kit true true q33) => have q34 := (@Iff.mpr (q4 ≤ 1) (Tropic.Good Mist.kit true true q33)
                                       (Tropic.Op.leSub Mist.kit q8 q11) q32 :); (q1 q34 :) :); have q40 := (fun (q31 : Tropic.Good Mist.kit false false q2) => have q38 := (Tropic.Step.prod_sign _ _ _ q8
                                       (Tropic.Op.divRow Mist.kit q2 q3) _ _ (Tropic.Step.of_zero Mist.kit q2 true q31) q37 :); (Mist.Rule.bridge_pn q8 q11 false q35 (@Iff.mp _ _ (@Mist.Rule.eq_sign q3 q11 _ hi) (@And.left _ _
                                       (@Mist.Abs.basic _ _ _ _))) q38 :) :); have q47 := (fun (q41 : Tropic.Good Mist.kit false false q5) => have q44 := (Tropic.Step.of_zero Mist.kit q3 true (Iff.mp q43 q41) :);
                                       have q45 := (Tropic.Step.prod_sign _ q2 _ q8 (Tropic.Op.divRow Mist.kit q2 q3) false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ b)) (Iff.mpr q42 q44) :); (Mist.Rule.bridge_pn q8 q11 false q35 (@Iff.mp _ _
                                       (@Mist.Rule.eq_sign q3 q11 _ hi) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))) q45 :) :); have q48 := (Tropic.Step.prod_nz Mist.kit q2 q5 q8 (Tropic.Op.divRow Mist.kit q2 q3) q40 q47 :);
                                       have q49 := (Mist.Rule.log_mul _ _ _ (Tropic.Op.divRow Mist.kit q2 q3) q48 :); have q50 := (Tropic.Lin.ofGood _ _ _ q12 _ _ _ (Tropic.spot_intro Mist.kit q13 5 q10 23 rfl rfl)
                                       (Tropic.Step.of_zero Mist.kit q10 false q49) :); have q55 := (fun (q52 : Tropic.Good Mist.kit true true q2) => have q53 := (Tropic.Step.prod_sign _ _ _ q8
                                       (Tropic.Op.divRow Mist.kit q2 q3) _ _ q52 q37 :); (Mist.Rule.bridge_pn q8 q11 false q35 (@Iff.mp _ _ (@Mist.Rule.eq_sign q3 q11 _ hi) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))) q53 :) :);
                                       have q58 := (Tropic.Lin.ofGood _ _ true q12 true _ _ q57 (Mist.Rule.bridge_lr q2 q11 false q56 q55) :); have q59 := (Tropic.Lin.plus Mist.kit q13 true q12 (Tropic.Pack.spot (Nat.pow 23 8))
                                       (Tropic.Lin.ofGood _ _ _ q12 _ _ _ q19 q51) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9))) q58 :); have q60 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 23 5)) q50 _ q59 :);
                                       have q66 := (fun (q61 : Tropic.Good Mist.kit true true q11) => have q63 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q11) (Mist.Rule.eq_sign _ q11 true hi) q61 :);
                                       have q64 := (Tropic.Step.prod_sign Mist.kit q2 q5 q8 (Tropic.Op.divRow Mist.kit q2 q3) false true (And.left q62) (Iff.mpr q42 q63) :); (Mist.Rule.bridge_pn q8 q11 false q35 (@Iff.mp _ _
                                       (@Mist.Rule.eq_sign q3 q11 _ hi) (@And.left _ _ (@Mist.Abs.basic _ _ _ _))) q64 :) :);
                                       (Tropic.Lin.finish Mist.kit q13 true q12 true (Tropic.Pack.spot (Nat.pow 23 7)) (@Tropic.spot_intro _ _ 7 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 0)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))) (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 3)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 4))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                          (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 1)) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 23 8))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 5)) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8))
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))) (Tropic.Lin.plus _ _ _ _ _ q30 _ q60) 0 (@Tropic.checked _ q13 _ 23 rfl rfl) (Mist.Rule.bridge_s q8 q11 false q35 q66) :)
                                     exact Classical.byContradiction q68))
  · have e j : Finsupp.single j (1 : ℕ) = Finsupp.single i 1 ↔ j = i :=
      (Finsupp.single_left_injective one_ne_zero).eq_iff
    simp [slope_apply, coeff_C, coeff_X, e]
    rw [mul_comm, div_mul_cancel₀ _ hn]

/-- Quantitative regularity: in every unit direction, some value
or directional derivative has size at least one. -/
def Sharp (w : World) (F : κ → MvPowerSeries ι ℂ) : Prop :=
  ∀ h, w.sup h = 1 →
    ¬ (∀ i, w.v (constantCoeff (F i)) < 1 ∧ w.v (slope h (F i)) < 1)

variable {w : World}

lemma first_le [Mist.Ultra w.v] {h : ι → ℂ} (hh : w.sup h = 1) {B : ℝ}
    {A : MvPowerSeries ι ℂ} (hb : ∀ d, w.v (coeff d A) ≤ B) :
    w.v (constantCoeff A) ≤ B ∧ w.v (slope h A) ≤ B := by
  refine ⟨by simpa using hb 0, ?_⟩
  rw [slope_apply]
  simpa only [w.loss_ultra, one_mul] using
    w.v_sum Finset.univ (fun i => h i * coeff (Finsupp.single i 1) A)
      ((w.v.nonneg _).trans (hb 0)) (by
        intro i _
        rw [map_mul]
        exact (mul_le_of_le_one_left (w.v.nonneg _) ((w.le_sup h i).trans hh.le)).trans (hb _))

namespace Sharp

variable {F : κ → MvPowerSeries ι ℂ}

lemma perturb [Mist.Ultra w.v] (h : Sharp w F) {G : κ → MvPowerSeries ι ℂ} {B : ℝ} (hB : B < 1)
    (hb : ∀ i d, w.v (coeff d (G i - F i)) ≤ B) :
    Sharp w G := by
  intro t ht hg
  apply h t ht
  intro i
  obtain ⟨h₀,h₁⟩ := first_le ht (hb i)
  rw [map_sub] at h₀ h₁
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 qi2
   let q2 := DFunLike.coe constantCoeff (F i)
   let q3 := DFunLike.coe (World.v w) q2
   let q4 := DFunLike.coe (slope t) (F i)
   let q5 := DFunLike.coe (World.v w) q4
   let q6 : ℝ := Tropic.Step.one Mist.kit
   have q7 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log B)
   let q8 := DFunLike.coe constantCoeff (G i)
   let q9 := DFunLike.coe (World.v w) (q8 - q2)
   let q10 : ℝ := Tropic.Op.sub Mist.kit (Real.log q6) (Real.log B)
   let q11 := DFunLike.coe (World.v w) (DFunLike.coe (slope t) (G i))
   let q12 := Real.log q11
   let q13 : ℝ := Tropic.Op.sub Mist.kit (Real.log q6) q12
   let q14 := DFunLike.coe (World.v w) (DFunLike.coe (slope t) (G i) - q4)
   let q15 := DFunLike.coe (World.v w) q8
   let q16 := Real.log q15
   let q17 : ℝ := Tropic.Op.sub Mist.kit (Real.log q6) q16
   let q18 : (Tropic.Basis Mist.kit) := { base := 17, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q3)) fun h => Real.log q3)
                                            (Tropic.fork Mist.kit 2 (fun h => Real.log q6) fun h => Tropic.Op.sub Mist.kit (Real.log q9) (Real.log B))) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => Real.log B) fun h =>
                                            Real.log q9) (Tropic.fork Mist.kit 6 (fun h => q10) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Real.log q6)
                                            (Real.log q5))))) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Real.log q5) fun h => q13) (Tropic.fork Mist.kit 11 (fun h => q12) (Tropic.fork Mist.kit 12
     (fun h => Tropic.Op.sub Mist.kit q12 (Real.log q5)) fun h => Tropic.Op.sub Mist.kit (Real.log q14) (Real.log B)))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 14 (fun h => Real.log q14) fun h => Tropic.Op.sub Mist.kit (Real.log q5)
     (Real.log q14)) (Tropic.fork Mist.kit 16 (fun h => q17) (Tropic.fork Mist.kit 17 (fun h => q16) fun h => Tropic.Op.sub Mist.kit q16 (Real.log q3))))) }
   have q19 := Tropic.spot_intro Mist.kit q18 4 (Real.log B) 17 rfl rfl
   have q20 := Tropic.spot_intro Mist.kit q18 2 (Real.log q6) 17 rfl rfl
   have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 6 q10 17 rfl rfl) _ _ q19 _ _ q20 q7
   have q22 := Tropic.spot_intro Mist.kit q18 7 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q9)) 17 rfl rfl
   have q23 := Tropic.spot_intro Mist.kit q18 5 (Real.log q9) 17 rfl rfl
   have q24 := Tropic.spot_intro Mist.kit q18 1 (Real.log q3) 17 rfl rfl
   have q25 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q9)
   have q26 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ (Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ q24 q25)
   have q27 := Tropic.spot_intro Mist.kit q18 0 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q3)) 17 rfl rfl
   have q28 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q3)
   have q29 := Tropic.spot_intro Mist.kit q18 3 (Tropic.Op.sub Mist.kit (Real.log q9) (Real.log B)) 17 rfl rfl
   have q30 := Tropic.Op.subRow Mist.kit (Real.log q9) (Real.log B)
   have q31 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q27 _ _ q24 _ _ q20 q28) _ (Tropic.Lin.radd _ _ _ _ q29 _ _ q19 _ _ q23 q30)
   have q32 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q31 _ q26)
   have q35 := Tropic.spot_intro Mist.kit q18 8 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q5)) 17 rfl rfl
   have q36 := Tropic.spot_intro Mist.kit q18 9 (Real.log q5) 17 rfl rfl
   have q37 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q5)
   have q38 := Tropic.spot_intro Mist.kit q18 13 (Tropic.Op.sub Mist.kit (Real.log q14) (Real.log B)) 17 rfl rfl
   have q39 := Tropic.spot_intro Mist.kit q18 14 (Real.log q14) 17 rfl rfl
   have q40 := Tropic.Op.subRow Mist.kit (Real.log q14) (Real.log B)
   have q41 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q35 _ _ q36 _ _ q20 q37) _ (Tropic.Lin.radd _ _ _ _ q38 _ _ q19 _ _ q39 q40)
   have q42 := Tropic.spot_intro Mist.kit q18 15 (Tropic.Op.sub Mist.kit (Real.log q5) (Real.log q14)) 17 rfl rfl
   have q43 := Tropic.Op.subRow Mist.kit (Real.log q5) (Real.log q14)
   have q44 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ (Tropic.Lin.radd _ _ _ _ q42 _ _ q39 _ _ q36 q43)
   have q45 := Tropic.Lin.ofZero _ _ true q10 _ (Tropic.Lin.rzPlus _ _ _ q41 _ q44)
   have q49 := fun (q46 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q15)) => have q47 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q15)) (Tropic.Op.leSub Mist.kit q6 q15) q46 :);
     (@Iff.mp (q15 < 1) _ (Tropic.Op.ltNot Mist.kit q15 q6) (And.left (hg i)) q47 :)
   have q50 := Mist.Rule.bridge_pn q6 q15 false q49 (@And.left _ _ (@Mist.Abs.basic _ _ _ q8))
   have q56 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 10 q13 17 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 11 q12 17 rfl rfl) _ _ q20 (Tropic.Op.subRow Mist.kit (Real.log q6) q12)
   have q57 := Tropic.spot_intro Mist.kit q18 12 (Tropic.Op.sub Mist.kit q12 (Real.log q5)) 17 rfl rfl
   have q58 := Tropic.Lin.radd _ _ _ _ q57 _ _ q36 _ _ (Tropic.spot_intro Mist.kit q18 11 q12 17 rfl rfl) (Tropic.Op.subRow Mist.kit q12 (Real.log q5))
   have q59 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q56) _ (Tropic.Lin.rzNeg _ _ _ q58)
   have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q35 _ _ q36 _ _ q20 q37) _ q59
   have q70 := fun (q67 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q11)) => have q68 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q11)) (Tropic.Op.leSub Mist.kit q6 q11) q67 :);
     (@Iff.mp (q11 < 1) _ (Tropic.Op.ltNot Mist.kit q11 q6) (And.right (hg i)) q68 :)
   have q81 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q14 B)) (Tropic.Op.leSub Mist.kit q14 B) h₁
   have q88 := fun (q85 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 B)) => have q86 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 B)) (Tropic.Op.leSub Mist.kit q6 B) q85 :);
     (@Iff.mp (B < 1) _ (Tropic.Op.ltNot Mist.kit B q6) hB q86 :)
   have q94 := fun (q34 : Tropic.Op.le Mist.kit q6 q5) => have q51 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q5)) (Tropic.Op.leSub Mist.kit q6 q5) q34 :);
     have q52 := (Tropic.Lin.ofGood _ _ true q10 true _ _ q35 (Mist.Rule.bridge_lr q6 q5 false q51 q50) :); have q53 := (Tropic.Lin.plus _ _ _ _ _ q45 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q52 :);
     have q64 := (Tropic.Lin.ofGood _ _ true q13 true _ _ q35 (Mist.Rule.bridge_lr q6 q5 false q51 q50) :); have q73 := (fun (q71 : Tropic.Good Mist.kit true true q5) => Mist.Rule.bridge_pn q6 q15 false q49 (@And.left _ _
     (@Mist.Abs.basic _ _ _ q8)) (Mist.Rule.bridge_nn q6 q5 true q51 q71) :); have q76 := (fun (q55 : ¬DFunLike.coe (World.v w) q4 ≤ DFunLike.coe (World.v w) (DFunLike.coe (slope t) (G i) - q4)) => have q61 := (Tropic.Op.orElim _ _
     (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ _ _ q4 qi2))) q55 :); have q62 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q11 q5)) (Tropic.Op.eqSub Mist.kit q11 q5) q61 :);
     have q63 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q12 (Real.log q5)) false (Mist.Rule.bridge_eq _ _ q62) :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) q64
     (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Lin.ofGood _ _ _ q13 _ _ _ q57 q63) :); have q66 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q13 _ q60) _ q65 :); have q74 := (Mist.Rule.bridge_np q11 q5 false
     (Tropic.Step.of_zero _ _ false q62) q73 :); (Tropic.Lin.finish Mist.kit q18 true q13 true (Tropic.Pack.spot (Nat.pow 17 10)) (Tropic.spot_intro Mist.kit q18 10 q13 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
     (Nat.pow 17 10)) (Tropic.Pack.spot (Nat.pow 17 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 12)) (Tropic.Pack.spot (Nat.pow 17 9)))
     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 11))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 8))) (Tropic.Pack.spot (Nat.pow 17 12)))) q66 0 (@Tropic.checked _ q18 _ 17 rfl rfl)
     (Mist.Rule.bridge_s q6 q11 false q70 q74) :) :); have q77 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 q14)) (Tropic.Op.leSub Mist.kit q5 q14) (Classical.byContradiction q76) :); have q80 := (fun
     (q54 : Tropic.Good Mist.kit true true q14) => have q78 := (Mist.Rule.bridge_nn q6 q5 true q51 (Mist.Rule.bridge_nn q5 q14 true q77 q54) :); (Mist.Rule.bridge_pn q6 q15 false q49 (@And.left _ _ (@Mist.Abs.basic _ _ _ q8)) q78 :) :);
     have q82 := (Tropic.Lin.ofGood _ _ true q10 true _ _ q38 (Mist.Rule.bridge_lr q14 B false q81 q80) :); have q83 := (Tropic.Lin.ofGood _ _ true q10 true _ _ q42 (Mist.Rule.bridge_lr q5 q14 false q77 q73) :);
     have q84 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))) q82 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15))) q83 :); have q92 := (fun (q89 : Tropic.Good Mist.kit true true B) =>
     have q90 := (Mist.Rule.bridge_nn q5 q14 true q77 (Mist.Rule.bridge_nn q14 B true q81 q89) :); (Mist.Rule.bridge_pn q6 q15 false q49 (@And.left _ _ (@Mist.Abs.basic _ _ _ q8)) (Mist.Rule.bridge_nn q6 q5 true q51 q90) :) :);
     (Tropic.Lin.finish Mist.kit q18 true q10 true (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.spot_intro Mist.kit q18 6 q10 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 8)) (Tropic.Pack.spot (Nat.pow 17 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 13)) (Tropic.Pack.spot
        (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 14))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 15)) (Tropic.Pack.spot (Nat.pow 17 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 9)))))) (Tropic.Pack.swap
        (Tropic.Pack.spot (Nat.pow 17 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 15))))) (Tropic.Lin.plus _ _ _ _ _ q53 _ q84) 0
        (@Tropic.checked _ q18 _ 17 rfl rfl) (Mist.Rule.bridge_s q6 B false q88 q92) :)
   have q95 := @Iff.mpr (q5 < 1) _ (Tropic.Op.ltNot Mist.kit q5 q6) q94
   have q103 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q18 16 q17 17 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q18 17 q16 17 rfl rfl) _ _ q20 (Tropic.Op.subRow Mist.kit (Real.log q6) q16)
   have q104 := Tropic.spot_intro Mist.kit q18 18 (Tropic.Op.sub Mist.kit q16 (Real.log q3)) 17 rfl rfl
   have q105 := Tropic.Lin.radd _ _ _ _ q104 _ _ q24 _ _ (Tropic.spot_intro Mist.kit q18 17 q16 17 rfl rfl) (Tropic.Op.subRow Mist.kit q16 (Real.log q3))
   have q106 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q103) _ (Tropic.Lin.rzNeg _ _ _ q105)
   have q107 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q27 _ _ q24 _ _ q20 q28) _ q106
   have q124 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q9 B)) (Tropic.Op.leSub Mist.kit q9 B) h₀
   have q133 := fun (q1 : ¬(q3 < 1 ∧ q5 < 1)) => have q97 := (fun (q33 : ¬Tropic.Op.le Mist.kit q6 q3) => have q96 := (@Iff.mpr (q3 < 1) _ (Tropic.Op.ltNot Mist.kit q3 q6) q33 :); (q1 (And.intro q96 q95) :) :); have q98 := (@Iff.mp _
     (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q3)) (Tropic.Op.leSub Mist.kit q6 q3) (Classical.byContradiction q97) :); have q99 := (Tropic.Lin.ofGood _ _ true q10 true _ _ q27 (Mist.Rule.bridge_lr q6 q3 false q98 q50) :);
     have q100 := (Tropic.Lin.plus _ _ _ _ _ q32 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q99 :); have q111 := (Tropic.Lin.ofGood _ _ true q17 true _ _ q27 (Mist.Rule.bridge_lr q6 q3 false q98 q50) :); have q116 := (fun
     (q114 : Tropic.Good Mist.kit true true q3) => Mist.Rule.bridge_pn q6 q15 false q49 (@And.left _ _ (@Mist.Abs.basic _ _ _ q8)) (Mist.Rule.bridge_nn q6 q3 true q98 q114) :); have q119 := (fun (q102 : ¬DFunLike.coe
     (World.v w) q2 ≤ DFunLike.coe (World.v w) (q8 - q2)) => have q108 := (Tropic.Op.orElim _ _ (@And.left _ _ (@And.right _ _ (@Mist.Ultra.sub _ _ _ q8 q2 qi2))) q102 :); have q109 := (@Iff.mp _ (Tropic.Good Mist.kit false false
     (Tropic.Op.sub Mist.kit q15 q3)) (Tropic.Op.eqSub Mist.kit q15 q3) q108 :); have q110 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit q16 (Real.log q3)) false (Mist.Rule.bridge_eq _ _ q109) :);
     have q112 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0))) q111 (Tropic.Pack.spot (Nat.pow 17 18)) (Tropic.Lin.ofGood _ _ _ q17 _ _ _ q104 q110) :); have q113 := (Tropic.Lin.plus _ _ _ _ _
     (Tropic.Lin.ofZero _ _ true q17 _ q107) _ q112 :); have q117 := (Mist.Rule.bridge_np q15 q3 false (Tropic.Step.of_zero _ _ false q109) q116 :); (Tropic.Lin.finish Mist.kit q18 true q17 true (Tropic.Pack.spot (Nat.pow 17 16))
     (Tropic.spot_intro Mist.kit q18 16 q17 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot
     (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 16)) (Tropic.Pack.spot (Nat.pow 17 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2))))) (Tropic.Pack.swap
     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 18)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 17))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 0)))
     (Tropic.Pack.spot (Nat.pow 17 18)))) q113 0 (@Tropic.checked _ q18 _ 17 rfl rfl) (Mist.Rule.bridge_s q6 q15 false q49 q117) :) :); have q120 := (@Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q9))
     (Tropic.Op.leSub Mist.kit q3 q9) (Classical.byContradiction q119) :); have q123 := (fun (q101 : Tropic.Good Mist.kit true true q9) => have q121 := (Mist.Rule.bridge_nn q6 q3 true q98 (Mist.Rule.bridge_nn q3 q9 true q120 q101) :);
     (Mist.Rule.bridge_pn q6 q15 false q49 (@And.left _ _ (@Mist.Abs.basic _ _ _ q8)) q121 :) :); have q125 := (Tropic.Lin.ofGood _ _ true q10 true _ _ q29 (Mist.Rule.bridge_lr q9 B false q124 q123) :);
     have q126 := (Tropic.Lin.ofGood _ _ true q10 true _ _ q22 (Mist.Rule.bridge_lr q3 q9 false q120 q116) :); have q127 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) q125 (Tropic.Pack.swap
     (Tropic.Pack.spot (Nat.pow 17 7))) q126 :); have q131 := (fun (q128 : Tropic.Good Mist.kit true true B) => have q129 := (Mist.Rule.bridge_nn q3 q9 true q120 (Mist.Rule.bridge_nn q9 B true q124 q128) :);
     (Mist.Rule.bridge_pn q6 q15 false q49 (@And.left _ _ (@Mist.Abs.basic _ _ _ q8)) (Mist.Rule.bridge_nn q6 q3 true q98 q129) :) :);
     (Tropic.Lin.finish Mist.kit q18 true q10 true (Tropic.Pack.spot (Nat.pow 17 6)) (@Tropic.spot_intro _ _ 6 _ 17 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
        (Tropic.Pack.spot (Nat.pow 17 0)) (Tropic.Pack.spot (Nat.pow 17 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 3)) (Tropic.Pack.spot (Nat.pow 17 4)))
        (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 6)) (Tropic.Pack.spot (Nat.pow 17 4))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 17 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 17 7)) (Tropic.Pack.spot (Nat.pow 17 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 1)))))) (Tropic.Pack.swap (Tropic.Pack.spot
        (Nat.pow 17 0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 17 7))))) (Tropic.Lin.plus _ _ _ _ _ q100 _ q127) 0 (@Tropic.checked _ q18 _ 17 rfl rfl)
        (Mist.Rule.bridge_s q6 B false q88 q131) :)
   exact Classical.byContradiction q133)

lemma detects (h : Sharp w F) (hz : ∀ i, constantCoeff (F i) = 0)
    {t : ι → ℂ} (ht : t ≠ 0) :
    ∃ i, w.sup t ≤ w.v (slope t (F i)) := by
  have : Nonempty ι := (Function.ne_iff.mp ht).nonempty
  obtain ⟨j,hj⟩ := w.exists_eq_sup t
  have hp := w.sup_pos.mpr ht
  by_contra! hall
  apply h ((t j)⁻¹ • t) (by rw [World.sup_smul, map_inv₀, hj, inv_mul_cancel₀ hp.ne'])
  intro i
  rw [hz, slope_smul, map_mul, map_inv₀, hj]
  exact ⟨by simp, (inv_mul_lt_one₀ hp).mpr (hall i)⟩

lemma injective (h : Sharp w F) (hz : ∀ i, constantCoeff (F i) = 0)
    (t : ι → ℂ) (hs : ∀ i, slope t (F i) = 0) :
    t = 0 := by
  by_contra ht
  obtain ⟨i,hi⟩ := h.detects hz ht
  rw [hs i, map_zero] at hi
  exact (w.sup_pos.mpr ht).not_ge hi

lemma isolated [Mist.Ultra w.v] (h : Sharp w F) (hz : ∀ i, constantCoeff (F i) = 0)
    (hb : ∀ i d, w.v (coeff d (F i)) ≤ 1)
    {t : ι → ℂ} (ht : w.sup t < 1) (hs : ∀ i, w.Sums (F i) t 0) :
    t = 0 := by
  by_contra hn
  obtain ⟨i,hi⟩ := h.detects hz hn
  have hq := sums_slope (hs i) (hb i) ht.le
  rw [hz, zero_add, zero_sub, w.v.map_neg] at hq
  rw [sq] at hq
  exact (mul_lt_of_lt_one_right (w.sup_pos.mpr hn) ht).not_ge (hi.trans hq)

end Sharp
end SAV.Mark
