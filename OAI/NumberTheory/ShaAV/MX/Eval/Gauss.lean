-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.Analytic.Gauss
public import OAI.NumberTheory.ShaAV.Disc.Eval
public import Mathlib.RingTheory.MvPowerSeries.Rename

/-!
# Gauss bound helpers for coefficient estimates

Convenience bounds for polynomials and ratios. We specify the
*reciprocal* of a (common) radius, to minimize division.
-/

public section

namespace SAV.MX

open OAI.NumberTheory.RankCircuits EC MvPowerSeries

variable {σ τ : Type*} [Finite σ] {w : World}
variable {R S B M : ℝ} {F G H : MvPowerSeries σ ℂ}

lemma gauss_homogeneous {ι : Type*} {P : MvPolynomial ι ℂ} {n : ℕ}
    {r : σ → ℝ} {x : ι → MvPowerSeries σ ℂ}
    (hP : P.IsHomogeneous n) (hB : 0 ≤ B)
    (hc : ∀ d, w.v (P.coeff d) ≤ M) (hx : ∀ i, w.Gauss r (x i) B) :
    w.Gauss r (MvPolynomial.aeval x P)
      (w.loss P.support.card * M * B ^ n) :=
  (w.hasSeries_aeval P fun i => (hx i).converges.hasSeries).gauss fun _ hy =>
    w.v_eval_le_of_isHomogeneous hP hB hc fun i => (hx i).bound _ hy

/-- Sup bound with reciprocal radius parameter. -/
abbrev Control (w : World) (R : ℝ) (F : MvPowerSeries σ ℂ) (B : ℝ) :=
  w.Gauss (fun _ => R⁻¹) F B

namespace Control

omit [Finite σ] in
lemma relax (h : Control w R F B) (hR : 0 < R) (hle : R ≤ S) :
    Control w S F B :=
  h.restrict fun _ => inv_anti₀ hR hle

lemma rename [Finite τ] (h : Control w R F B) (hR : 0 < R) (f : σ → τ) :
    Control w R (rename f F) B := by
  rw [rename_eq_subst]
  exact h.subst (fun i => w.gauss_X _ (f i)) (fun _ => inv_pos.mpr hR)
    (by simp)

private lemma lower (h : Control w R F B) (hR : 0 < R)
    (hB : 1 ≤ B) (hM : 1 ≤ M) :
    Control w (R * (w.loss 2 * B * M)) (F - C (constantCoeff F)) M⁻¹ := by
  have hc : w.v (constantCoeff F) ≤ B := by
    simpa using h.coeff_uniform (inv_pos.mpr hR) 0
  have hsub := h.sub ((w.gauss_C _ _).mono hc)
  rw [max_self] at hsub
  have ha : 1 ≤ w.loss 2 * B * M := by (set_option backward.isDefEq.respectTransparency false in
                                        have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                        let q3 := World.loss w 2
                                        let q4 : ℝ := Tropic.Step.one Mist.kit
                                        have q5 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q4)
                                        let q6 : ℝ := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q4)
                                        let q7 : ℝ := Tropic.Op.mul Mist.kit q3 B
                                        let q8 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log B)) (Real.log q7)
                                        let q9 : ℝ := Tropic.Op.mul Mist.kit q7 M
                                        let q10 := Real.log q9
                                        let q11 : ℝ := Tropic.Op.sub Mist.kit (Real.log q4) q10
                                        let q12 : (Tropic.Basis Mist.kit) := { base := 9610692967, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 100000
                                                                                 (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Mist.Rule.scale 69314 q4) (Tropic.fork Mist.kit 3
                                                                                 (fun h => q4) fun h => q6))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Mist.Rule.scale 69315 q4) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                 Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q4)) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                                                 (Real.log (Mist.Rule.nat 2)))) (Tropic.fork Mist.kit 8 (fun h => Real.log q3) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                                                 (Real.log q4)) fun h => Real.log q4)))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Real.log B) fun h =>
                                          Tropic.Op.add Mist.kit (Real.log q3) (Real.log B)) (Tropic.fork Mist.kit 13 (fun h => q8) (Tropic.fork Mist.kit 14 (fun h => Real.log q7) fun h => Real.log M))) (Tropic.fork Mist.kit 18
                                          (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log M)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7)
                                          (Real.log M)) q10) fun h => q10)) (Tropic.fork Mist.kit 19 (fun h => q11) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log B)) fun h => Tropic.Op.sub Mist.kit
                                          (Real.log q4) (Real.log M))))) }
                                        have q13 := Tropic.spot_intro Mist.kit q12 4 q6 9610692967 rfl rfl
                                        have q14 := Tropic.spot_intro Mist.kit q12 2 (Mist.Rule.scale 69314 q4) 9610692967 rfl rfl
                                        have q15 := Tropic.spot_intro Mist.kit q12 0 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 9610692967 rfl rfl
                                        have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q5)
                                        have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 9610692967 rfl rfl) 1 69314
                                          (@Mist.Rule.scale_row _ 69314)) 69315) _ (Tropic.Lin.rzTimes _ _ _ q16 69315)
                                        have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 9610692967 rfl rfl) 1 100000
                                          (@Mist.Rule.scale_row _ 100000))) _ q17
                                        have q19 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.rscale _ q12 _ _ (@Tropic.spot_intro _ q12 5 _ 9610692967 rfl rfl) q4 _
                                          (@Tropic.spot_intro _ q12 3 q4 9610692967 rfl rfl) 1 69315 (@Mist.Rule.scale_row q4 69315))) 69314
                                        have q20 := Tropic.spot_intro Mist.kit q12 5 (Mist.Rule.scale 69315 q4) 9610692967 rfl rfl
                                        have q21 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q4)
                                        have q22 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 6 _ 9610692967 rfl rfl) _ _ q20 _ _ q15 q21
                                        have q23 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzTimes _ _ _ q22 69314)
                                        have q24 := Tropic.spot_intro Mist.kit q12 1 (Real.log (Mist.Rule.nat 2)) 9610692967 rfl rfl
                                        have q25 := Tropic.spot_intro Mist.kit q12 8 (Real.log q3) 9610692967 rfl rfl
                                        have q26 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log (Mist.Rule.nat 2))
                                        have q27 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 7 _ 9610692967 rfl rfl) _ _ q24 _ _ q25 q26
                                        have q28 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) 100000
                                        have q29 := Tropic.spot_intro Mist.kit q12 10 (Real.log q4) 9610692967 rfl rfl
                                        have q30 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q4)
                                        have q31 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 9 _ 9610692967 rfl rfl) _ _ q29 _ _ q25 q30
                                        have q32 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzTimes _ _ _ q31 100000)
                                        have q33 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q32)
                                        have q34 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
                                        have q35 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q29 q34) 100000
                                        have q36 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q33) _ q35
                                        have q37 := Tropic.Lin.ofGood _ _ true q6 true _ _ (@Tropic.spot_intro _ q12 6 _ 9610692967 rfl rfl) (@Tropic.Step.sign_cover _ _ Mist.Rule.log_two_upper)
                                        have q38 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 6))) q37 69314
                                        have q40 := Tropic.spot_intro Mist.kit q12 19 q11 9610692967 rfl rfl
                                        have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.radd _ q12 _ _ q25 _ _ (@Tropic.spot_intro _ q12 11 _ 9610692967 rfl rfl) _ _
                                          (@Tropic.spot_intro _ q12 12 _ 9610692967 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q12 q8 _ (@Tropic.spot_intro _ q12 13 q8 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q12 14 _ 9610692967 rfl rfl) _ _
                                          (@Tropic.spot_intro _ q12 12 _ 9610692967 rfl rfl) (@Tropic.Op.subRow _ _ _))
                                        have q42 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q12 _ _ (@Tropic.spot_intro _ q12 14 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q12 15 _ 9610692967 rfl rfl) _ _
                                          (@Tropic.spot_intro _ q12 16 _ 9610692967 rfl rfl) rfl)
                                        have q43 := Tropic.spot_intro Mist.kit q12 18 q10 9610692967 rfl rfl
                                        have q44 := Tropic.spot_intro Mist.kit q12 17 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log M)) q10) 9610692967 rfl rfl
                                        have q45 := Tropic.spot_intro Mist.kit q12 16 (Tropic.Op.add Mist.kit (Real.log q7) (Real.log M)) 9610692967 rfl rfl
                                        have q46 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log M)) q10
                                        have q47 := Tropic.Lin.rzPlus _ _ _ q42 _ (Tropic.Lin.radd _ _ _ _ q44 _ _ q43 _ _ q45 q46)
                                        have q48 := Tropic.spot_intro Mist.kit q12 20 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log B)) 9610692967 rfl rfl
                                        have q49 := Tropic.spot_intro Mist.kit q12 11 (Real.log B) 9610692967 rfl rfl
                                        have q50 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log B)
                                        have q51 := Tropic.Lin.radd _ _ _ _ q40 _ _ q43 _ _ q29 (Tropic.Op.subRow Mist.kit (Real.log q4) q10)
                                        have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q51) _ (Tropic.Lin.radd _ _ _ _ q48 _ _ q49 _ _ q29 q50)
                                        have q53 := Tropic.spot_intro Mist.kit q12 21 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log M)) 9610692967 rfl rfl
                                        have q54 := Tropic.spot_intro Mist.kit q12 15 (Real.log M) 9610692967 rfl rfl
                                        have q55 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log M)
                                        have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q53 _ _ q54 _ _ q29 q55) _ (@Tropic.Lin.rzNeg _ q12 _ q31)
                                        have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q41 _ q47) _ (Tropic.Lin.rzPlus _ _ _ q52 _ q56)
                                        have q58 := Tropic.spot_intro Mist.kit q12 13 q8 9610692967 rfl rfl
                                        have q65 := @Iff.mp (1 ≤ B) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 B)) (Tropic.Op.leSub Mist.kit q4 B) hB
                                        have q67 := fun (q64 : Tropic.Good Mist.kit false false B) => have q66 := (Mist.Rule.bridge_nn q4 B true q65 (Tropic.Step.of_zero Mist.kit B true q64) :); (Tropic.Step.pos_one _ q66 :)
                                        have q71 := @Iff.mp (1 ≤ M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 M)) (Tropic.Op.leSub Mist.kit q4 M) hM
                                        have q73 := fun (q70 : Tropic.Good Mist.kit false false M) => have q72 := (Mist.Rule.bridge_nn q4 M true q71 (Tropic.Step.of_zero Mist.kit M true q70) :); (Tropic.Step.pos_one _ q72 :)
                                        have q78 := Tropic.Step.of_zero Mist.kit (Real.log q4) false Real.log_one
                                        have q79 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 10)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q29 q78) 2
                                        have q80 := Mist.Rule.bridge_lr q4 B false q65 (Tropic.Step.pos_one Mist.kit)
                                        have q81 := Tropic.Lin.plus _ _ _ _ _ q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 20))) (Tropic.Lin.ofGood _ _ true q11 true _ _ q48 q80)
                                        have q82 := Mist.Rule.bridge_lr q4 M false q71 (Tropic.Step.pos_one Mist.kit)
                                        have q83 := Tropic.spot_intro Mist.kit q12 9 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) 9610692967 rfl rfl
                                        have q93 := fun (q91 : ¬Tropic.Good Mist.kit true false q4) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q91)
                                        have q97 := fun (q95 : ¬Tropic.Good Mist.kit true false B) => have q96 := (Mist.Rule.bridge_nn q4 B true q65 (Tropic.Step.sign_cover _ _ q95) :); (Tropic.Step.pos_one _ q96 :)
                                        have q101 := fun (q99 : ¬Tropic.Good Mist.kit true false M) => have q100 := (Mist.Rule.bridge_nn q4 M true q71 (Tropic.Step.sign_cover _ _ q99) :); (Tropic.Step.pos_one _ q100 :)
                                        have q128 := fun (q126 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q126)
                                        have q141 := fun (q1 : ¬1 ≤ q3 * B * M) => have q89 := (fun (q87 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q9)) => have q88 := (@Iff.mpr (1 ≤ q3 * B * M)
                                          (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q9)) (Tropic.Op.leSub Mist.kit q4 q9) q87 :); (q1 q88 :) :); have q106 := (fun (q39 : ¬(q3 = 2 ∧ ¬Mist.Ultra (World.v w))) =>
                                          have q60 := (And.left (@Tropic.Op.orElim _ _ (@World.loss_cases w _) q39) :); have q61 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 q4))
                                          (Tropic.Op.eqSub Mist.kit q3 q4) q60 :); have q63 := (fun (q59 : Tropic.Good Mist.kit false false q3) => Mist.Rule.bridge_np q3 q4 false (Tropic.Step.of_zero _ _ false q61)
                                          (Tropic.Step.pos_one Mist.kit) (Tropic.Step.of_zero Mist.kit q3 true q59) :); have q68 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit q3 B q7 rfl q63 q67) :);
                                          have q69 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q58 (Tropic.Step.of_zero Mist.kit q8 true q68) :); have q74 := (Tropic.Step.prod_nz Mist.kit q7 M q9 (@Eq.refl ℝ q9)
                                          (Tropic.Step.prod_nz Mist.kit q3 B q7 rfl q63 q67) q73 :); have q75 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log M)) q10) true
                                          (Mist.Rule.log_mul _ _ _ rfl q74) :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 13))) q69 (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 9610692967 17))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q44 q75) :); have q77 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q57) _ q76 :);
                                          have q84 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) false (Mist.Rule.bridge_eq _ _ q61) :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 9610692967 21))) (Tropic.Lin.ofGood _ _ true q11 true _ _ q53 q82) (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q83 q84) :);
                                          have q86 := (Tropic.Lin.plus _ _ _ _ _ q77 _ (Tropic.Lin.plus _ _ _ _ _ q81 _ q85) :); have q94 := (Mist.Rule.bridge_nn q3 q4 false (Tropic.Step.of_zero _ _ false q61)
                                          (Classical.byContradiction q93) :); have q98 := (Tropic.Step.prod_sign Mist.kit q3 B q7 (@Eq.refl ℝ q7) false false q94 (Classical.byContradiction q97) :);
                                          have q102 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q98 (Classical.byContradiction q101) :); have q104 := (fun (q90 : Tropic.Good Mist.kit true true q9) => Tropic.Step.prod_nz Mist.kit q7 M q9
                                          (@Eq.refl ℝ q9) (Tropic.Step.prod_nz Mist.kit q3 B q7 rfl q63 q67) q73 (Tropic.Step.sign_zero _ _ q102 q90) :); (Tropic.Lin.finish Mist.kit q12 true q11 true (Tropic.Pack.spot
                                          (Nat.pow 9610692967 19)) q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 9610692967 8)) (Tropic.Pack.spot (Nat.pow 9610692967 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 9610692967 13)) (Tropic.Pack.spot (Nat.pow 9610692967 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 14)) (Tropic.Pack.spot (Nat.pow 9610692967 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16))))) (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 17)) (Tropic.Pack.spot (Nat.pow 9610692967 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16)))))) (Tropic.Pack.plus
                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 19)) (Tropic.Pack.spot (Nat.pow 9610692967 18))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 9610692967 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 20)) (Tropic.Pack.spot (Nat.pow 9610692967 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 9610692967 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 21)) (Tropic.Pack.spot (Nat.pow 9610692967 15))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 9610692967 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Pack.spot (Nat.pow 9610692967 10)))
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 8)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 9610692967 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 10)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 20))))
                                          (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 21))) (Tropic.Pack.spot (Nat.pow 9610692967 9))))) q86 0 (@Tropic.checked _ q12 _ 9610692967 rfl rfl)
                                          (Mist.Rule.bridge_s q4 q9 false q89 q104) :) :); have q107 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3
                                          (Mist.Rule.nat 2)) (And.left (Classical.byContradiction q106)) :); have q108 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log (Mist.Rule.nat 2))) false
                                          (Mist.Rule.bridge_eq _ _ q107) :); have q109 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro _ q12 7 _ 9610692967 rfl rfl) q108 :); have q110 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot
                                          (Nat.pow 9610692967 7)) q109 100000 :); have q114 := (fun (q112 : Tropic.Good Mist.kit false false q3) => Mist.Rule.bridge_np q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q107)
                                          (Mist.Rule.pos_nat 0) (Tropic.Step.of_zero Mist.kit q3 true q112) :); have q115 := (Tropic.Step.prod_nz Mist.kit q3 B q7 rfl q114 q67 :); have q116 := (Tropic.Step.of_zero Mist.kit q8 true
                                          (Mist.Rule.log_mul _ _ _ rfl q115) :); have q117 := (Tropic.Step.prod_nz Mist.kit q7 M q9 (@Eq.refl ℝ q9) q115 q73 :); have q118 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
                                          (Tropic.Op.add Mist.kit (Real.log q7) (Real.log M)) q10) true (Mist.Rule.log_mul _ _ _ rfl q117) :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 9610692967 13))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q58 q116) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 17))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q44 q118) :);
                                          have q120 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q57) _ q119 :); have q129 := (Mist.Rule.bridge_nn q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q107)
                                          (Classical.byContradiction q128) :); have q130 := (Tropic.Step.prod_sign Mist.kit q3 B q7 (@Eq.refl ℝ q7) false false q129 (Classical.byContradiction q97) :);
                                          have q131 := (Tropic.Step.prod_sign _ _ _ _ rfl false _ q130 (Classical.byContradiction q101) :); have q133 := (fun (q125 : Tropic.Good Mist.kit true true q9) => Tropic.Step.prod_nz Mist.kit q7 M q9
                                          (@Eq.refl ℝ q9) q115 q73 (Tropic.Step.sign_zero _ _ q131 q125) :); have q135 := (fun (q111 : Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit q3 q4)) =>
                                          have q121 := (Mist.Rule.bridge_l q3 q4 false q111 (Tropic.Step.pos_one Mist.kit) :); have q122 := (Tropic.Lin.ofGood _ _ true q11 false _ _ q83 q121 :); have q123 := (Tropic.Lin.plus _ _ _ _
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 21))) (Tropic.Lin.ofGood _ _ true q11 true _ _ q53 q82) (Tropic.Pack.spot (Nat.pow 9610692967 9)) q122 :);
                                          have q124 := (Tropic.Lin.plus _ _ _ _ _ q120 _ (Tropic.Lin.plus _ _ _ _ _ q81 _ q123) :); (Tropic.Lin.finish Mist.kit q12 true q11 true (Tropic.Pack.spot (Nat.pow 9610692967 19)) q40
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 8))
                                          (Tropic.Pack.spot (Nat.pow 9610692967 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 13))
                                          (Tropic.Pack.spot (Nat.pow 9610692967 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 9610692967 14)) (Tropic.Pack.spot (Nat.pow 9610692967 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                          (Nat.pow 9610692967 17)) (Tropic.Pack.spot (Nat.pow 9610692967 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 19)) (Tropic.Pack.spot (Nat.pow 9610692967 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10)))))
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 20)) (Tropic.Pack.spot (Nat.pow 9610692967 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10)))))
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 21)) (Tropic.Pack.spot (Nat.pow 9610692967 15))) (Tropic.Pack.swap (Tropic.Pack.spot
                                          (Nat.pow 9610692967 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Pack.swap
                                          (Tropic.Pack.spot (Nat.pow 9610692967 8)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 17)))))
                                          (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 10)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 20)))) (Tropic.Pack.plus
                                          (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 21))) (Tropic.Pack.spot (Nat.pow 9610692967 9))))) q124 0 (@Tropic.checked _ q12 _ 9610692967 rfl rfl)
                                          (Mist.Rule.bridge_s q4 q9 false q89 q133) :) :); have q136 := (Mist.Rule.bridge_np q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q107) (Mist.Rule.pos_nat 0) :);
                                          have q137 := (Mist.Rule.bridge_lr q3 q4 false (Tropic.Step.sign_cover _ _ q135) q136 :); have q138 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 9)))
                                          (Tropic.Lin.ofGood _ _ true q6 true _ _ q83 q137) 100000 :); have q139 := (Tropic.Lin.plus _ _ _ _ _ q38 _ (Tropic.Lin.plus _ _ _ _ _ q110 _ q138) :);
                                          (Tropic.Lin.finish Mist.kit q12 true q6 true (Tropic.Pack.spot (Nat.pow 9610692967 4)) (@Tropic.spot_intro _ _ 4 _ 9610692967 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                             (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                             (Nat.pow 9610692967 1)) 100000)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                             (Tropic.Pack.spot (Nat.pow 9610692967 3)) 69314))) 69315) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 4)) (Tropic.Pack.spot
                                             (Nat.pow 9610692967 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 0))))) 69315))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                             (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 3)) 69315)))) 69314) (Tropic.Pack.times
                                             (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 6)) (Tropic.Pack.spot (Nat.pow 9610692967 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 0)))) 69314))
                                             (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 7)) (Tropic.Pack.spot (Nat.pow 9610692967 1))) (Tropic.Pack.swap
                                             (Tropic.Pack.spot (Nat.pow 9610692967 8))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Pack.spot (Nat.pow 9610692967 10)))
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 8)))) 100000)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))) 100000)) (Tropic.Pack.plus
                                             (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 6))) 69314) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 7)) 100000) (Tropic.Pack.times
                                             (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 9))) 100000)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q139) 69314 (@Tropic.checked _ q12 _ 9610692967 rfl rfl) Mist.Rule.log_two_lower :)
                                        exact Classical.byContradiction q141)
  have hsh := hsub.shrink (by simp) (inv_pos.mpr (one_pos.trans_le ha))
    (inv_le_one_of_one_le₀ ha)
  unfold Control
  rw [mul_inv_rev]
  exact hsh.mono (by (set_option backward.isDefEq.respectTransparency false in
                      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                      let q3 : ℝ := Tropic.Op.mul Mist.kit (World.loss w 2) B
                      let q4 : ℝ := Tropic.Op.mul Mist.kit q3 M
                      let q5 : ℝ := Tropic.Op.inv Mist.kit q4
                      let q6 : ℝ := Tropic.Op.mul Mist.kit q5 q3
                      let q7 := Real.log q6
                      let q8 : ℝ := Tropic.Op.inv Mist.kit M
                      let q9 : ℝ := Tropic.Op.sub Mist.kit q7 (Real.log q8)
                      have q10 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h =>
                                                                  Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))
                                                                  (Real.log q4)) (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h => Real.log q5))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit)
                        (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7)) (Tropic.fork Mist.kit 9 (fun h => q7)
                        (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => q9))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q4)) 25 rfl rfl
                      have q11 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h =>
                                                                  Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))
                                                                  (Real.log q4)) (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h => Real.log q5))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit)
                        (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7)) (Tropic.fork Mist.kit 9 (fun h => q7)
                        (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => q9))) }) 4 (Real.log q4) 25 rfl rfl
                      have q12 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h =>
                                                                  Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))
                                                                  (Real.log q4)) (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h => Real.log q5))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit)
                        (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7)) (Tropic.fork Mist.kit 9 (fun h => q7)
                        (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => q9))) }) 2 (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) 25 rfl rfl
                      have q13 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q4)
                      have q14 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 25 rfl rfl) _ _ q11 _ _ (@Tropic.spot_intro _ _ 6 _ 25 rfl rfl) (@Mist.Rule.log_inv q4))
                      have q15 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q13) _ q14
                      have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 25 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 25 rfl rfl) _ _
                        (@Tropic.spot_intro _ _ 2 _ 25 rfl rfl) rfl)) _ q15
                      have q17 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h =>
                                                                  Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))
                                                                  (Real.log q4)) (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h => Real.log q5))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit)
                        (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7)) (Tropic.fork Mist.kit 9 (fun h => q7)
                        (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => q9))) }) 5 (Real.log q5) 25 rfl rfl
                      have q18 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h =>
                                                                  Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))
                                                                  (Real.log q4)) (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h => Real.log q5))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit)
                        (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7)) (Tropic.fork Mist.kit 9 (fun h => q7)
                        (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => q9))) }) 0 (Real.log q3) 25 rfl rfl
                      have q19 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h =>
                                                                  Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))
                                                                  (Real.log q4)) (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h => Real.log q5))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit)
                        (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7)) (Tropic.fork Mist.kit 9 (fun h => q7)
                        (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => q9))) }) 7 (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) 25 rfl rfl
                      have q20 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3))
                      have q21 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h =>
                                                                  Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))
                                                                  (Real.log q4)) (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h => Real.log q5))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit)
                        (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7)) (Tropic.fork Mist.kit 9 (fun h => q7)
                        (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => q9))) }) 8 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7) 25 rfl rfl
                      have q22 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h =>
                                                                  Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))
                                                                  (Real.log q4)) (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h => Real.log q5))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit)
                        (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7)) (Tropic.fork Mist.kit 9 (fun h => q7)
                        (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => q9))) }) 9 q7 25 rfl rfl
                      have q23 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7
                      have q24 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q21 _ _ q22 _ _ q19 q23)
                      have q25 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 q20) _ q24
                      have q26 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h =>
                                                                  Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))
                                                                  (Real.log q4)) (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h => Real.log q5))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit)
                        (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7)) (Tropic.fork Mist.kit 9 (fun h => q7)
                        (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => q9))) }) 10 (Real.log q8) 25 rfl rfl
                      have q27 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h =>
                                                                  Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))
                                                                  (Real.log q4)) (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h => Real.log q5))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit)
                        (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7)) (Tropic.fork Mist.kit 9 (fun h => q7)
                        (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => q9))) }) 1 (Real.log M) 25 rfl rfl
                      have q28 := Tropic.spot_intro Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h =>
                                                                  Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))
                                                                  (Real.log q4)) (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h => Real.log q5))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit)
                        (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7)) (Tropic.fork Mist.kit 9 (fun h => q7)
                        (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => q9))) }) 6 (Tropic.Step.zero Mist.kit) 25 rfl rfl
                      have q29 := Tropic.Lin.radd _ _ _ _ q26 _ _ q27 _ _ q28 (Mist.Rule.log_inv M)
                      have q30 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 11 q9 25 rfl rfl) _ _ q26 _ _ q22 (Tropic.Op.subRow Mist.kit q7 (Real.log q8))
                      have q31 := Tropic.Lin.rzPlus _ _ _ q29 _ (Tropic.Lin.rzNeg _ _ _ q30)
                      have q32 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q31)
                      let q35 : ℝ := Tropic.Op.sub Mist.kit q6 q8
                      have q40 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) M
                      have q41 := @Iff.mp (1 ≤ M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) M)) q40 hM
                      have q43 := fun (q38 : Tropic.Good Mist.kit true true q8) => have q39 := (Iff.mp (Tropic.Step.inv_good Mist.kit M q8 rfl true true) q38 :); have q42 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) M true q41 q39 :);
                        (Tropic.Step.pos_one _ q42 :)
                      have q44 := Tropic.Step.inv_good Mist.kit q4 q5 (@Eq.refl ℝ q5) false false
                      have q59 := fun (q1 : ¬(World.loss w 2 * B * M)⁻¹ * (World.loss w 2 * B) ≤ M⁻¹) => have q37 := (fun (q34 : ¬Tropic.Good Mist.kit true false q35) => have q36 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q35)
                        (Tropic.Op.leSub Mist.kit q6 q8) (Tropic.Step.sign_cover _ _ q34) :); (q1 q36 :) :); have q47 := (fun (q33 : Tropic.Good Mist.kit false false q4) => have q45 := (Tropic.Step.prod_left Mist.kit q5 q3 q6
                        (@Eq.refl ℝ q6) (Iff.mpr q44 q33) :); (Mist.Rule.bridge_np q6 q8 false (Classical.byContradiction q37) q43 (Tropic.Step.of_zero Mist.kit q6 true q45) :) :); have q48 := (Tropic.Step.of_zero Mist.kit
                        (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q4)) true (Mist.Rule.log_mul _ _ _ rfl q47) :); have q51 := (fun (q49 : Tropic.Good Mist.kit false false q6) =>
                        Mist.Rule.bridge_np q6 q8 false (Classical.byContradiction q37) q43 (Tropic.Step.of_zero Mist.kit q6 true q49) :); have q52 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                        (Real.log q5) (Real.log q3)) q7) false (Mist.Rule.log_mul _ _ _ rfl q51) :); have q53 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q10 q48)
                        (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q21 q52) :); have q54 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q32) _ q53 :); have q57 := (fun
                        (q55 : Tropic.Good Mist.kit true true q35) => q1 (@Iff.mpr _ _ (Tropic.Op.leSub Mist.kit q6 q8) q55) :);
                        (Tropic.Lin.finish Mist.kit ({ base := 25, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h =>
                                                         Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q4))
                                                         (Tropic.fork Mist.kit 4 (fun h => Real.log q4) fun h => Real.log q5))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Step.zero Mist.kit) (Tropic.fork Mist.kit 7
                           (fun h => Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q5) (Real.log q3)) q7)) (Tropic.fork Mist.kit 9 (fun h => q7)
                           (Tropic.fork Mist.kit 10 (fun h => Real.log q8) fun h => q9))) }) true q9 true (Tropic.Pack.spot (Nat.pow 25 11)) (@Tropic.spot_intro _ _ 11 _ 25 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 0)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2))))) (Tropic.Pack.plus (Tropic.Pack.plus
                           (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 3)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                           (Nat.pow 25 5)) (Tropic.Pack.spot (Nat.pow 25 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 5))
                           (Tropic.Pack.spot (Nat.pow 25 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 8)) (Tropic.Pack.spot (Nat.pow 25 9)))
                           (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 10)) (Tropic.Pack.spot (Nat.pow 25 1))) (Tropic.Pack.swap
                           (Tropic.Pack.spot (Nat.pow 25 6)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 25 11)) (Tropic.Pack.spot (Nat.pow 25 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                           (Nat.pow 25 9)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 25 3))) (Tropic.Pack.spot (Nat.pow 25 8)))) q54 0 (@Tropic.checked _ _ _ 25 rfl rfl) (Mist.Rule.bridge_s q6 q8 false q57 q43) :)
                      exact Classical.byContradiction q59))

lemma sharpen (h : Control w R F B) (hR : 0 < R)
    (hB : 1 ≤ B) (hc : w.v (constantCoeff F) ≤ 1) :
    Control w (R * (w.loss 2 * B)) F (w.loss 2) := by
  have h' := h.lower hR hB (le_refl (1 : ℝ))
  rw [mul_one, inv_one] at h'
  simpa only [sub_add_cancel, max_self, mul_one] using
    h'.add ((w.gauss_C _ _).mono hc)

lemma reciprocal (h : Control w R F B) (hR : 0 < R)
    (hB : 1 ≤ B) (hM : 1 ≤ M) (hc : M⁻¹ ≤ w.v (constantCoeff F))
    (hs : R * (w.loss 2 ^ 2 * B * M) ≤ S) :
    Control w S F⁻¹ (w.loss 2 * M) := by
  have h' := h.lower hR hB (M := w.loss 2 * M) (by (set_option backward.isDefEq.respectTransparency false in
                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    let q3 := World.loss w 2
                                                    let q4 : ℝ := Tropic.Step.one Mist.kit
                                                    have q5 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q4)
                                                    let q6 : ℝ := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q4)
                                                    let q7 : ℝ := Tropic.Op.mul Mist.kit q3 M
                                                    let q8 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q7)
                                                    let q9 : ℝ := Tropic.Op.sub Mist.kit (Real.log q4) (Real.log q7)
                                                    let q10 : (Tropic.Basis Mist.kit) := { base := 9610692967, env := Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                             Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h =>
                                                                                             Mist.Rule.scale 69314 q4) fun h => q4)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q6) fun h => Mist.Rule.scale 69315 q4)
                                                                                             (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q4)) fun h =>
                                                                                             Tropic.Op.sub Mist.kit (Real.log q3) (Real.log (Mist.Rule.nat 2))))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8
                                                      (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) (Tropic.fork Mist.kit 10 (fun h => Real.log q4) fun h => Real.log M)) (Tropic.fork Mist.kit 13
                                                      (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) fun h => q8) (Tropic.fork Mist.kit 14 (fun h => Real.log q7) (Tropic.fork Mist.kit 15 (fun h => q9)
                                                      fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log M))))) }
                                                    have q11 := Tropic.spot_intro Mist.kit q10 4 q6 9610692967 rfl rfl
                                                    have q12 := Tropic.spot_intro Mist.kit q10 2 (Mist.Rule.scale 69314 q4) 9610692967 rfl rfl
                                                    have q13 := Tropic.spot_intro Mist.kit q10 0 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 9610692967 rfl rfl
                                                    have q14 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q11 _ _ q12 _ _ q13 q5)
                                                    have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 9610692967 rfl rfl) _ _
                                                      (@Tropic.spot_intro _ _ 3 _ 9610692967 rfl rfl) 1 69314 (@Mist.Rule.scale_row _ 69314)) 69315) _ (Tropic.Lin.rzTimes _ _ _ q14 69315)
                                                    have q16 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9610692967 rfl rfl) _ _
                                                      (@Tropic.spot_intro _ _ 1 _ 9610692967 rfl rfl) 1 100000 (@Mist.Rule.scale_row _ 100000))) _ q15
                                                    have q17 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q10 _ (@Tropic.Lin.rscale _ q10 _ _ (@Tropic.spot_intro _ q10 5 _ 9610692967 rfl rfl) q4 _
                                                      (@Tropic.spot_intro _ q10 3 q4 9610692967 rfl rfl) 1 69315 (@Mist.Rule.scale_row q4 69315))) 69314
                                                    have q18 := Tropic.spot_intro Mist.kit q10 5 (Mist.Rule.scale 69315 q4) 9610692967 rfl rfl
                                                    have q19 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q4)
                                                    have q20 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q10 6 _ 9610692967 rfl rfl) _ _ q18 _ _ q13 q19
                                                    have q21 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.rzTimes _ _ _ q20 69314)
                                                    have q22 := Tropic.spot_intro Mist.kit q10 1 (Real.log (Mist.Rule.nat 2)) 9610692967 rfl rfl
                                                    have q23 := Tropic.spot_intro Mist.kit q10 8 (Real.log q3) 9610692967 rfl rfl
                                                    have q24 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log (Mist.Rule.nat 2))
                                                    have q25 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q10 7 _ 9610692967 rfl rfl) _ _ q22 _ _ q23 q24
                                                    have q26 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) 100000
                                                    have q27 := Tropic.spot_intro Mist.kit q10 10 (Real.log q4) 9610692967 rfl rfl
                                                    have q28 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q4)
                                                    have q29 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q10 9 _ 9610692967 rfl rfl) _ _ q27 _ _ q23 q28
                                                    have q30 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.rzTimes _ _ _ q29 100000)
                                                    have q31 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzPlus _ _ _ q21 _ q30)
                                                    have q32 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
                                                    have q33 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q27 q32) 100000
                                                    have q34 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q31) _ q33
                                                    have q35 := Tropic.Lin.ofGood _ _ true q6 true _ _ (@Tropic.spot_intro _ q10 6 _ 9610692967 rfl rfl) (@Tropic.Step.sign_cover _ _ Mist.Rule.log_two_upper)
                                                    have q36 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 6))) q35 69314
                                                    have q38 := Tropic.spot_intro Mist.kit q10 15 q9 9610692967 rfl rfl
                                                    have q39 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q10 _ (@Tropic.Lin.radd _ q10 _ _ q23 _ _ (@Tropic.spot_intro _ q10 11 _ 9610692967 rfl rfl) _ _
                                                      (@Tropic.spot_intro _ q10 12 _ 9610692967 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q10 q8 _ (@Tropic.spot_intro _ q10 13 q8 9610692967 rfl rfl) _ _
                                                      (@Tropic.spot_intro _ q10 14 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q10 12 _ 9610692967 rfl rfl) (@Tropic.Op.subRow _ _ _))
                                                    have q40 := Tropic.spot_intro Mist.kit q10 14 (Real.log q7) 9610692967 rfl rfl
                                                    have q41 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log q7)
                                                    have q42 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q38 _ _ q40 _ _ q27 q41)
                                                    have q43 := Tropic.spot_intro Mist.kit q10 16 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log M)) 9610692967 rfl rfl
                                                    have q44 := Tropic.spot_intro Mist.kit q10 11 (Real.log M) 9610692967 rfl rfl
                                                    have q45 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log M)
                                                    have q46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q43 _ _ q44 _ _ q27 q45) _ (@Tropic.Lin.rzNeg _ q10 _ q29)
                                                    have q47 := Tropic.Lin.rzPlus _ _ _ q39 _ (Tropic.Lin.rzPlus _ _ _ q42 _ q46)
                                                    have q48 := Tropic.spot_intro Mist.kit q10 13 q8 9610692967 rfl rfl
                                                    have q55 := @Iff.mp (1 ≤ M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 M)) (Tropic.Op.leSub Mist.kit q4 M) hM
                                                    have q57 := fun (q54 : Tropic.Good Mist.kit false false M) => have q56 := (Mist.Rule.bridge_nn q4 M true q55 (Tropic.Step.of_zero Mist.kit M true q54) :); (Tropic.Step.pos_one _ q56 :)
                                                    have q61 := Tropic.Step.of_zero Mist.kit (Real.log q4) false Real.log_one
                                                    have q62 := Mist.Rule.bridge_lr q4 M false q55 (Tropic.Step.pos_one Mist.kit)
                                                    have q63 := Tropic.spot_intro Mist.kit q10 9 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) 9610692967 rfl rfl
                                                    have q73 := fun (q71 : ¬Tropic.Good Mist.kit true false q4) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q71)
                                                    have q77 := fun (q75 : ¬Tropic.Good Mist.kit true false M) => have q76 := (Mist.Rule.bridge_nn q4 M true q55 (Tropic.Step.sign_cover _ _ q75) :); (Tropic.Step.pos_one _ q76 :)
                                                    have q100 := fun (q98 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q98)
                                                    have q112 := fun (q1 : ¬1 ≤ q3 * M) => have q69 := (fun (q67 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q7)) => have q68 := (@Iff.mpr (1 ≤ q3 * M)
                                                      (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q7)) (Tropic.Op.leSub Mist.kit q4 q7) q67 :); (q1 q68 :) :); have q82 := (fun (q37 : ¬(q3 = 2 ∧ ¬Mist.Ultra (World.v w))) =>
                                                      have q50 := (And.left (@Tropic.Op.orElim _ _ (@World.loss_cases w _) q37) :); have q51 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 q4))
                                                      (Tropic.Op.eqSub Mist.kit q3 q4) q50 :); have q53 := (fun (q49 : Tropic.Good Mist.kit false false q3) => Mist.Rule.bridge_np q3 q4 false (Tropic.Step.of_zero _ _ false q51)
                                                      (Tropic.Step.pos_one Mist.kit) (Tropic.Step.of_zero Mist.kit q3 true q49) :); have q58 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit q3 M q7 rfl q53 q57) :);
                                                      have q59 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q48 (Tropic.Step.of_zero Mist.kit q8 true q58) :); have q60 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q47)
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 13))) q59 :); have q64 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) false
                                                      (Mist.Rule.bridge_eq _ _ q51) :); have q65 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q43 q62)
                                                      (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q63 q64) :); have q66 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 10))
                                                      (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q27 q61) _ q65 :); have q74 := (Mist.Rule.bridge_nn q3 q4 false (Tropic.Step.of_zero _ _ false q51) (Classical.byContradiction q73) :);
                                                      have q78 := (Tropic.Step.prod_sign Mist.kit q3 M q7 (@Eq.refl ℝ q7) false false q74 (Classical.byContradiction q77) :); have q80 := (fun (q70 : Tropic.Good Mist.kit true true q7) =>
                                                      Tropic.Step.prod_nz Mist.kit q3 M q7 rfl q53 q57 (Tropic.Step.sign_zero _ _ q78 q70) :); (Tropic.Lin.finish Mist.kit q10 true q9 true (Tropic.Pack.spot (Nat.pow 9610692967 15)) q38
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 8)) (Tropic.Pack.spot
                                                      (Nat.pow 9610692967 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 13)) (Tropic.Pack.spot
                                                      (Nat.pow 9610692967 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 9610692967 15)) (Tropic.Pack.spot (Nat.pow 9610692967 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 9610692967 16)) (Tropic.Pack.spot (Nat.pow 9610692967 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 8))))))))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 10)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 9610692967 16))) (Tropic.Pack.spot (Nat.pow 9610692967 9))))) (Tropic.Lin.plus _ _ _ _ _ q60 _ q66) 0 (@Tropic.checked _ q10 _ 9610692967 rfl rfl)
                                                      (Mist.Rule.bridge_s q4 q7 false q69 q80) :) :); have q83 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2)))
                                                      (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left (Classical.byContradiction q82)) :); have q84 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log
                                                      (Mist.Rule.nat 2))) false (Mist.Rule.bridge_eq _ _ q83) :); have q85 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro _ q10 7 _ 9610692967 rfl rfl) q84 :);
                                                      have q86 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 7)) q85 100000 :); have q90 := (fun (q88 : Tropic.Good Mist.kit false false q3) => Mist.Rule.bridge_np q3
                                                      (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q83) (Mist.Rule.pos_nat 0) (Tropic.Step.of_zero Mist.kit q3 true q88) :); have q91 := (Mist.Rule.log_mul _ _ _ rfl
                                                      (Tropic.Step.prod_nz Mist.kit q3 M q7 rfl q90 q57) :); have q92 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q48 (Tropic.Step.of_zero Mist.kit q8 true q91) :);
                                                      have q93 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q47) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 13))) q92 :); have q101 := (Mist.Rule.bridge_nn q3
                                                      (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q83) (Classical.byContradiction q100) :); have q102 := (Tropic.Step.prod_sign Mist.kit q3 M q7 (@Eq.refl ℝ q7) false false q101
                                                      (Classical.byContradiction q77) :); have q104 := (fun (q97 : Tropic.Good Mist.kit true true q7) => Tropic.Step.prod_nz Mist.kit q3 M q7 rfl q90 q57
                                                      (Tropic.Step.sign_zero _ _ q102 q97) :); have q106 := (fun (q87 : Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit q3 q4)) => have q94 := (Mist.Rule.bridge_l q3 q4 false q87
                                                      (Tropic.Step.pos_one Mist.kit) :); have q95 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q43 q62)
                                                      (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Lin.ofGood _ _ true q9 false _ _ q63 q94) :); have q96 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 10))
                                                      (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q27 q61) _ q95 :); (Tropic.Lin.finish Mist.kit q10 true q9 true (Tropic.Pack.spot (Nat.pow 9610692967 15)) q38 (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 8)) (Tropic.Pack.spot (Nat.pow 9610692967 11)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 13)) (Tropic.Pack.spot (Nat.pow 9610692967 14)))
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 15))
                                                      (Tropic.Pack.spot (Nat.pow 9610692967 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                      (Nat.pow 9610692967 16)) (Tropic.Pack.spot (Nat.pow 9610692967 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                      (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 8)))))))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 9610692967 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 10)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16)))
                                                      (Tropic.Pack.spot (Nat.pow 9610692967 9))))) (Tropic.Lin.plus _ _ _ _ _ q93 _ q96) 0 (@Tropic.checked _ q10 _ 9610692967 rfl rfl) (Mist.Rule.bridge_s q4 q7 false q69 q104) :) :);
                                                      have q107 := (Mist.Rule.bridge_np q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q83) (Mist.Rule.pos_nat 0) :); have q108 := (Mist.Rule.bridge_lr q3 q4 false
                                                      (Tropic.Step.sign_cover _ _ q106) q107 :); have q109 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 9)))
                                                      (Tropic.Lin.ofGood _ _ true q6 true _ _ q63 q108) 100000 :); have q110 := (Tropic.Lin.plus _ _ _ _ _ q36 _ (Tropic.Lin.plus _ _ _ _ _ q86 _ q109) :);
                                                      (Tropic.Lin.finish Mist.kit q10 true q6 true (Tropic.Pack.spot (Nat.pow 9610692967 4)) (@Tropic.spot_intro _ _ 4 _ 9610692967 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                         (Tropic.Pack.spot (Nat.pow 9610692967 1)) 100000)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 2)) 1)
                                                         (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 3)) 69314))) 69315) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 9610692967 4)) (Tropic.Pack.spot (Nat.pow 9610692967 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 0))))) 69315))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                         (Tropic.Pack.spot (Nat.pow 9610692967 3)) 69315)))) 69314) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 6)) (Tropic.Pack.spot
                                                         (Nat.pow 9610692967 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 0)))) 69314)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 7)) (Tropic.Pack.spot (Nat.pow 9610692967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 8))))) 100000)
                                                         (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                         (Nat.pow 9610692967 8)))) 100000)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 9610692967 6))) 69314) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 7)) 100000) (Tropic.Pack.times (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 9610692967 9))) 100000)))) (Tropic.Lin.plus _ _ _ _ _ q34 _ q110) 69314 (@Tropic.checked _ q10 _ 9610692967 rfl rfl) Mist.Rule.log_two_lower :)
                                                    exact Classical.byContradiction q112))
  have h'' := h'.inv_loss (by (set_option backward.isDefEq.respectTransparency false in
                               have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                               let q3 := World.loss w 2
                               let q5 : ℝ := Tropic.Step.one Mist.kit
                               have q10 := @Iff.mp (1 ≤ M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q5 M)) (Tropic.Op.leSub Mist.kit q5 M) hM
                               have q12 := fun (q9 : Tropic.Good Mist.kit false false M) => have q11 := (Mist.Rule.bridge_nn q5 M true q10 (Tropic.Step.of_zero Mist.kit M true q9) :); (Tropic.Step.pos_one _ q11 :)
                               have q15 := fun (q13 : ¬Tropic.Good Mist.kit true false q5) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q13)
                               have q19 := fun (q17 : ¬Tropic.Good Mist.kit true false M) => have q18 := (Mist.Rule.bridge_nn q5 M true q10 (Tropic.Step.sign_cover _ _ q17) :); (Tropic.Step.pos_one _ q18 :)
                               let q20 : ℝ := Tropic.Op.mul Mist.kit q3 M
                               have q22 := Tropic.Step.inv_good Mist.kit q20 (Tropic.Op.inv Mist.kit q20) (@Eq.refl ℝ (Tropic.Op.inv Mist.kit q20)) true false
                               have q24 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (Tropic.Op.inv Mist.kit q20)
                               have q28 := Tropic.Step.inv_good Mist.kit q20 (Tropic.Op.inv Mist.kit q20) (@Eq.refl ℝ (Tropic.Op.inv Mist.kit q20)) false false
                               have q38 := fun (q36 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q36)
                               have q46 := fun (q1 : ¬0 < (q3 * M)⁻¹) => have q26 := (fun (q23 : ¬Tropic.Good Mist.kit true true (Tropic.Op.inv Mist.kit q20)) => have q25 := (@Iff.mpr (0 < (q3 * M)⁻¹) (¬Tropic.Good Mist.kit true true
                                 (Tropic.Op.inv Mist.kit q20)) q24 q23 :); (q1 q25 :) :); have q33 := (fun (q4 : ¬(q3 = 2 ∧ ¬Mist.Ultra (World.v w))) => have q6 := (And.left (@Tropic.Op.orElim _ _ (@World.loss_cases w _) q4) :);
                                 have q7 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 q5)) (Tropic.Op.eqSub Mist.kit q3 q5) q6 :); have q16 := (Mist.Rule.bridge_nn q3 q5 false
                                 (Tropic.Step.of_zero _ _ false q7) (Classical.byContradiction q15) :); have q21 := (Tropic.Step.prod_sign Mist.kit q3 M q20 (@Eq.refl ℝ q20) false false q16 (Classical.byContradiction q19) :);
                                 have q27 := (Tropic.Step.sign_zero _ _ (Iff.mpr q22 q21) (Classical.byContradiction q26) :); have q30 := (fun (q8 : ¬Tropic.Good Mist.kit false false q3) => Tropic.Step.prod_nz Mist.kit q3 M q20 rfl q8 q12
                                 (Iff.mp q28 q27) :); have q31 := (Tropic.Step.of_zero Mist.kit q3 true (Classical.byContradiction q30) :); (Mist.Rule.bridge_np q3 q5 false (Tropic.Step.of_zero _ _ false q7)
                                 (Tropic.Step.pos_one Mist.kit) q31 :) :); have q34 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2))
                                 (And.left (Classical.byContradiction q33)) :); have q39 := (Mist.Rule.bridge_nn q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q34) (Classical.byContradiction q38) :);
                                 have q40 := (Tropic.Step.prod_sign Mist.kit q3 M q20 (@Eq.refl ℝ q20) false false q39 (Classical.byContradiction q19) :); have q41 := (Tropic.Step.sign_zero _ _ (Iff.mpr q22 q40)
                                 (Classical.byContradiction q26) :); have q43 := (fun (q35 : ¬Tropic.Good Mist.kit false false q3) => Tropic.Step.prod_nz Mist.kit q3 M q20 rfl q35 q12 (Iff.mp q28 q41) :);
                                 have q44 := (Tropic.Step.of_zero Mist.kit q3 true (Classical.byContradiction q43) :); (Mist.Rule.bridge_np q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q34) (Mist.Rule.pos_nat 0) q44 :)
                               exact Classical.byContradiction q46)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                          let q3 := World.loss w 2
                                                                          let q4 := DFunLike.coe (World.v w) (DFunLike.coe constantCoeff F)
                                                                          let q5 : ℝ := Tropic.Op.mul Mist.kit q3 M
                                                                          let q6 : ℝ := Tropic.Op.mul Mist.kit q3 (Tropic.Op.inv Mist.kit q5)
                                                                          let q7 := Real.log q6
                                                                          let q8 : ℝ := Tropic.Op.sub Mist.kit q7 (Real.log q4)
                                                                          have q9 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3)
                                                                                                                     (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)))
                                                                                                                     (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                                                                     (Real.log M)) (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit q5))
                                                                                                                     fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit
                                                                            (Real.log q3) (Real.log (Tropic.Op.inv Mist.kit q5))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log
                                                                            (Tropic.Op.inv Mist.kit q5))) q7) fun h => q7)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q8) fun h => Real.log q4) (Tropic.fork Mist.kit 12
                                                                            (fun h => Real.log (Tropic.Op.inv Mist.kit M)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit M)) (Real.log q4)))) }) 0 (Real.log q3) 29 rfl rfl
                                                                          have q10 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3)
                                                                                                                      (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)))
                                                                                                                      (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                                                                      (Real.log M)) (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit q5))
                                                                                                                      fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit
                                                                            (Real.log q3) (Real.log (Tropic.Op.inv Mist.kit q5))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log
                                                                            (Tropic.Op.inv Mist.kit q5))) q7) fun h => q7)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q8) fun h => Real.log q4) (Tropic.fork Mist.kit 12
                                                                            (fun h => Real.log (Tropic.Op.inv Mist.kit M)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit M)) (Real.log q4)))) }) 1 (Real.log M) 29 rfl rfl
                                                                          have q11 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3)
                                                                                                                      (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)))
                                                                                                                      (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                                                                      (Real.log M)) (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit q5))
                                                                                                                      fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit
                                                                            (Real.log q3) (Real.log (Tropic.Op.inv Mist.kit q5))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log
                                                                            (Tropic.Op.inv Mist.kit q5))) q7) fun h => q7)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q8) fun h => Real.log q4) (Tropic.fork Mist.kit 12
                                                                            (fun h => Real.log (Tropic.Op.inv Mist.kit M)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit M)) (Real.log q4)))) }) 2 (Tropic.Op.add Mist.kit
                                                                            (Real.log q3) (Real.log M)) 29 rfl rfl
                                                                          have q12 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))
                                                                          have q13 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q9 _ _ q10 _ _ q11 q12)
                                                                          have q14 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 4 _ 29 rfl rfl) _ _ q11 (@Tropic.Op.subRow _ _ _)
                                                                          have q15 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 5 _ 29 rfl rfl) _ _
                                                                            (@Tropic.spot_intro _ _ 4 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 6 _ 29 rfl rfl) (@Mist.Rule.log_inv q5))) _ (@Tropic.Lin.radd _ _ _ _ q9 _ _
                                                                            (@Tropic.spot_intro _ _ 5 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ _ 7 _ 29 rfl rfl) rfl)
                                                                          have q16 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q13 _ q14) _ q15
                                                                          have q17 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3)
                                                                                                                      (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)))
                                                                                                                      (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                                                                      (Real.log M)) (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit q5))
                                                                                                                      fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit
                                                                            (Real.log q3) (Real.log (Tropic.Op.inv Mist.kit q5))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log
                                                                            (Tropic.Op.inv Mist.kit q5))) q7) fun h => q7)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q8) fun h => Real.log q4) (Tropic.fork Mist.kit 12
                                                                            (fun h => Real.log (Tropic.Op.inv Mist.kit M)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit M)) (Real.log q4)))) }) 8 (Tropic.Op.sub Mist.kit
                                                                            (Tropic.Op.add Mist.kit (Real.log q3) (Real.log (Tropic.Op.inv Mist.kit q5))) q7) 29 rfl rfl
                                                                          have q18 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3)
                                                                                                                      (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)))
                                                                                                                      (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                                                                      (Real.log M)) (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit q5))
                                                                                                                      fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit
                                                                            (Real.log q3) (Real.log (Tropic.Op.inv Mist.kit q5))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log
                                                                            (Tropic.Op.inv Mist.kit q5))) q7) fun h => q7)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q8) fun h => Real.log q4) (Tropic.fork Mist.kit 12
                                                                            (fun h => Real.log (Tropic.Op.inv Mist.kit M)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit M)) (Real.log q4)))) }) 9 q7 29 rfl rfl
                                                                          have q19 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3)
                                                                                                                      (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)))
                                                                                                                      (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                                                                      (Real.log M)) (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit q5))
                                                                                                                      fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit
                                                                            (Real.log q3) (Real.log (Tropic.Op.inv Mist.kit q5))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log
                                                                            (Tropic.Op.inv Mist.kit q5))) q7) fun h => q7)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q8) fun h => Real.log q4) (Tropic.fork Mist.kit 12
                                                                            (fun h => Real.log (Tropic.Op.inv Mist.kit M)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit M)) (Real.log q4)))) }) 7 (Tropic.Op.add Mist.kit
                                                                            (Real.log q3) (Real.log (Tropic.Op.inv Mist.kit q5))) 29 rfl rfl
                                                                          have q20 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log (Tropic.Op.inv Mist.kit q5))) q7
                                                                          have q21 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 q20)
                                                                          have q22 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3)
                                                                                                                      (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)))
                                                                                                                      (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                                                                      (Real.log M)) (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit q5))
                                                                                                                      fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit
                                                                            (Real.log q3) (Real.log (Tropic.Op.inv Mist.kit q5))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log
                                                                            (Tropic.Op.inv Mist.kit q5))) q7) fun h => q7)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q8) fun h => Real.log q4) (Tropic.fork Mist.kit 12
                                                                            (fun h => Real.log (Tropic.Op.inv Mist.kit M)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit M)) (Real.log q4)))) }) 10 q8 29 rfl rfl
                                                                          have q23 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3)
                                                                                                                      (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)))
                                                                                                                      (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                                                                      (Real.log M)) (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit q5))
                                                                                                                      fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit
                                                                            (Real.log q3) (Real.log (Tropic.Op.inv Mist.kit q5))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log
                                                                            (Tropic.Op.inv Mist.kit q5))) q7) fun h => q7)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q8) fun h => Real.log q4) (Tropic.fork Mist.kit 12
                                                                            (fun h => Real.log (Tropic.Op.inv Mist.kit M)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit M)) (Real.log q4)))) }) 11 (Real.log q4) 29 rfl rfl
                                                                          have q24 := Tropic.Lin.radd _ _ _ _ q22 _ _ q23 _ _ q18 (Tropic.Op.subRow Mist.kit q7 (Real.log q4))
                                                                          have q25 := Tropic.Lin.rzPlus _ _ _ q21 _ (Tropic.Lin.rzNeg _ _ _ q24)
                                                                          have q26 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 12 _ 29 rfl rfl) _ _ q10 _ _ (@Tropic.spot_intro _ _ 6 _ 29 rfl rfl) (Mist.Rule.log_inv M)
                                                                          have q27 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3)
                                                                                                                      (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)))
                                                                                                                      (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                                                                      (Real.log M)) (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit q5))
                                                                                                                      fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit
                                                                            (Real.log q3) (Real.log (Tropic.Op.inv Mist.kit q5))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log
                                                                            (Tropic.Op.inv Mist.kit q5))) q7) fun h => q7)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q8) fun h => Real.log q4) (Tropic.fork Mist.kit 12
                                                                            (fun h => Real.log (Tropic.Op.inv Mist.kit M)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit M)) (Real.log q4)))) }) 13 (Tropic.Op.sub Mist.kit
                                                                            (Real.log (Tropic.Op.inv Mist.kit M)) (Real.log q4)) 29 rfl rfl
                                                                          have q28 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3)
                                                                                                                      (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)))
                                                                                                                      (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                                                                      (Real.log M)) (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit q5))
                                                                                                                      fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit
                                                                            (Real.log q3) (Real.log (Tropic.Op.inv Mist.kit q5))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log
                                                                            (Tropic.Op.inv Mist.kit q5))) q7) fun h => q7)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q8) fun h => Real.log q4) (Tropic.fork Mist.kit 12
                                                                            (fun h => Real.log (Tropic.Op.inv Mist.kit M)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit M)) (Real.log q4)))) }) 12 (Real.log
                                                                            (Tropic.Op.inv Mist.kit M)) 29 rfl rfl
                                                                          have q29 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Op.inv Mist.kit M)) (Real.log q4)
                                                                          have q30 := Tropic.Lin.rzPlus _ _ _ q26 _ (Tropic.Lin.radd _ _ _ _ q27 _ _ q23 _ _ q28 q29)
                                                                          have q31 := Tropic.Lin.rzPlus _ _ _ q16 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q30)
                                                                          have q36 := Tropic.Step.inv_good Mist.kit q5 (Tropic.Op.inv Mist.kit q5) (@Eq.refl ℝ (Tropic.Op.inv Mist.kit q5)) false false
                                                                          have q41 := Tropic.spot_intro Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3)
                                                                                                                      (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)))
                                                                                                                      (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3)
                                                                                                                      (Real.log M)) (Real.log q5)) fun h => Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit q5))
                                                                                                                      fun h => Tropic.Step.zero Mist.kit))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit
                                                                            (Real.log q3) (Real.log (Tropic.Op.inv Mist.kit q5))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log
                                                                            (Tropic.Op.inv Mist.kit q5))) q7) fun h => q7)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q8) fun h => Real.log q4) (Tropic.fork Mist.kit 12
                                                                            (fun h => Real.log (Tropic.Op.inv Mist.kit M)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit M)) (Real.log q4)))) }) 3 (Tropic.Op.sub Mist.kit
                                                                            (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q5)) 29 rfl rfl
                                                                          have q48 := Tropic.Step.inv_good Mist.kit M (Tropic.Op.inv Mist.kit M) rfl true true
                                                                          have q49 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) M
                                                                          have q50 := @Iff.mp (1 ≤ M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) M)) q49 hM
                                                                          have q52 := fun (q47 : Tropic.Good Mist.kit true true (Tropic.Op.inv Mist.kit M)) => have q51 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) M true q50
                                                                            (Iff.mp q48 q47) :); (Tropic.Step.pos_one _ q51 :)
                                                                          have q53 := Tropic.Op.leSub Mist.kit (Tropic.Op.inv Mist.kit M) q4
                                                                          have q54 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Op.inv Mist.kit M) q4)) q53 hc
                                                                          have q55 := Mist.Rule.bridge_lr (Tropic.Op.inv Mist.kit M) q4 false q54 q52
                                                                          have q60 := fun (q57 : Tropic.Good Mist.kit true true q4) => have q58 := (Mist.Rule.bridge_nn (Tropic.Op.inv Mist.kit M) q4 true q54 q57 :);
                                                                            have q59 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) M true q50 (Iff.mp q48 q58) :); (Tropic.Step.pos_one _ q59 :)
                                                                          have q62 := fun (q1 : ¬q3 * (q3 * M)⁻¹ ≤ q4) => have q35 := (fun (q33 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q4)) => have q34 := (@Iff.mpr _
                                                                            (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q6 q4)) (Tropic.Op.leSub Mist.kit q6 q4) q33 :); (q1 q34 :) :); have q39 := (fun
                                                                            (q32 : Tropic.Good Mist.kit false false q5) => have q37 := (Tropic.Step.prod_right _ q3 _ q6 (@Eq.refl ℝ q6) (Iff.mpr q36 q32) :);
                                                                            (Mist.Rule.bridge_pn q6 q4 false q35 (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q6 true q37) :) :);
                                                                            have q40 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q5)) true
                                                                            (Mist.Rule.log_mul _ _ _ rfl q39) :); have q42 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q31) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                            (Nat.pow 29 3))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q41 q40) :); have q45 := (fun (q43 : Tropic.Good Mist.kit false false q6) => Mist.Rule.bridge_pn q6 q4 false q35
                                                                            (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q6 true q43) :); have q46 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
                                                                            (Tropic.Op.add Mist.kit (Real.log q3) (Real.log (Tropic.Op.inv Mist.kit q5))) q7) false (Mist.Rule.log_mul _ _ _ rfl q45) :); have q56 := (Tropic.Lin.plus _ _ _ _
                                                                            (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q17 q46) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))
                                                                            (Tropic.Lin.ofGood _ _ true q8 true _ _ q27 q55) :);
                                                                            (Tropic.Lin.finish Mist.kit ({ base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3)
                                                                                                             (Tropic.fork Mist.kit 1 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log M))) (Tropic.fork Mist.kit 4
                                                                                                             (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q5))
                                                                                                             fun h => Real.log q5) (Tropic.fork Mist.kit 5 (fun h => Real.log (Tropic.Op.inv Mist.kit q5)) fun h => Tropic.Step.zero Mist.kit)))
                                                                                                             (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.add Mist.kit (Real.log q3) (Real.log
                                                                               (Tropic.Op.inv Mist.kit q5))) (Tropic.fork Mist.kit 8 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log
                                                                               (Tropic.Op.inv Mist.kit q5))) q7) fun h => q7)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q8) fun h => Real.log q4) (Tropic.fork Mist.kit 12
                                                                               (fun h => Real.log (Tropic.Op.inv Mist.kit M)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit M)) (Real.log q4)))) }) true q8 true
                                                                               (Tropic.Pack.spot (Nat.pow 29 10)) (@Tropic.spot_intro _ _ 10 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap
                                                                               (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap
                                                                               (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot
                                                                               (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot
                                                                               (Nat.pow 29 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                               (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))))) (Tropic.Pack.swap
                                                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 10)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                               (Nat.pow 29 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap
                                                                               (Tropic.Pack.spot (Nat.pow 29 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 13)) (Tropic.Pack.spot (Nat.pow 29 11))) (Tropic.Pack.swap
                                                                               (Tropic.Pack.spot (Nat.pow 29 12))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8))
                                                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13))))) (Tropic.Lin.plus _ _ _ _ _ q42 _ q56) 0 (@Tropic.checked _ _ _ 29 rfl rfl)
                                                                               (Mist.Rule.bridge_s q6 q4 false q35 q60) :)
                                                                          exact Classical.byContradiction q62))
  rw [inv_inv] at h''
  exact relax h'' (by (set_option backward.isDefEq.respectTransparency false in
                       have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                       let q3 := World.loss w 2
                       let q7 : ℝ := Tropic.Step.one Mist.kit
                       have q13 := @Iff.mp (1 ≤ M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 M)) (Tropic.Op.leSub Mist.kit q7 M) hM
                       have q15 := fun (q12 : Tropic.Good Mist.kit false false M) => have q14 := (Mist.Rule.bridge_nn q7 M true q13 (Tropic.Step.of_zero Mist.kit M true q12) :); (Tropic.Step.pos_one _ q14 :)
                       let q17 : ℝ := Tropic.Op.mul Mist.kit q3 M
                       have q19 := @Iff.mp (1 ≤ B) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 B)) (Tropic.Op.leSub Mist.kit q7 B) hB
                       have q21 := fun (q18 : Tropic.Good Mist.kit false false B) => have q20 := (Mist.Rule.bridge_nn q7 B true q19 (Tropic.Step.of_zero Mist.kit B true q18) :); (Tropic.Step.pos_one _ q20 :)
                       let q22 : ℝ := Tropic.Op.mul Mist.kit q3 B
                       let q25 : ℝ := Tropic.Op.mul Mist.kit q22 q17
                       have q27 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) R
                       have q29 := fun (q26 : Tropic.Good Mist.kit false false R) => @Iff.mp (0 < R) (¬Tropic.Good Mist.kit true true R) q27 hR (Tropic.Step.of_zero Mist.kit R true q26)
                       have q32 := fun (q30 : ¬Tropic.Good Mist.kit true false R) => @Iff.mp (0 < R) (¬Tropic.Good Mist.kit true true R) q27 hR (Tropic.Step.sign_cover _ _ q30)
                       have q35 := fun (q33 : ¬Tropic.Good Mist.kit true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q33)
                       have q39 := fun (q37 : ¬Tropic.Good Mist.kit true false B) => have q38 := (Mist.Rule.bridge_nn q7 B true q19 (Tropic.Step.sign_cover _ _ q37) :); (Tropic.Step.pos_one _ q38 :)
                       have q43 := fun (q41 : ¬Tropic.Good Mist.kit true false M) => have q42 := (Mist.Rule.bridge_nn q7 M true q13 (Tropic.Step.sign_cover _ _ q41) :); (Tropic.Step.pos_one _ q42 :)
                       let q46 : ℝ := Tropic.Op.mul Mist.kit R q25
                       have q49 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) q46
                       have q67 := fun (q65 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q65)
                       have q79 := fun (q1 : ¬0 < R * (q3 * B * (q3 * M))) => have q51 := (fun (q48 : ¬Tropic.Good Mist.kit true true q46) => have q50 := (@Iff.mpr (0 < R * (q3 * B * (q3 * M)))
                         (¬Tropic.Good Mist.kit true true q46) q49 q48 :); (q1 q50 :) :); have q58 := (fun (q5 : ¬(q3 = 2 ∧ ¬Mist.Ultra (World.v w))) => have q8 := (And.left (@Tropic.Op.orElim _ _ (@World.loss_cases w _) q5) :);
                         have q9 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 q7)) (Tropic.Op.eqSub Mist.kit q3 q7) q8 :); have q11 := (fun (q6 : Tropic.Good Mist.kit false false q3) =>
                         Mist.Rule.bridge_np q3 q7 false (Tropic.Step.of_zero _ _ false q9) (Tropic.Step.pos_one Mist.kit) (Tropic.Step.of_zero Mist.kit q3 true q6) :); have q23 := (Tropic.Step.prod_nz Mist.kit q3 B q22 rfl q11 q21 :);
                         have q36 := (Mist.Rule.bridge_nn q3 q7 false (Tropic.Step.of_zero _ _ false q9) (Classical.byContradiction q35) :); have q40 := (Tropic.Step.prod_sign Mist.kit q3 B q22 (@Eq.refl ℝ q22) false false q36
                         (Classical.byContradiction q39) :); have q44 := (Tropic.Step.prod_sign Mist.kit q3 M q17 (@Eq.refl ℝ q17) false false q36 (Classical.byContradiction q43) :);
                         have q45 := (Tropic.Step.prod_sign _ _ _ _ rfl false false q40 q44 :); have q47 := (Tropic.Step.prod_sign _ _ _ q46 rfl _ false (Classical.byContradiction q32) q45 :); have q52 := (Tropic.Step.sign_zero _ _ q47
                         (Classical.byContradiction q51) :); have q54 := (fun (q24 : ¬Tropic.Good Mist.kit false false q25) => Tropic.Step.prod_nz Mist.kit R q25 q46 rfl q29 q24 q52 :); have q56 := (fun
                         (q16 : ¬Tropic.Good Mist.kit false false q17) => Tropic.Step.prod_nz Mist.kit q22 q17 q25 (@Eq.refl ℝ q25) q23 q16 (Classical.byContradiction q54) :); (Tropic.Step.prod_nz Mist.kit q3 M q17 rfl q11 q15
                         (Classical.byContradiction q56) :) :); have q59 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left
                         (Classical.byContradiction q58)) :); have q61 := (fun (q4 : Tropic.Good Mist.kit false false q3) => Mist.Rule.bridge_np q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q59) (Mist.Rule.pos_nat 0)
                         (Tropic.Step.of_zero Mist.kit q3 true q4) :); have q63 := (Tropic.Step.prod_nz Mist.kit q3 B q22 rfl q61 q21 :); have q68 := (Mist.Rule.bridge_nn q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q59)
                         (Classical.byContradiction q67) :); have q69 := (Tropic.Step.prod_sign Mist.kit q3 B q22 (@Eq.refl ℝ q22) false false q68 (Classical.byContradiction q39) :); have q70 := (Tropic.Step.prod_sign Mist.kit q3 M q17
                         (@Eq.refl ℝ q17) false false q68 (Classical.byContradiction q43) :); have q71 := (Tropic.Step.prod_sign _ _ _ _ rfl false false q69 q70 :); have q72 := (Tropic.Step.prod_sign _ _ _ q46 rfl _ false
                         (Classical.byContradiction q32) q71 :); have q73 := (Tropic.Step.sign_zero _ _ q72 (Classical.byContradiction q51) :); have q75 := (fun (q64 : ¬Tropic.Good Mist.kit false false q25) =>
                         Tropic.Step.prod_nz Mist.kit R q25 q46 rfl q29 q64 q73 :); have q77 := (fun (q62 : ¬Tropic.Good Mist.kit false false q17) => Tropic.Step.prod_nz Mist.kit q22 q17 q25 (@Eq.refl ℝ q25) q63 q62
                         (Classical.byContradiction q75) :); (Tropic.Step.prod_nz Mist.kit q3 M q17 rfl q61 q15 (Classical.byContradiction q77) :)
                       exact Classical.byContradiction q79)) (by (set_option backward.isDefEq.respectTransparency false in
                                                                  have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                                  let q3 := World.loss w 2
                                                                  let q4 := Real.log q3
                                                                  let q5 : ℝ := Tropic.Op.add Mist.kit q4 (Real.log B)
                                                                  let q6 : ℝ := Tropic.Op.mul Mist.kit q3 B
                                                                  let q7 := Real.log q6
                                                                  let q8 : ℝ := Tropic.Op.sub Mist.kit q5 q7
                                                                  let q9 : ℝ := Tropic.Op.mul Mist.kit q3 M
                                                                  let q10 := Real.log q9
                                                                  let q11 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log M)) q10
                                                                  let q12 : ℝ := Tropic.Op.add Mist.kit q7 q10
                                                                  let q13 : ℝ := Tropic.Op.mul Mist.kit q6 q9
                                                                  let q14 := Real.log q13
                                                                  let q15 : ℝ := Tropic.Op.sub Mist.kit q12 q14
                                                                  let q16 : ℝ := Tropic.Op.add Mist.kit (Real.log R) q14
                                                                  let q17 : ℝ := Tropic.Op.mul Mist.kit R q13
                                                                  let q18 := Real.log q17
                                                                  let q19 : ℝ := Tropic.Op.sub Mist.kit q16 q18
                                                                  let q20 : ℝ := Tropic.Op.sub Mist.kit q18 (Real.log S)
                                                                  let q21 : ℝ := Tropic.Op.pow Mist.kit q3 2
                                                                  let q22 : ℝ := Tropic.Op.add Mist.kit (Real.log q21) (Real.log B)
                                                                  let q23 : ℝ := Tropic.Op.mul Mist.kit q21 B
                                                                  let q24 := Real.log q23
                                                                  let q25 : ℝ := Tropic.Op.sub Mist.kit q22 q24
                                                                  let q26 : ℝ := Tropic.Op.add Mist.kit q24 (Real.log M)
                                                                  let q27 : ℝ := Tropic.Op.mul Mist.kit q23 M
                                                                  let q28 := Real.log q27
                                                                  let q29 : ℝ := Tropic.Op.sub Mist.kit q26 q28
                                                                  let q30 : ℝ := Tropic.Op.add Mist.kit (Real.log R) q28
                                                                  let q31 : ℝ := Tropic.Op.mul Mist.kit R q27
                                                                  let q32 := Real.log q31
                                                                  let q33 : ℝ := Tropic.Op.sub Mist.kit q30 q32
                                                                  let q34 : (Tropic.Basis Mist.kit) := { base := 61, env := Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q4)
                                                                                                           (Tropic.fork Mist.kit 1 (fun h => Real.log B) fun h => q5)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q8) fun h =>
                                                                                                           q7) (Tropic.fork Mist.kit 5 (fun h => Real.log M) fun h => Tropic.Op.add Mist.kit q4 (Real.log M)))) (Tropic.fork Mist.kit 9
                                                                                                           (Tropic.fork Mist.kit 7 (fun h => q11) (Tropic.fork Mist.kit 8 (fun h => q10) fun h => q12)) (Tropic.fork Mist.kit 11
                                                                                                           (Tropic.fork Mist.kit 10 (fun h => q15) fun h => q14) (Tropic.fork Mist.kit 12 (fun h => Real.log R) fun h => q16))))
                                                                                                           (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 14 (fun h => q19) (Tropic.fork Mist.kit 15 (fun h => q18)
                                                                    fun h => q20)) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => Real.log S) fun h => Real.log q21) (Tropic.fork Mist.kit 19 (fun h => q22) fun h => q25)))
                                                                    (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => q24) fun h => q26) (Tropic.fork Mist.kit 23 (fun h => q29) fun h => q28))
                                                                    (Tropic.fork Mist.kit 26 (Tropic.fork Mist.kit 25 (fun h => q30) fun h => q33) (Tropic.fork Mist.kit 27 (fun h => q32) fun h => Tropic.Op.sub Mist.kit q32
                                                                    (Real.log S))))) }
                                                                  have q35 := Tropic.spot_intro Mist.kit q34 1 (Real.log B) 61 rfl rfl
                                                                  have q36 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 0 q4 61 rfl rfl) _ _ q35 _ _ (Tropic.spot_intro Mist.kit q34 2 q5 61 rfl rfl) (@Eq.refl ℝ q5)
                                                                  have q37 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 3 q8 61 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 4 q7 61 rfl rfl) _ _
                                                                    (Tropic.spot_intro Mist.kit q34 2 q5 61 rfl rfl) (Tropic.Op.subRow Mist.kit q5 q7)
                                                                  have q38 := Tropic.Lin.rzPlus _ _ _ q36 _ (Tropic.Lin.rzNeg _ _ _ q37)
                                                                  have q39 := Tropic.spot_intro Mist.kit q34 5 (Real.log M) 61 rfl rfl
                                                                  have q40 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 0 q4 61 rfl rfl) _ _ q39 _ _ (@Tropic.spot_intro _ q34 6 _ 61 rfl rfl) rfl
                                                                  have q41 := Tropic.spot_intro Mist.kit q34 6 (Tropic.Op.add Mist.kit q4 (Real.log M)) 61 rfl rfl
                                                                  have q42 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q4 (Real.log M)) q10
                                                                  have q43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 7 q11 61 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 8 q10 61 rfl rfl) _ _ q41 q42
                                                                  have q44 := Tropic.Lin.rzPlus _ _ _ q40 _ (Tropic.Lin.rzNeg _ _ _ q43)
                                                                  have q45 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 4 q7 61 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 8 q10 61 rfl rfl) _ _
                                                                    (Tropic.spot_intro Mist.kit q34 9 q12 61 rfl rfl) (@Eq.refl ℝ q12)
                                                                  have q46 := Tropic.Lin.radd Mist.kit q34 q15 (Tropic.Pack.spot (Nat.pow 61 10)) (Tropic.spot_intro Mist.kit q34 10 q15 61 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 61 11))
                                                                    (Tropic.spot_intro Mist.kit q34 11 q14 61 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 61 9)) (Tropic.spot_intro Mist.kit q34 9 q12 61 rfl rfl)
                                                                    (Tropic.Op.subRow Mist.kit q12 q14)
                                                                  have q47 := Tropic.Lin.rzNeg Mist.kit q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 10)) (Tropic.Pack.spot (Nat.pow 61 11))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 61 9)))) q46
                                                                  have q48 := Tropic.spot_intro Mist.kit q34 12 (Real.log R) 61 rfl rfl
                                                                  have q49 := Tropic.Lin.radd _ _ _ _ q48 _ _ (Tropic.spot_intro Mist.kit q34 11 q14 61 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 13 q16 61 rfl rfl) rfl
                                                                  have q50 := Tropic.Lin.radd Mist.kit q34 q19 (Tropic.Pack.spot (Nat.pow 61 14)) (Tropic.spot_intro Mist.kit q34 14 q19 61 rfl rfl) q18 (Tropic.Pack.spot (Nat.pow 61 15))
                                                                    (Tropic.spot_intro Mist.kit q34 15 q18 61 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 61 13)) (Tropic.spot_intro Mist.kit q34 13 q16 61 rfl rfl)
                                                                    (Tropic.Op.subRow Mist.kit q16 q18)
                                                                  have q51 := Tropic.Lin.rzNeg Mist.kit q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 14)) (Tropic.Pack.spot (Nat.pow 61 15))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 61 13)))) q50
                                                                  have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q45 _ q47) _ (Tropic.Lin.rzPlus _ _ _ q49 _ q51)
                                                                  have q53 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q38 _ q44) _ q52
                                                                  have q54 := Tropic.spot_intro Mist.kit q34 18 (Real.log q21) 61 rfl rfl
                                                                  have q55 := Tropic.Lin.rscale _ _ _ _ q54 _ _ (Tropic.spot_intro Mist.kit q34 0 q4 61 rfl rfl) _ _ (Mist.Rule.log_pow q3 2)
                                                                  have q56 := Tropic.spot_intro Mist.kit q34 17 (Real.log S) 61 rfl rfl
                                                                  have q57 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 16 q20 61 rfl rfl) _ _ q56 _ _ (Tropic.spot_intro Mist.kit q34 15 q18 61 rfl rfl)
                                                                    (Tropic.Op.subRow Mist.kit q18 (Real.log S))
                                                                  have q58 := Tropic.Lin.rzNeg Mist.kit q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 16)) (Tropic.Pack.spot (Nat.pow 61 17))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 61 15)))) q57
                                                                  have q59 := Tropic.Lin.radd Mist.kit q34 q25 (Tropic.Pack.spot (Nat.pow 61 20)) (Tropic.spot_intro Mist.kit q34 20 q25 61 rfl rfl) q24 (Tropic.Pack.spot (Nat.pow 61 21))
                                                                    (Tropic.spot_intro Mist.kit q34 21 q24 61 rfl rfl) q22 (Tropic.Pack.spot (Nat.pow 61 19)) (Tropic.spot_intro Mist.kit q34 19 q22 61 rfl rfl)
                                                                    (Tropic.Op.subRow Mist.kit q22 q24)
                                                                  have q60 := Tropic.Lin.radd _ _ _ _ q54 _ _ q35 _ _ (Tropic.spot_intro Mist.kit q34 19 q22 61 rfl rfl) rfl
                                                                  have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q60) _ q59
                                                                  have q62 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q58 _ q55) _ q61
                                                                  have q63 := Tropic.Lin.radd Mist.kit q34 q29 (Tropic.Pack.spot (Nat.pow 61 23)) (Tropic.spot_intro Mist.kit q34 23 q29 61 rfl rfl) q28 (Tropic.Pack.spot (Nat.pow 61 24))
                                                                    (Tropic.spot_intro Mist.kit q34 24 q28 61 rfl rfl) q26 (Tropic.Pack.spot (Nat.pow 61 22)) (Tropic.spot_intro Mist.kit q34 22 q26 61 rfl rfl)
                                                                    (Tropic.Op.subRow Mist.kit q26 q28)
                                                                  have q64 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q34 21 q24 61 rfl rfl) _ _ q39 _ _ (Tropic.spot_intro Mist.kit q34 22 q26 61 rfl rfl) rfl
                                                                  have q65 := Tropic.Lin.rzNeg Mist.kit q34 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 21)) (Tropic.Pack.spot (Nat.pow 61 5))) (Tropic.Pack.swap
                                                                    (Tropic.Pack.spot (Nat.pow 61 22)))) q64
                                                                  have q66 := Tropic.Lin.radd _ _ _ _ q48 _ _ (Tropic.spot_intro Mist.kit q34 24 q28 61 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q34 25 q30 61 rfl rfl) rfl
                                                                  have q67 := Tropic.Lin.radd Mist.kit q34 q33 (Tropic.Pack.spot (Nat.pow 61 26)) (Tropic.spot_intro Mist.kit q34 26 q33 61 rfl rfl) q32 (Tropic.Pack.spot (Nat.pow 61 27))
                                                                    (Tropic.spot_intro Mist.kit q34 27 q32 61 rfl rfl) q30 (Tropic.Pack.spot (Nat.pow 61 25)) (Tropic.spot_intro Mist.kit q34 25 q30 61 rfl rfl)
                                                                    (Tropic.Op.subRow Mist.kit q30 q32)
                                                                  have q68 := Tropic.spot_intro Mist.kit q34 28 (Tropic.Op.sub Mist.kit q32 (Real.log S)) 61 rfl rfl
                                                                  have q69 := Tropic.Lin.radd _ _ _ _ q68 _ _ q56 _ _ (Tropic.spot_intro Mist.kit q34 27 q32 61 rfl rfl) (Tropic.Op.subRow Mist.kit q32 (Real.log S))
                                                                  have q70 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q66) _ (Tropic.Lin.rzPlus _ _ _ q67 _ q69)
                                                                  have q71 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q65 _ q63) _ q70
                                                                  have q72 := Tropic.Lin.rzPlus _ _ _ q53 _ (Tropic.Lin.rzPlus _ _ _ q62 _ q71)
                                                                  let q75 : ℝ := Tropic.Op.sub Mist.kit q17 S
                                                                  have q80 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) R
                                                                  have q82 := fun (q79 : ¬Tropic.Good Mist.kit true false R) => @Iff.mp (0 < R) (¬Tropic.Good Mist.kit true true R) q80 hR (Tropic.Step.sign_cover _ _ q79)
                                                                  let q84 : ℝ := Tropic.Step.one Mist.kit
                                                                  have q85 := @Iff.mp (1 ≤ B) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q84 B)) (Tropic.Op.leSub Mist.kit q84 B) hB
                                                                  have q87 := fun (q83 : ¬Tropic.Good Mist.kit true false B) => have q86 := (Mist.Rule.bridge_nn q84 B true q85 (Tropic.Step.sign_cover _ _ q83) :);
                                                                    (Tropic.Step.pos_one _ q86 :)
                                                                  have q88 := Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit q3 q21 1 rfl) (Classical.byContradiction q87)
                                                                  have q90 := @Iff.mp (1 ≤ M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q84 M)) (Tropic.Op.leSub Mist.kit q84 M) hM
                                                                  have q92 := fun (q89 : ¬Tropic.Good Mist.kit true false M) => have q91 := (Mist.Rule.bridge_nn q84 M true q90 (Tropic.Step.sign_cover _ _ q89) :);
                                                                    (Tropic.Step.pos_one _ q91 :)
                                                                  have q93 := Tropic.Step.prod_sign _ _ _ _ rfl false _ q88 (Classical.byContradiction q92)
                                                                  have q94 := Tropic.Step.prod_sign _ _ _ q31 rfl _ false (Classical.byContradiction q82) q93
                                                                  have q95 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q31 S)) (Tropic.Op.leSub Mist.kit q31 S) hs
                                                                  have q96 := fun (q78 : ¬Tropic.Good Mist.kit true false S) => Mist.Rule.bridge_np q31 S true q95 q78 q94
                                                                  have q120 := fun (q118 : Tropic.Good Mist.kit false false R) => @Iff.mp (0 < R) (¬Tropic.Good Mist.kit true true R) q80 hR (Tropic.Step.of_zero Mist.kit R true q118)
                                                                  have q133 := fun (q131 : Tropic.Good Mist.kit false false B) => have q132 := (Mist.Rule.bridge_nn q84 B true q85 (Tropic.Step.of_zero Mist.kit B true q131) :);
                                                                    (Tropic.Step.pos_one _ q132 :)
                                                                  have q161 := fun (q1 : ¬R * (q3 * B * (q3 * M)) ≤ S) => have q77 := (fun (q74 : Tropic.Good Mist.kit true true q75) => have q76 := (@Iff.mpr _
                                                                    (Tropic.Good Mist.kit true true q75) (Tropic.Op.leSub Mist.kit q17 S) q74 :); (q1 q76 :) :); have q100 := (fun (q73 : Tropic.Good Mist.kit false false q6) =>
                                                                    have q97 := (Tropic.Step.prod_left Mist.kit q6 q9 q13 (@Eq.refl ℝ q13) q73 :); have q98 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _ (Classical.byContradiction q82)
                                                                    (Tropic.Step.of_zero Mist.kit q13 true q97) :); (Mist.Rule.bridge_pn q17 S false q77 (Classical.byContradiction q96) q98 :) :);
                                                                    have q101 := (Tropic.Step.of_zero Mist.kit q8 false (Mist.Rule.log_mul _ _ _ rfl q100) :); have q102 := (Tropic.Lin.ofGood Mist.kit q34 true q20 false q8 (Tropic.Pack.spot
                                                                    (Nat.pow 61 3)) (Tropic.spot_intro Mist.kit q34 3 q8 61 rfl rfl) q101 :); have q103 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q20 _ q72) (Tropic.Pack.spot
                                                                    (Nat.pow 61 3)) q102 :); have q108 := (fun (q104 : Tropic.Good Mist.kit false false q9) => have q105 := (Tropic.Step.prod_right Mist.kit q6 q9 q13 (@Eq.refl ℝ q13) q104 :);
                                                                    have q106 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _ (Classical.byContradiction q82) (Tropic.Step.of_zero Mist.kit q13 true q105) :); (Mist.Rule.bridge_pn q17 S false q77
                                                                    (Classical.byContradiction q96) q106 :) :); have q109 := (Tropic.Step.of_zero Mist.kit q11 false (Mist.Rule.log_mul _ _ _ rfl q108) :);
                                                                    have q110 := (Tropic.Lin.ofGood Mist.kit q34 true q20 false q11 (Tropic.Pack.spot (Nat.pow 61 7)) (Tropic.spot_intro Mist.kit q34 7 q11 61 rfl rfl) q109 :);
                                                                    have q114 := (fun (q111 : Tropic.Good Mist.kit false false q13) => have q112 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _ (Classical.byContradiction q82)
                                                                    (Tropic.Step.of_zero Mist.kit q13 true q111) :); (Mist.Rule.bridge_pn q17 S false q77 (Classical.byContradiction q96) q112 :) :);
                                                                    have q115 := (Tropic.Step.of_zero Mist.kit q15 false (Mist.Rule.log_mul _ _ _ rfl q114) :); have q116 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _
                                                                    (Tropic.spot_intro Mist.kit q34 10 q15 61 rfl rfl) q115 :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 61 7)) q110 (Tropic.Pack.spot
                                                                    (Nat.pow 61 10)) q116 :); have q121 := (Tropic.Step.prod_nz Mist.kit R q13 q17 rfl q120 q114 :); have q122 := (Tropic.Step.of_zero Mist.kit q19 false
                                                                    (Mist.Rule.log_mul _ _ _ rfl q121) :); have q123 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro Mist.kit q34 14 q19 61 rfl rfl) q122 :); have q130 := (fun
                                                                    (q124 : Tropic.Good Mist.kit false false q21) => have q125 := (@Iff.mp (Tropic.Good Mist.kit false false q21) (Tropic.Good Mist.kit false false q3)
                                                                    (Tropic.Step.pow_zero_link Mist.kit q3 q21 1 rfl) q124 :); have q126 := (Tropic.Step.prod_left Mist.kit q3 B q6 (@Eq.refl ℝ q6) q125 :);
                                                                    have q127 := (Tropic.Step.prod_left Mist.kit q6 q9 q13 (@Eq.refl ℝ q13) q126 :); have q128 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _ (Classical.byContradiction q82)
                                                                    (Tropic.Step.of_zero Mist.kit q13 true q127) :); (Mist.Rule.bridge_pn q17 S false q77 (Classical.byContradiction q96) q128 :) :);
                                                                    have q134 := (Tropic.Step.prod_nz Mist.kit q21 B q23 (@Eq.refl ℝ q23) q130 q133 :); have q135 := (Tropic.Step.of_zero Mist.kit q25 true
                                                                    (Mist.Rule.log_mul _ _ _ rfl q134) :); have q136 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro Mist.kit q34 20 q25 61 rfl rfl) q135 :);
                                                                    have q137 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 61 14)) q123 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 20))) q136 :); have q142 := (fun
                                                                    (q138 : Tropic.Good Mist.kit false false M) => have q139 := (Tropic.Step.prod_right Mist.kit q6 q9 q13 (@Eq.refl ℝ q13)
                                                                    (Tropic.Step.prod_right Mist.kit q3 M q9 rfl q138) :); have q140 := (Tropic.Step.prod_sign _ _ _ q17 rfl _ _ (Classical.byContradiction q82)
                                                                    (Tropic.Step.of_zero Mist.kit q13 true q139) :); (Mist.Rule.bridge_pn q17 S false q77 (Classical.byContradiction q96) q140 :) :);
                                                                    have q143 := (Tropic.Step.prod_nz Mist.kit q23 M q27 (@Eq.refl ℝ q27) q134 q142 :); have q144 := (Tropic.Step.of_zero Mist.kit q29 true
                                                                    (Mist.Rule.log_mul _ _ _ rfl q143) :); have q145 := (Tropic.Lin.ofGood _ _ _ q20 _ _ _ (Tropic.spot_intro Mist.kit q34 23 q29 61 rfl rfl) q144 :);
                                                                    have q146 := (Tropic.Step.prod_nz Mist.kit R q27 q31 (@Eq.refl ℝ q31) q120 q143 :); have q147 := (Tropic.Step.of_zero Mist.kit q33 true
                                                                    (Mist.Rule.log_mul _ _ _ rfl q146) :); have q148 := (Tropic.Lin.ofGood Mist.kit q34 true q20 true q33 (Tropic.Pack.spot (Nat.pow 61 26))
                                                                    (Tropic.spot_intro Mist.kit q34 26 q33 61 rfl rfl) q147 :); have q151 := (fun (q149 : Tropic.Good Mist.kit true true q31) => Tropic.Step.prod_nz Mist.kit R q27 q31
                                                                    (@Eq.refl ℝ q31) q120 q143 (Tropic.Step.sign_zero _ _ q94 q149) :); have q152 := (Tropic.Lin.ofGood _ _ true q20 true _ _ q68 (Mist.Rule.bridge_lr q31 S false q95 q151) :);
                                                                    have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 26))) q148 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 28))) q152 :);
                                                                    have q154 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 23))) q145 _ q153 :); have q155 := (Tropic.Lin.plus _ _ _ _ _
                                                                    (Tropic.Lin.plus _ _ _ _ _ q103 _ q117) _ (Tropic.Lin.plus _ _ _ _ _ q137 _ q154) :); have q159 := (fun (q156 : Tropic.Good Mist.kit true true S) =>
                                                                    have q157 := (Tropic.Step.sign_zero _ _ q94 (Mist.Rule.bridge_nn q31 S true q95 q156) :); (Tropic.Step.prod_nz Mist.kit R q27 q31 (@Eq.refl ℝ q31) q120 q143 q157 :) :);
                                                                    (Tropic.Lin.finish Mist.kit q34 true q20 true (Tropic.Pack.spot (Nat.pow 61 16)) (@Tropic.spot_intro _ _ 16 _ 61 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 0))
                                                                       (Tropic.Pack.spot (Nat.pow 61 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 61 3)) (Tropic.Pack.spot (Nat.pow 61 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 2)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 61 0)) (Tropic.Pack.spot (Nat.pow 61 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 6)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 7)) (Tropic.Pack.spot (Nat.pow 61 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 6))))))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 4)) (Tropic.Pack.spot (Nat.pow 61 8))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 61 9)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 10)) (Tropic.Pack.spot (Nat.pow 61 11))) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 61 9)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 12)) (Tropic.Pack.spot (Nat.pow 61 11)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 13)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 14)) (Tropic.Pack.spot
                                                                       (Nat.pow 61 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 13)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus
                                                                       (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 16)) (Tropic.Pack.spot (Nat.pow 61 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 15))))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 18)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 61 0)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 18)) (Tropic.Pack.spot (Nat.pow 61 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 19)))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 20)) (Tropic.Pack.spot (Nat.pow 61 21))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 19))))))
                                                                       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 21)) (Tropic.Pack.spot (Nat.pow 61 5)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 23)) (Tropic.Pack.spot (Nat.pow 61 24)))
                                                                       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 22))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 12))
                                                                       (Tropic.Pack.spot (Nat.pow 61 24))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 61 26)) (Tropic.Pack.spot (Nat.pow 61 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 25)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                       (Nat.pow 61 28)) (Tropic.Pack.spot (Nat.pow 61 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 27))))))))) (Tropic.Pack.spot (Nat.pow 61 3))) (Tropic.Pack.plus
                                                                       (Tropic.Pack.spot (Nat.pow 61 7)) (Tropic.Pack.spot (Nat.pow 61 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 61 14)) (Tropic.Pack.swap
                                                                       (Tropic.Pack.spot (Nat.pow 61 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 23))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                       (Nat.pow 61 26))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 61 28))))))) q155 0 (@Tropic.checked _ q34 _ 61 rfl rfl) (Mist.Rule.bridge_s q17 S false q77 q159) :)
                                                                  exact Classical.byContradiction q161))

lemma ratio (hF : Control w R F B) (hG : Control w R G B) (hR : 0 < R)
    (hB : 1 ≤ B) (hM : 1 ≤ M) (hc : M⁻¹ ≤ w.v (constantCoeff G))
    (he : H * G = F) (hh : w.v (constantCoeff H) ≤ 1)
    (hs : R * (w.loss 2 ^ 2 * B * M) ^ 2 ≤ S) :
    Control w S H (w.loss 2) := by
  have hle : R ≤ R * (w.loss 2 ^ 2 * B * M) := by (set_option backward.isDefEq.respectTransparency false in
                                                   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                   let q3 := World.loss w 2
                                                   let q4 : ℝ := Tropic.Step.one Mist.kit
                                                   have q5 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q4)
                                                   let q6 : ℝ := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q4)
                                                   let q7 : ℝ := Tropic.Op.pow Mist.kit q3 2
                                                   let q8 := Real.log (Tropic.Op.mul Mist.kit q7 B)
                                                   let q9 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log B)) q8
                                                   let q10 : ℝ := Tropic.Op.mul Mist.kit (Tropic.Op.mul Mist.kit q7 B) M
                                                   let q11 := Real.log q10
                                                   let q12 : ℝ := Tropic.Op.mul Mist.kit R q10
                                                   let q13 := Real.log q12
                                                   let q14 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log R) q11) q13
                                                   let q15 : ℝ := Tropic.Op.sub Mist.kit (Real.log R) q13
                                                   let q16 : (Tropic.Basis Mist.kit) := { base := 9610692967, env := Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                            Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Tropic.fork Mist.kit 1 (fun h => Real.log (Mist.Rule.nat 2)) fun h =>
                                                                                            Mist.Rule.scale 69314 q4)) (Tropic.fork Mist.kit 3 (fun h => q4) (Tropic.fork Mist.kit 4 (fun h => q6) fun h => Mist.Rule.scale 69315 q4)))
                                                                                            (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2)))
                                                                                            (Mist.Rule.scale 69315 q4)) (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log (Mist.Rule.nat 2))) fun h =>
                                                                                            Real.log q3)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) fun h => Real.log q4)
                                                                                            (Tropic.fork Mist.kit 11 (fun h => Real.log q7) fun h => Real.log B)))) (Tropic.fork Mist.kit 19 (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 13
                                                     (fun h => Tropic.Op.add Mist.kit (Real.log q7) (Real.log B)) (Tropic.fork Mist.kit 14 (fun h => q9) fun h => q8)) (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => Real.log M)
                                                     fun h => Tropic.Op.add Mist.kit q8 (Real.log M)) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8 (Real.log M)) q11) fun h => q11)))
                                                     (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 20 (fun h => Real.log R) (Tropic.fork Mist.kit 21 (fun h => Tropic.Op.add Mist.kit (Real.log R) q11) fun h => q14)) (Tropic.fork Mist.kit 24
                                                     (Tropic.fork Mist.kit 23 (fun h => q13) fun h => q15) (Tropic.fork Mist.kit 25 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log B)) fun h => Tropic.Op.sub Mist.kit (Real.log q4)
                                                     (Real.log M))))) }
                                                   have q17 := Tropic.spot_intro Mist.kit q16 4 q6 9610692967 rfl rfl
                                                   have q18 := Tropic.spot_intro Mist.kit q16 2 (Mist.Rule.scale 69314 q4) 9610692967 rfl rfl
                                                   have q19 := Tropic.spot_intro Mist.kit q16 0 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 9610692967 rfl rfl
                                                   have q20 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q17 _ _ q18 _ _ q19 q5)
                                                   have q21 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 9610692967 rfl rfl) _ _
                                                     (@Tropic.spot_intro _ _ 3 _ 9610692967 rfl rfl) 1 69314 (@Mist.Rule.scale_row _ 69314)) 69315) _ (Tropic.Lin.rzTimes _ _ _ q20 69315)
                                                   have q22 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9610692967 rfl rfl) _ _
                                                     (@Tropic.spot_intro _ _ 1 _ 9610692967 rfl rfl) 1 100000 (@Mist.Rule.scale_row _ 100000))) _ q21
                                                   have q23 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q16 _ (@Tropic.Lin.rscale _ q16 _ _ (@Tropic.spot_intro _ q16 5 _ 9610692967 rfl rfl) q4 _
                                                     (@Tropic.spot_intro _ q16 3 q4 9610692967 rfl rfl) 1 69315 (@Mist.Rule.scale_row q4 69315))) 69314
                                                   have q24 := Tropic.spot_intro Mist.kit q16 5 (Mist.Rule.scale 69315 q4) 9610692967 rfl rfl
                                                   have q25 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q4)
                                                   have q26 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q16 6 _ 9610692967 rfl rfl) _ _ q24 _ _ q19 q25
                                                   have q27 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzTimes _ _ _ q26 69314)
                                                   have q28 := Tropic.spot_intro Mist.kit q16 1 (Real.log (Mist.Rule.nat 2)) 9610692967 rfl rfl
                                                   have q29 := Tropic.spot_intro Mist.kit q16 8 (Real.log q3) 9610692967 rfl rfl
                                                   have q30 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log (Mist.Rule.nat 2))
                                                   have q31 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q16 7 _ 9610692967 rfl rfl) _ _ q28 _ _ q29 q30
                                                   have q32 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q31) 100000
                                                   have q33 := Tropic.spot_intro Mist.kit q16 10 (Real.log q4) 9610692967 rfl rfl
                                                   have q34 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q4)
                                                   have q35 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q16 9 _ 9610692967 rfl rfl) _ _ q33 _ _ q29 q34
                                                   have q36 := Tropic.Lin.rzPlus _ _ _ q32 _ (Tropic.Lin.rzTimes _ _ _ q35 100000)
                                                   have q37 := Tropic.Lin.rzPlus _ _ _ q22 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q36)
                                                   have q38 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
                                                   have q39 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q33 q38) 100000
                                                   have q40 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q37) _ q39
                                                   have q41 := Tropic.Lin.ofGood _ _ true q6 true _ _ (@Tropic.spot_intro _ q16 6 _ 9610692967 rfl rfl) (@Tropic.Step.sign_cover _ _ Mist.Rule.log_two_upper)
                                                   have q42 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 6))) q41 69314
                                                   have q44 := Tropic.spot_intro Mist.kit q16 24 q15 9610692967 rfl rfl
                                                   have q45 := Tropic.spot_intro Mist.kit q16 11 (Real.log q7) 9610692967 rfl rfl
                                                   have q46 := Tropic.Lin.rscale _ _ _ _ q45 _ _ q29 _ _ (Mist.Rule.log_pow q3 2)
                                                   have q47 := Tropic.Lin.rzPlus _ _ _ q46 _ (@Tropic.Lin.rzNeg _ q16 _ (@Tropic.Lin.radd _ q16 _ _ q45 _ _ (@Tropic.spot_intro _ q16 12 _ 9610692967 rfl rfl) _ _
                                                     (@Tropic.spot_intro _ q16 13 _ 9610692967 rfl rfl) rfl))
                                                   have q48 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q16 q8 _ (@Tropic.spot_intro _ q16 15 q8 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q16 16 _ 9610692967 rfl rfl) _ _
                                                     (@Tropic.spot_intro _ q16 17 _ 9610692967 rfl rfl) rfl)
                                                   have q49 := Tropic.spot_intro Mist.kit q16 19 q11 9610692967 rfl rfl
                                                   have q50 := Tropic.spot_intro Mist.kit q16 18 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8 (Real.log M)) q11) 9610692967 rfl rfl
                                                   have q51 := Tropic.spot_intro Mist.kit q16 17 (Tropic.Op.add Mist.kit q8 (Real.log M)) 9610692967 rfl rfl
                                                   have q52 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q8 (Real.log M)) q11
                                                   have q53 := Tropic.Lin.rzPlus _ _ _ q48 _ (Tropic.Lin.radd _ _ _ _ q50 _ _ q49 _ _ q51 q52)
                                                   have q54 := Tropic.spot_intro Mist.kit q16 14 q9 9610692967 rfl rfl
                                                   have q55 := Tropic.spot_intro Mist.kit q16 15 q8 9610692967 rfl rfl
                                                   have q56 := Tropic.spot_intro Mist.kit q16 13 (Tropic.Op.add Mist.kit (Real.log q7) (Real.log B)) 9610692967 rfl rfl
                                                   have q57 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q7) (Real.log B)) q8
                                                   have q58 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q54 _ _ q55 _ _ q56 q57) _ q53
                                                   have q59 := Tropic.spot_intro Mist.kit q16 22 q14 9610692967 rfl rfl
                                                   have q60 := Tropic.spot_intro Mist.kit q16 23 q13 9610692967 rfl rfl
                                                   have q61 := Tropic.spot_intro Mist.kit q16 21 (Tropic.Op.add Mist.kit (Real.log R) q11) 9610692967 rfl rfl
                                                   have q62 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log R) q11) q13
                                                   have q63 := Tropic.spot_intro Mist.kit q16 20 (Real.log R) 9610692967 rfl rfl
                                                   have q64 := Tropic.Lin.radd _ _ _ _ q44 _ _ q60 _ _ q63 (Tropic.Op.subRow Mist.kit (Real.log R) q13)
                                                   have q65 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q59 _ _ q60 _ _ q61 q62) _ (Tropic.Lin.rzNeg _ _ _ q64)
                                                   have q66 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q16 _ (@Tropic.Lin.radd _ q16 _ _ (@Tropic.spot_intro _ q16 20 _ 9610692967 rfl rfl) q11 _ q49 _ _
                                                     (@Tropic.spot_intro _ q16 21 _ 9610692967 rfl rfl) rfl)) _ q65
                                                   have q67 := Tropic.spot_intro Mist.kit q16 25 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log B)) 9610692967 rfl rfl
                                                   have q68 := Tropic.spot_intro Mist.kit q16 12 (Real.log B) 9610692967 rfl rfl
                                                   have q69 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log B)
                                                   have q70 := Tropic.spot_intro Mist.kit q16 26 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log M)) 9610692967 rfl rfl
                                                   have q71 := Tropic.spot_intro Mist.kit q16 16 (Real.log M) 9610692967 rfl rfl
                                                   have q72 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log M)
                                                   have q73 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q70 _ _ q71 _ _ q33 q72) _ (@Tropic.Lin.rzTimes _ q16 _ (@Tropic.Lin.rzNeg _ q16 _ q35) 2)
                                                   have q74 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q67 _ _ q68 _ _ q33 q69) _ q73
                                                   have q75 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q47 _ q58) _ (Tropic.Lin.rzPlus _ _ _ q66 _ q74)
                                                   have q83 := @Iff.mp (1 ≤ B) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 B)) (Tropic.Op.leSub Mist.kit q4 B) hB
                                                   have q85 := fun (q82 : Tropic.Good Mist.kit false false B) => have q84 := (Mist.Rule.bridge_nn q4 B true q83 (Tropic.Step.of_zero Mist.kit B true q82) :); (Tropic.Step.pos_one _ q84 :)
                                                   have q90 := @Iff.mp (1 ≤ M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 M)) (Tropic.Op.leSub Mist.kit q4 M) hM
                                                   have q92 := fun (q89 : Tropic.Good Mist.kit false false M) => have q91 := (Mist.Rule.bridge_nn q4 M true q90 (Tropic.Step.of_zero Mist.kit M true q89) :); (Tropic.Step.pos_one _ q91 :)
                                                   have q96 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) R
                                                   have q98 := fun (q95 : Tropic.Good Mist.kit false false R) => @Iff.mp (0 < R) (¬Tropic.Good Mist.kit true true R) q96 hR (Tropic.Step.of_zero Mist.kit R true q95)
                                                   have q102 := Tropic.Step.of_zero Mist.kit (Real.log q4) false Real.log_one
                                                   have q103 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 10)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q33 q102) 4
                                                   have q104 := Mist.Rule.bridge_lr q4 B false q83 (Tropic.Step.pos_one Mist.kit)
                                                   have q105 := Tropic.Lin.plus _ _ _ _ _ q103 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 25))) (Tropic.Lin.ofGood _ _ true q15 true _ _ q67 q104)
                                                   have q106 := Mist.Rule.bridge_lr q4 M false q90 (Tropic.Step.pos_one Mist.kit)
                                                   have q107 := Tropic.spot_intro Mist.kit q16 9 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) 9610692967 rfl rfl
                                                   have q118 := fun (q116 : ¬Tropic.Good Mist.kit true false R) => @Iff.mp (0 < R) (¬Tropic.Good Mist.kit true true R) q96 hR (Tropic.Step.sign_cover _ _ q116)
                                                   have q121 := fun (q119 : ¬Tropic.Good Mist.kit true false B) => have q120 := (Mist.Rule.bridge_nn q4 B true q83 (Tropic.Step.sign_cover _ _ q119) :); (Tropic.Step.pos_one _ q120 :)
                                                   have q122 := Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit q3 q7 1 rfl) (Classical.byContradiction q121)
                                                   have q125 := fun (q123 : ¬Tropic.Good Mist.kit true false M) => have q124 := (Mist.Rule.bridge_nn q4 M true q90 (Tropic.Step.sign_cover _ _ q123) :); (Tropic.Step.pos_one _ q124 :)
                                                   have q126 := Tropic.Step.prod_sign _ _ _ _ rfl false _ q122 (Classical.byContradiction q125)
                                                   have q127 := Tropic.Step.prod_sign _ _ _ q12 rfl _ false (Classical.byContradiction q118) q126
                                                   have q164 := fun (q1 : (¬R ≤ R * (q3 ^ 2 * B * M) :)) => have q114 := (fun (q112 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit R q12)) => have q113 := (@Iff.mpr _
                                                     (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit R q12)) (Tropic.Op.leSub Mist.kit R q12) q112 :); (q1 q113 :) :); have q131 := (fun (q43 : ¬(q3 = 2 ∧ ¬Mist.Ultra (World.v w))) =>
                                                     have q77 := (And.left (@Tropic.Op.orElim _ _ (@World.loss_cases w _) q43) :); have q78 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 q4))
                                                     (Tropic.Op.eqSub Mist.kit q3 q4) q77 :); have q81 := (fun (q76 : Tropic.Good Mist.kit false false q7) => have q79 := (@Iff.mp (Tropic.Good Mist.kit false false q7)
                                                     (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q7 1 rfl) q76 :); (Mist.Rule.bridge_np q3 q4 false (Tropic.Step.of_zero _ _ false q78)
                                                     (Tropic.Step.pos_one Mist.kit) (Tropic.Step.of_zero Mist.kit q3 true q79) :) :); have q86 := (Tropic.Step.prod_nz Mist.kit q7 B (Tropic.Op.mul Mist.kit q7 B) (@Eq.refl ℝ
                                                     (Tropic.Op.mul Mist.kit q7 B)) q81 q85 :); have q87 := (Tropic.Step.of_zero Mist.kit q9 true (Mist.Rule.log_mul _ _ _ rfl q86) :); have q88 := (Tropic.Lin.plus _ _ _ _ _
                                                     (Tropic.Lin.ofZero _ _ true q15 _ q75) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 14))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q54 q87) :);
                                                     have q93 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz _ _ _ _ rfl q86 q92) :); have q94 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8
                                                     (Real.log M)) q11) true q93 :); have q99 := (Tropic.Step.prod_nz Mist.kit R q10 q12 (@Eq.refl ℝ q12) q98 (Tropic.Step.prod_nz _ _ _ _ rfl q86 q92) :);
                                                     have q100 := (Tropic.Step.of_zero Mist.kit q14 true (Mist.Rule.log_mul _ _ _ rfl q99) :); have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 9610692967 18))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q50 q94) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 22))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q59 q100) :);
                                                     have q108 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) false (Mist.Rule.bridge_eq _ _ q78) :); have q109 := (Tropic.Lin.times _ _ _ _
                                                     (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q107 q108) 2 :); have q110 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 9610692967 26))) (Tropic.Lin.ofGood _ _ true q15 true _ _ q70 q106) _ q109 :); have q111 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q88 _ q101) _
                                                     (Tropic.Lin.plus _ _ _ _ _ q105 _ q110) :); have q129 := (fun (q115 : Tropic.Good Mist.kit true true q12) => Tropic.Step.prod_nz Mist.kit R q10 q12 (@Eq.refl ℝ q12) q98
                                                     (Tropic.Step.prod_nz _ _ _ _ rfl q86 q92) (Tropic.Step.sign_zero _ _ q127 q115) :); (Tropic.Lin.finish Mist.kit q16 true q15 true (Tropic.Pack.spot (Nat.pow 9610692967 24)) q44
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 9610692967 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 8)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 9610692967 11)) (Tropic.Pack.spot (Nat.pow 9610692967 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 9610692967 14)) (Tropic.Pack.spot (Nat.pow 9610692967 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 13)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 15)) (Tropic.Pack.spot (Nat.pow 9610692967 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 17)))))
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 18)) (Tropic.Pack.spot (Nat.pow 9610692967 19))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 9610692967 17))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 20)) (Tropic.Pack.spot
                                                     (Nat.pow 9610692967 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 22))
                                                     (Tropic.Pack.spot (Nat.pow 9610692967 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 9610692967 24)) (Tropic.Pack.spot (Nat.pow 9610692967 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 20))))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 25)) (Tropic.Pack.spot (Nat.pow 9610692967 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10)))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 26)) (Tropic.Pack.spot (Nat.pow 9610692967 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))))
                                                     (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 9610692967 8))))) 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 9610692967 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 9610692967 10)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 26)))
                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 9)) 2)))) q111 0 (@Tropic.checked _ q16 _ 9610692967 rfl rfl) (Mist.Rule.bridge_s R q12 false q114 q129) :) :);
                                                     have q132 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left
                                                     (Classical.byContradiction q131)) :); have q133 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log (Mist.Rule.nat 2))) false
                                                     (Mist.Rule.bridge_eq _ _ q132) :); have q134 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro _ q16 7 _ 9610692967 rfl rfl) q133 :); have q135 := (Tropic.Lin.times _ _ _ _
                                                     (Tropic.Pack.spot (Nat.pow 9610692967 7)) q134 100000 :); have q140 := (fun (q137 : Tropic.Good Mist.kit false false q7) => have q138 := (Tropic.Step.of_zero Mist.kit q3 true (@Iff.mp _ _
                                                     (Tropic.Step.pow_zero_link Mist.kit q3 q7 1 rfl) q137) :); (Mist.Rule.bridge_np q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q132) (Mist.Rule.pos_nat 0) q138 :) :);
                                                     have q141 := (Tropic.Step.prod_nz Mist.kit q7 B (Tropic.Op.mul Mist.kit q7 B) (@Eq.refl ℝ (Tropic.Op.mul Mist.kit q7 B)) q140 q85 :); have q142 := (Tropic.Step.of_zero Mist.kit q9 true
                                                     (Mist.Rule.log_mul _ _ _ rfl q141) :); have q143 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q15 _ q75) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 14)))
                                                     (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q54 q142) :); have q144 := (Mist.Rule.log_mul _ _ _ (@Eq.refl ℝ q10) (Tropic.Step.prod_nz _ _ _ _ rfl q141 q92) :);
                                                     have q145 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q8 (Real.log M)) q11) true q144 :); have q146 := (Tropic.Step.prod_nz Mist.kit R q10 q12
                                                     (@Eq.refl ℝ q12) q98 (Tropic.Step.prod_nz _ _ _ _ rfl q141 q92) :); have q147 := (Tropic.Step.of_zero Mist.kit q14 true (Mist.Rule.log_mul _ _ _ rfl q146) :);
                                                     have q148 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 18))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q50 q145) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 9610692967 22))) (Tropic.Lin.ofGood _ _ _ q15 _ _ _ q59 q147) :); have q156 := (fun (q154 : Tropic.Good Mist.kit true true q12) => Tropic.Step.prod_nz Mist.kit R q10 q12
                                                     (@Eq.refl ℝ q12) q98 (Tropic.Step.prod_nz _ _ _ _ rfl q141 q92) (Tropic.Step.sign_zero _ _ q127 q154) :); have q158 := (fun (q136 : Tropic.Good Mist.kit true false
                                                     (Tropic.Op.sub Mist.kit q3 q4)) => have q149 := (Mist.Rule.bridge_l q3 q4 false q136 (Tropic.Step.pos_one Mist.kit) :);
                                                     have q150 := (Tropic.Lin.ofGood _ _ true q15 false _ _ q107 q149 :); have q151 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 9)) q150 2 :);
                                                     have q152 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 26))) (Tropic.Lin.ofGood _ _ true q15 true _ _ q70 q106) _ q151 :);
                                                     have q153 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q143 _ q148) _ (Tropic.Lin.plus _ _ _ _ _ q105 _ q152) :); (Tropic.Lin.finish Mist.kit q16 true q15 true
                                                     (Tropic.Pack.spot (Nat.pow 9610692967 24)) q44 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 11)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 8)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 11)) (Tropic.Pack.spot (Nat.pow 9610692967 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 13)))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 14)) (Tropic.Pack.spot (Nat.pow 9610692967 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 13))))
                                                     (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 15)) (Tropic.Pack.spot (Nat.pow 9610692967 16))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 9610692967 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 18)) (Tropic.Pack.spot (Nat.pow 9610692967 19))) (Tropic.Pack.swap
                                                     (Tropic.Pack.spot (Nat.pow 9610692967 17))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 20))
                                                     (Tropic.Pack.spot (Nat.pow 9610692967 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 21))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                     (Nat.pow 9610692967 22)) (Tropic.Pack.spot (Nat.pow 9610692967 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 21)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                     (Tropic.Pack.spot (Nat.pow 9610692967 24)) (Tropic.Pack.spot (Nat.pow 9610692967 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 20))))))) (Tropic.Pack.plus
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 25)) (Tropic.Pack.spot (Nat.pow 9610692967 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))))
                                                     (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 26)) (Tropic.Pack.spot (Nat.pow 9610692967 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 9610692967 10)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Pack.spot (Nat.pow 9610692967 10)))
                                                     (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 8))))) 2))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                     (Nat.pow 9610692967 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 22))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot
                                                     (Nat.pow 9610692967 10)) 4) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 25)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 26)))
                                                     (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 9)) 2)))) q153 0 (@Tropic.checked _ q16 _ 9610692967 rfl rfl) (Mist.Rule.bridge_s R q12 false q114 q156) :) :);
                                                     have q159 := (Mist.Rule.bridge_np q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q132) (Mist.Rule.pos_nat 0) :); have q160 := (Mist.Rule.bridge_lr q3 q4 false
                                                     (Tropic.Step.sign_cover _ _ q158) q159 :); have q161 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 9)))
                                                     (Tropic.Lin.ofGood _ _ true q6 true _ _ q107 q160) 100000 :); have q162 := (Tropic.Lin.plus _ _ _ _ _ q42 _ (Tropic.Lin.plus _ _ _ _ _ q135 _ q161) :);
                                                     (Tropic.Lin.finish Mist.kit q16 true q6 true (Tropic.Pack.spot (Nat.pow 9610692967 4)) (@Tropic.spot_intro _ _ 4 _ 9610692967 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                        (Tropic.Pack.spot (Nat.pow 9610692967 1)) 100000)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 2)) 1)
                                                        (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 3)) 69314))) 69315) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                        (Tropic.Pack.spot (Nat.pow 9610692967 4)) (Tropic.Pack.spot (Nat.pow 9610692967 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 0))))) 69315))) (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                        (Tropic.Pack.spot (Nat.pow 9610692967 3)) 69315)))) 69314) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 6)) (Tropic.Pack.spot
                                                        (Nat.pow 9610692967 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 0)))) 69314)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 7)) (Tropic.Pack.spot (Nat.pow 9610692967 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 8))))) 100000)
                                                        (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                        (Nat.pow 9610692967 8)))) 100000)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))) 100000)) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 9610692967 6))) 69314) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 7)) 100000) (Tropic.Pack.times (Tropic.Pack.swap
                                                        (Tropic.Pack.spot (Nat.pow 9610692967 9))) 100000)))) (Tropic.Lin.plus _ _ _ _ _ q40 _ q162) 69314 (@Tropic.checked _ q16 _ 9610692967 rfl rfl) Mist.Rule.log_two_lower :)
                                                   exact Classical.byContradiction q164)
  have h := (hF.relax hR hle).mul (hG.reciprocal hR hB hM hc le_rfl)
  have hn : constantCoeff G ≠ 0 := by (set_option backward.isDefEq.respectTransparency false in
                                       let q2 := DFunLike.coe constantCoeff G
                                       have q3 := Tropic.Step.inv_good Mist.kit M (Tropic.Op.inv Mist.kit M) rfl true true
                                       have q6 := @Mist.Abs.basic ℂ Complex.instField (World.v w) q2
                                       have q10 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) M
                                       have q11 := @Iff.mp (1 ≤ M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) M)) q10 hM
                                       have q13 := fun (q1 : ¬q2 ≠ 0) => have q5 := (fun (q4 : ¬q2 = 0) => q1 (@Iff.mpr _ _ (@Iff.refl _) q4) :); have q7 := (Iff.mpr (And.right q6) (Classical.byContradiction q5) :);
                                         have q8 := (Tropic.Step.of_zero Mist.kit (DFunLike.coe (World.v w) q2) true q7 :); have q9 := (Mist.Rule.bridge_nn (Tropic.Op.inv Mist.kit M) (DFunLike.coe (World.v w) q2) true (@Iff.mp _ _
                                         (@Tropic.Op.leSub _ _ _) hc) q8 :); have q12 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) M true q11 (Iff.mp q3 q9) :); (Tropic.Step.pos_one _ q12 :)
                                       exact Classical.byContradiction q13)
  rw [← he, mul_assoc H, MvPowerSeries.mul_inv_cancel G hn, mul_one] at h
  exact (sharpen h (hR.trans_le hle) (by (set_option backward.isDefEq.respectTransparency false in
                                          have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                          let q3 := World.loss w 2
                                          let q4 : ℝ := Tropic.Step.one Mist.kit
                                          have q5 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q4)
                                          let q6 : ℝ := Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69314 q4)
                                          let q7 : ℝ := Tropic.Op.mul Mist.kit q3 M
                                          let q8 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Real.log q7)
                                          let q9 : ℝ := Tropic.Op.mul Mist.kit B q7
                                          let q10 := Real.log q9
                                          let q11 : ℝ := Tropic.Op.sub Mist.kit (Real.log q4) q10
                                          let q12 : (Tropic.Basis Mist.kit) := { base := 9610692967, env := Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Mist.Rule.scale 100000
                                                                                   (Real.log (Mist.Rule.nat 2))) fun h => Real.log (Mist.Rule.nat 2)) (Tropic.fork Mist.kit 2 (fun h => Mist.Rule.scale 69314 q4) (Tropic.fork Mist.kit 3
                                                                                   (fun h => q4) fun h => q6))) (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 5 (fun h => Mist.Rule.scale 69315 q4) (Tropic.fork Mist.kit 6 (fun h =>
                                                                                   Tropic.Op.sub Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q4)) fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                                                   (Real.log (Mist.Rule.nat 2)))) (Tropic.fork Mist.kit 8 (fun h => Real.log q3) (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Real.log q3)
                                                                                   (Real.log q4)) fun h => Real.log q4)))) (Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 11 (fun h => Real.log M) fun h =>
                                            Tropic.Op.add Mist.kit (Real.log q3) (Real.log M)) (Tropic.fork Mist.kit 13 (fun h => q8) (Tropic.fork Mist.kit 14 (fun h => Real.log q7) fun h => Real.log B))) (Tropic.fork Mist.kit 18
                                            (Tropic.fork Mist.kit 16 (fun h => Tropic.Op.add Mist.kit (Real.log B) (Real.log q7)) (Tropic.fork Mist.kit 17 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log B)
                                            (Real.log q7)) q10) fun h => q10)) (Tropic.fork Mist.kit 19 (fun h => q11) (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.sub Mist.kit (Real.log q4) (Real.log B)) fun h => Tropic.Op.sub Mist.kit
                                            (Real.log q4) (Real.log M))))) }
                                          have q13 := Tropic.spot_intro Mist.kit q12 4 q6 9610692967 rfl rfl
                                          have q14 := Tropic.spot_intro Mist.kit q12 2 (Mist.Rule.scale 69314 q4) 9610692967 rfl rfl
                                          have q15 := Tropic.spot_intro Mist.kit q12 0 (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) 9610692967 rfl rfl
                                          have q16 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q13 _ _ q14 _ _ q15 q5)
                                          have q17 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 2 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ _ 3 _ 9610692967 rfl rfl) 1 69314
                                            (@Mist.Rule.scale_row _ 69314)) 69315) _ (Tropic.Lin.rzTimes _ _ _ q16 69315)
                                          have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 9610692967 rfl rfl) 1 100000
                                            (@Mist.Rule.scale_row _ 100000))) _ q17
                                          have q19 := Tropic.Lin.rzTimes _ _ _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.rscale _ q12 _ _ (@Tropic.spot_intro _ q12 5 _ 9610692967 rfl rfl) q4 _
                                            (@Tropic.spot_intro _ q12 3 q4 9610692967 rfl rfl) 1 69315 (@Mist.Rule.scale_row q4 69315))) 69314
                                          have q20 := Tropic.spot_intro Mist.kit q12 5 (Mist.Rule.scale 69315 q4) 9610692967 rfl rfl
                                          have q21 := Tropic.Op.subRow Mist.kit (Mist.Rule.scale 100000 (Real.log (Mist.Rule.nat 2))) (Mist.Rule.scale 69315 q4)
                                          have q22 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 6 _ 9610692967 rfl rfl) _ _ q20 _ _ q15 q21
                                          have q23 := Tropic.Lin.rzPlus _ _ _ q19 _ (Tropic.Lin.rzTimes _ _ _ q22 69314)
                                          have q24 := Tropic.spot_intro Mist.kit q12 1 (Real.log (Mist.Rule.nat 2)) 9610692967 rfl rfl
                                          have q25 := Tropic.spot_intro Mist.kit q12 8 (Real.log q3) 9610692967 rfl rfl
                                          have q26 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log (Mist.Rule.nat 2))
                                          have q27 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 7 _ 9610692967 rfl rfl) _ _ q24 _ _ q25 q26
                                          have q28 := Tropic.Lin.rzTimes _ _ _ (Tropic.Lin.rzNeg _ _ _ q27) 100000
                                          have q29 := Tropic.spot_intro Mist.kit q12 10 (Real.log q4) 9610692967 rfl rfl
                                          have q30 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q4)
                                          have q31 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q12 9 _ 9610692967 rfl rfl) _ _ q29 _ _ q25 q30
                                          have q32 := Tropic.Lin.rzPlus _ _ _ q28 _ (Tropic.Lin.rzTimes _ _ _ q31 100000)
                                          have q33 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q23 _ q32)
                                          have q34 := Tropic.Step.of_zero Mist.kit (Real.log q4) true Real.log_one
                                          have q35 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Lin.ofGood _ _ _ q6 _ _ _ q29 q34) 100000
                                          have q36 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q6 _ q33) _ q35
                                          have q37 := Tropic.Lin.ofGood _ _ true q6 true _ _ (@Tropic.spot_intro _ q12 6 _ 9610692967 rfl rfl) (@Tropic.Step.sign_cover _ _ Mist.Rule.log_two_upper)
                                          have q38 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 6))) q37 69314
                                          have q40 := Tropic.spot_intro Mist.kit q12 19 q11 9610692967 rfl rfl
                                          have q41 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q12 _ (@Tropic.Lin.radd _ q12 _ _ q25 _ _ (@Tropic.spot_intro _ q12 11 _ 9610692967 rfl rfl) _ _
                                            (@Tropic.spot_intro _ q12 12 _ 9610692967 rfl rfl) rfl)) _ (@Tropic.Lin.radd _ q12 q8 _ (@Tropic.spot_intro _ q12 13 q8 9610692967 rfl rfl) _ _
                                            (@Tropic.spot_intro _ q12 14 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q12 12 _ 9610692967 rfl rfl) (@Tropic.Op.subRow _ _ _))
                                          have q42 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q12 _ _ (@Tropic.spot_intro _ q12 15 _ 9610692967 rfl rfl) _ _ (@Tropic.spot_intro _ q12 14 _ 9610692967 rfl rfl) _ _
                                            (@Tropic.spot_intro _ q12 16 _ 9610692967 rfl rfl) rfl)
                                          have q43 := Tropic.spot_intro Mist.kit q12 18 q10 9610692967 rfl rfl
                                          have q44 := Tropic.spot_intro Mist.kit q12 17 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log B) (Real.log q7)) q10) 9610692967 rfl rfl
                                          have q45 := Tropic.spot_intro Mist.kit q12 16 (Tropic.Op.add Mist.kit (Real.log B) (Real.log q7)) 9610692967 rfl rfl
                                          have q46 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log B) (Real.log q7)) q10
                                          have q47 := Tropic.Lin.rzPlus _ _ _ q42 _ (Tropic.Lin.radd _ _ _ _ q44 _ _ q43 _ _ q45 q46)
                                          have q48 := Tropic.spot_intro Mist.kit q12 20 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log B)) 9610692967 rfl rfl
                                          have q49 := Tropic.spot_intro Mist.kit q12 15 (Real.log B) 9610692967 rfl rfl
                                          have q50 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log B)
                                          have q51 := Tropic.Lin.radd _ _ _ _ q40 _ _ q43 _ _ q29 (Tropic.Op.subRow Mist.kit (Real.log q4) q10)
                                          have q52 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q51) _ (Tropic.Lin.radd _ _ _ _ q48 _ _ q49 _ _ q29 q50)
                                          have q53 := Tropic.spot_intro Mist.kit q12 21 (Tropic.Op.sub Mist.kit (Real.log q4) (Real.log M)) 9610692967 rfl rfl
                                          have q54 := Tropic.spot_intro Mist.kit q12 11 (Real.log M) 9610692967 rfl rfl
                                          have q55 := Tropic.Op.subRow Mist.kit (Real.log q4) (Real.log M)
                                          have q56 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q53 _ _ q54 _ _ q29 q55) _ (@Tropic.Lin.rzNeg _ q12 _ q31)
                                          have q57 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q41 _ q47) _ (Tropic.Lin.rzPlus _ _ _ q52 _ q56)
                                          have q58 := Tropic.spot_intro Mist.kit q12 13 q8 9610692967 rfl rfl
                                          have q65 := @Iff.mp (1 ≤ M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 M)) (Tropic.Op.leSub Mist.kit q4 M) hM
                                          have q67 := fun (q64 : Tropic.Good Mist.kit false false M) => have q66 := (Mist.Rule.bridge_nn q4 M true q65 (Tropic.Step.of_zero Mist.kit M true q64) :); (Tropic.Step.pos_one _ q66 :)
                                          have q71 := @Iff.mp (1 ≤ B) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 B)) (Tropic.Op.leSub Mist.kit q4 B) hB
                                          have q73 := fun (q70 : Tropic.Good Mist.kit false false B) => have q72 := (Mist.Rule.bridge_nn q4 B true q71 (Tropic.Step.of_zero Mist.kit B true q70) :); (Tropic.Step.pos_one _ q72 :)
                                          have q78 := Tropic.Step.of_zero Mist.kit (Real.log q4) false Real.log_one
                                          have q79 := Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 10)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q29 q78) 2
                                          have q80 := Mist.Rule.bridge_lr q4 B false q71 (Tropic.Step.pos_one Mist.kit)
                                          have q81 := Tropic.Lin.plus _ _ _ _ _ q79 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 20))) (Tropic.Lin.ofGood _ _ true q11 true _ _ q48 q80)
                                          have q82 := Mist.Rule.bridge_lr q4 M false q65 (Tropic.Step.pos_one Mist.kit)
                                          have q83 := Tropic.spot_intro Mist.kit q12 9 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) 9610692967 rfl rfl
                                          have q93 := fun (q91 : ¬Tropic.Good Mist.kit true false B) => have q92 := (Mist.Rule.bridge_nn q4 B true q71 (Tropic.Step.sign_cover _ _ q91) :); (Tropic.Step.pos_one _ q92 :)
                                          have q96 := fun (q94 : ¬Tropic.Good Mist.kit true false q4) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q94)
                                          have q100 := fun (q98 : ¬Tropic.Good Mist.kit true false M) => have q99 := (Mist.Rule.bridge_nn q4 M true q65 (Tropic.Step.sign_cover _ _ q98) :); (Tropic.Step.pos_one _ q99 :)
                                          have q128 := fun (q126 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q126)
                                          have q141 := fun (q1 : ¬1 ≤ B * (q3 * M)) => have q89 := (fun (q87 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q9)) => have q88 := (@Iff.mpr (1 ≤ B * (q3 * M))
                                            (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q4 q9)) (Tropic.Op.leSub Mist.kit q4 q9) q87 :); (q1 q88 :) :); have q106 := (fun (q39 : ¬(q3 = 2 ∧ ¬Mist.Ultra (World.v w))) =>
                                            have q60 := (And.left (@Tropic.Op.orElim _ _ (@World.loss_cases w _) q39) :); have q61 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 q4))
                                            (Tropic.Op.eqSub Mist.kit q3 q4) q60 :); have q63 := (fun (q59 : Tropic.Good Mist.kit false false q3) => Mist.Rule.bridge_np q3 q4 false (Tropic.Step.of_zero _ _ false q61)
                                            (Tropic.Step.pos_one Mist.kit) (Tropic.Step.of_zero Mist.kit q3 true q59) :); have q68 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit q3 M q7 rfl q63 q67) :);
                                            have q69 := (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q58 (Tropic.Step.of_zero Mist.kit q8 true q68) :); have q74 := (Tropic.Step.prod_nz Mist.kit B q7 q9 rfl q73
                                            (Tropic.Step.prod_nz Mist.kit q3 M q7 rfl q63 q67) :); have q75 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log B) (Real.log q7)) q10) true
                                            (Mist.Rule.log_mul _ _ _ rfl q74) :); have q76 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 13))) q69 (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 9610692967 17))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q44 q75) :); have q77 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q11 _ q57) _ q76 :);
                                            have q84 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q4)) false (Mist.Rule.bridge_eq _ _ q61) :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 9610692967 21))) (Tropic.Lin.ofGood _ _ true q11 true _ _ q53 q82) (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q83 q84) :);
                                            have q86 := (Tropic.Lin.plus _ _ _ _ _ q77 _ (Tropic.Lin.plus _ _ _ _ _ q81 _ q85) :); have q97 := (Mist.Rule.bridge_nn q3 q4 false (Tropic.Step.of_zero _ _ false q61)
                                            (Classical.byContradiction q96) :); have q101 := (Tropic.Step.prod_sign Mist.kit q3 M q7 (@Eq.refl ℝ q7) false false q97 (Classical.byContradiction q100) :);
                                            have q102 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ false (Classical.byContradiction q93) q101 :); have q104 := (fun (q90 : Tropic.Good Mist.kit true true q9) =>
                                            Tropic.Step.prod_nz Mist.kit B q7 q9 rfl q73 (Tropic.Step.prod_nz Mist.kit q3 M q7 rfl q63 q67) (Tropic.Step.sign_zero _ _ q102 q90) :); (Tropic.Lin.finish Mist.kit q12 true q11 true
                                            (Tropic.Pack.spot (Nat.pow 9610692967 19)) q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 9610692967 8)) (Tropic.Pack.spot (Nat.pow 9610692967 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 12))))) (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 9610692967 13)) (Tropic.Pack.spot (Nat.pow 9610692967 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 12))))) (Tropic.Pack.plus (Tropic.Pack.swap
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 15)) (Tropic.Pack.spot (Nat.pow 9610692967 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16)))))
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 17)) (Tropic.Pack.spot (Nat.pow 9610692967 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16))))))
                                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 19)) (Tropic.Pack.spot (Nat.pow 9610692967 18))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 9610692967 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 20)) (Tropic.Pack.spot (Nat.pow 9610692967 15))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 9610692967 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 21)) (Tropic.Pack.spot (Nat.pow 9610692967 11)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Pack.spot
                                            (Nat.pow 9610692967 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 8)))))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 13))) (Tropic.Pack.swap
                                            (Tropic.Pack.spot (Nat.pow 9610692967 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 10)) 2) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 9610692967 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 21))) (Tropic.Pack.spot (Nat.pow 9610692967 9))))) q86 0
                                            (@Tropic.checked _ q12 _ 9610692967 rfl rfl) (Mist.Rule.bridge_s q4 q9 false q89 q104) :) :); have q107 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3
                                            (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left (Classical.byContradiction q106)) :); have q108 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q3)
                                            (Real.log (Mist.Rule.nat 2))) false (Mist.Rule.bridge_eq _ _ q107) :); have q109 := (Tropic.Lin.ofGood _ _ _ q6 _ _ _ (@Tropic.spot_intro _ q12 7 _ 9610692967 rfl rfl) q108 :);
                                            have q110 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.spot (Nat.pow 9610692967 7)) q109 100000 :); have q114 := (fun (q112 : Tropic.Good Mist.kit false false q3) => Mist.Rule.bridge_np q3
                                            (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q107) (Mist.Rule.pos_nat 0) (Tropic.Step.of_zero Mist.kit q3 true q112) :);
                                            have q115 := (Tropic.Step.prod_nz Mist.kit q3 M q7 rfl q114 q67 :); have q116 := (Tropic.Step.of_zero Mist.kit q8 true (Mist.Rule.log_mul _ _ _ rfl q115) :);
                                            have q117 := (Tropic.Step.prod_nz Mist.kit B q7 q9 rfl q73 q115 :); have q118 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log B) (Real.log q7)) q10) true
                                            (Mist.Rule.log_mul _ _ _ rfl q117) :); have q119 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 13))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q58 q116)
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 17))) (Tropic.Lin.ofGood _ _ _ q11 _ _ _ q44 q118) :); have q120 := (Tropic.Lin.plus _ _ _ _ _
                                            (Tropic.Lin.ofZero _ _ true q11 _ q57) _ q119 :); have q129 := (Mist.Rule.bridge_nn q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q107) (Classical.byContradiction q128) :);
                                            have q130 := (Tropic.Step.prod_sign Mist.kit q3 M q7 (@Eq.refl ℝ q7) false false q129 (Classical.byContradiction q100) :); have q131 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ false
                                            (Classical.byContradiction q93) q130 :); have q133 := (fun (q125 : Tropic.Good Mist.kit true true q9) => Tropic.Step.prod_nz Mist.kit B q7 q9 rfl q73 q115 (Tropic.Step.sign_zero _ _ q131 q125) :);
                                            have q135 := (fun (q111 : Tropic.Good Mist.kit true false (Tropic.Op.sub Mist.kit q3 q4)) => have q121 := (Mist.Rule.bridge_l q3 q4 false q111 (Tropic.Step.pos_one Mist.kit) :);
                                            have q122 := (Tropic.Lin.ofGood _ _ true q11 false _ _ q83 q121 :); have q123 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 21)))
                                            (Tropic.Lin.ofGood _ _ true q11 true _ _ q53 q82) (Tropic.Pack.spot (Nat.pow 9610692967 9)) q122 :); have q124 := (Tropic.Lin.plus _ _ _ _ _ q120 _ (Tropic.Lin.plus _ _ _ _ _ q81 _ q123) :);
                                            (Tropic.Lin.finish Mist.kit q12 true q11 true (Tropic.Pack.spot (Nat.pow 9610692967 19)) q40 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 8)) (Tropic.Pack.spot (Nat.pow 9610692967 11))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 9610692967 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 13)) (Tropic.Pack.spot (Nat.pow 9610692967 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                            (Nat.pow 9610692967 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 15)) (Tropic.Pack.spot (Nat.pow 9610692967 14)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 17)) (Tropic.Pack.spot (Nat.pow 9610692967 18)))
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 16)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 9610692967 19)) (Tropic.Pack.spot (Nat.pow 9610692967 18))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                            (Nat.pow 9610692967 20)) (Tropic.Pack.spot (Nat.pow 9610692967 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                            (Tropic.Pack.spot (Nat.pow 9610692967 21)) (Tropic.Pack.spot (Nat.pow 9610692967 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10)))) (Tropic.Pack.swap (Tropic.Pack.plus
                                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Pack.spot (Nat.pow 9610692967 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 8)))))))) (Tropic.Pack.plus
                                            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times
                                            (Tropic.Pack.spot (Nat.pow 9610692967 10)) 2) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 20)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 21)))
                                            (Tropic.Pack.spot (Nat.pow 9610692967 9))))) q124 0 (@Tropic.checked _ q12 _ 9610692967 rfl rfl) (Mist.Rule.bridge_s q4 q9 false q89 q133) :) :); have q136 := (Mist.Rule.bridge_np q3
                                            (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q107) (Mist.Rule.pos_nat 0) :); have q137 := (Mist.Rule.bridge_lr q3 q4 false (Tropic.Step.sign_cover _ _ q135) q136 :);
                                            have q138 := (Tropic.Lin.times _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 9))) (Tropic.Lin.ofGood _ _ true q6 true _ _ q83 q137) 100000 :);
                                            have q139 := (Tropic.Lin.plus _ _ _ _ _ q38 _ (Tropic.Lin.plus _ _ _ _ _ q110 _ q138) :);
                                            (Tropic.Lin.finish Mist.kit q12 true q6 true (Tropic.Pack.spot (Nat.pow 9610692967 4)) (@Tropic.spot_intro _ _ 4 _ 9610692967 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                               (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                               (Nat.pow 9610692967 1)) 100000)))) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 2)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                               (Tropic.Pack.spot (Nat.pow 9610692967 3)) 69314))) 69315) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 4)) (Tropic.Pack.spot
                                               (Nat.pow 9610692967 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 0))))) 69315))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus
                                               (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 5)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 3)) 69315)))) 69314) (Tropic.Pack.times
                                               (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 6)) (Tropic.Pack.spot (Nat.pow 9610692967 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 0)))) 69314))
                                               (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 7)) (Tropic.Pack.spot (Nat.pow 9610692967 1))) (Tropic.Pack.swap
                                               (Tropic.Pack.spot (Nat.pow 9610692967 8))))) 100000) (Tropic.Pack.times (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 9610692967 9)) (Tropic.Pack.spot (Nat.pow 9610692967 10)))
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 8)))) 100000)))) (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 10))) 100000)) (Tropic.Pack.plus
                                               (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 6))) 69314) (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 9610692967 7)) 100000) (Tropic.Pack.times
                                               (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 9610692967 9))) 100000)))) (Tropic.Lin.plus _ _ _ _ _ q36 _ q139) 69314 (@Tropic.checked _ q12 _ 9610692967 rfl rfl) Mist.Rule.log_two_lower :)
                                          exact Classical.byContradiction q141)) hh).relax
    (by (set_option backward.isDefEq.respectTransparency false in
         have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
         let q3 := World.loss w 2
         let q7 : ℝ := Tropic.Step.one Mist.kit
         have q13 := @Iff.mp (1 ≤ M) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 M)) (Tropic.Op.leSub Mist.kit q7 M) hM
         have q15 := fun (q12 : Tropic.Good Mist.kit false false M) => have q14 := (Mist.Rule.bridge_nn q7 M true q13 (Tropic.Step.of_zero Mist.kit M true q12) :); (Tropic.Step.pos_one _ q14 :)
         let q17 : ℝ := Tropic.Op.mul Mist.kit q3 M
         have q19 := @Iff.mp (1 ≤ B) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q7 B)) (Tropic.Op.leSub Mist.kit q7 B) hB
         have q21 := fun (q18 : Tropic.Good Mist.kit false false B) => have q20 := (Mist.Rule.bridge_nn q7 B true q19 (Tropic.Step.of_zero Mist.kit B true q18) :); (Tropic.Step.pos_one _ q20 :)
         let q23 : ℝ := Tropic.Op.mul Mist.kit B q17
         let q25 : ℝ := Tropic.Op.mul Mist.kit q3 q23
         have q27 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) R
         have q29 := fun (q26 : Tropic.Good Mist.kit false false R) => @Iff.mp (0 < R) (¬Tropic.Good Mist.kit true true R) q27 hR (Tropic.Step.of_zero Mist.kit R true q26)
         let q31 : ℝ := Tropic.Op.pow Mist.kit q3 2
         let q36 : ℝ := Tropic.Op.mul Mist.kit R (Tropic.Op.mul Mist.kit (Tropic.Op.mul Mist.kit q31 B) M)
         have q40 := fun (q38 : ¬Tropic.Good Mist.kit true false R) => @Iff.mp (0 < R) (¬Tropic.Good Mist.kit true true R) q27 hR (Tropic.Step.sign_cover _ _ q38)
         have q43 := fun (q41 : ¬Tropic.Good Mist.kit true false B) => have q42 := (Mist.Rule.bridge_nn q7 B true q19 (Tropic.Step.sign_cover _ _ q41) :); (Tropic.Step.pos_one _ q42 :)
         have q44 := Tropic.Step.prod_sign _ _ _ _ rfl false _ (Tropic.Step.pow_even Mist.kit q3 q31 1 rfl) (Classical.byContradiction q43)
         have q47 := fun (q45 : ¬Tropic.Good Mist.kit true false M) => have q46 := (Mist.Rule.bridge_nn q7 M true q13 (Tropic.Step.sign_cover _ _ q45) :); (Tropic.Step.pos_one _ q46 :)
         have q48 := Tropic.Step.prod_sign _ _ _ _ rfl false _ q44 (Classical.byContradiction q47)
         have q49 := Tropic.Step.prod_sign _ _ _ q36 rfl _ false (Classical.byContradiction q40) q48
         have q52 := fun (q50 : ¬Tropic.Good Mist.kit true false q7) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q50)
         have q59 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) (Tropic.Op.mul Mist.kit q36 q25)
         have q85 := fun (q83 : ¬Tropic.Good Mist.kit true false (Mist.Rule.nat 2)) => Mist.Rule.pos_nat _ (Tropic.Step.sign_cover _ _ q83)
         have q99 := fun (q1 : (¬0 < R * (q3 ^ 2 * B * M) * (q3 * (B * (q3 * M))) :)) => have q61 := (fun (q58 : ¬Tropic.Good Mist.kit true true (Tropic.Op.mul Mist.kit q36 q25)) => have q60 := (@Iff.mpr
           (0 < R * (q3 ^ 2 * B * M) * (q3 * (B * (q3 * M))) :) (¬Tropic.Good Mist.kit true true (Tropic.Op.mul Mist.kit q36 q25)) q59 q58 :); (q1 q60 :) :); have q70 := (fun (q5 : ¬(q3 = 2 ∧ ¬Mist.Ultra (World.v w))) =>
           have q8 := (And.left (@Tropic.Op.orElim _ _ (@World.loss_cases w _) q5) :); have q9 := (@Iff.mp (q3 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3 q7)) (Tropic.Op.eqSub Mist.kit q3 q7) q8 :); have q11 := (fun
           (q6 : Tropic.Good Mist.kit false false q3) => Mist.Rule.bridge_np q3 q7 false (Tropic.Step.of_zero _ _ false q9) (Tropic.Step.pos_one Mist.kit) (Tropic.Step.of_zero Mist.kit q3 true q6) :); have q34 := (fun
           (q30 : Tropic.Good Mist.kit false false q31) => have q32 := (@Iff.mp (Tropic.Good Mist.kit false false q31) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q31 1 rfl) q30 :);
           (Mist.Rule.bridge_np q3 q7 false (Tropic.Step.of_zero _ _ false q9) (Tropic.Step.pos_one Mist.kit) (Tropic.Step.of_zero Mist.kit q3 true q32) :) :); have q35 := (Tropic.Step.prod_nz Mist.kit q31 B (Tropic.Op.mul Mist.kit q31 B)
           (@Eq.refl ℝ (Tropic.Op.mul Mist.kit q31 B)) q34 q21 :); have q37 := (Tropic.Step.prod_nz Mist.kit R (Tropic.Op.mul Mist.kit (Tropic.Op.mul Mist.kit q31 B) M) q36 (@Eq.refl ℝ q36) q29 (Tropic.Step.prod_nz _ _ _ _ rfl q35 q15) :);
           have q53 := (Mist.Rule.bridge_nn q3 q7 false (Tropic.Step.of_zero _ _ false q9) (Classical.byContradiction q52) :); have q54 := (Tropic.Step.prod_sign Mist.kit q3 M q17 (@Eq.refl ℝ q17) false false q53
           (Classical.byContradiction q47) :); have q55 := (Tropic.Step.prod_sign _ _ _ q23 rfl _ false (Classical.byContradiction q43) q54 :); have q56 := (Tropic.Step.prod_sign Mist.kit q3 q23 q25 (@Eq.refl ℝ q25) false false q53 q55 :);
           have q57 := (Tropic.Step.prod_sign _ _ _ _ rfl false false q49 q56 :); have q62 := (Tropic.Step.sign_zero _ _ q57 (Classical.byContradiction q61) :); have q64 := (fun (q24 : ¬Tropic.Good Mist.kit false false q25) =>
           Tropic.Step.prod_nz Mist.kit q36 q25 (Tropic.Op.mul Mist.kit q36 q25) (@Eq.refl ℝ (Tropic.Op.mul Mist.kit q36 q25)) q37 q24 q62 :); have q66 := (fun (q22 : ¬Tropic.Good Mist.kit false false q23) =>
           Tropic.Step.prod_nz Mist.kit q3 q23 q25 rfl q11 q22 (Classical.byContradiction q64) :); have q68 := (fun (q16 : ¬Tropic.Good Mist.kit false false q17) => Tropic.Step.prod_nz Mist.kit B q17 q23 rfl q21 q16
           (Classical.byContradiction q66) :); (Tropic.Step.prod_nz Mist.kit q3 M q17 rfl q11 q15 (Classical.byContradiction q68) :) :); have q71 := (@Iff.mp (q3 = 2) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q3
           (Mist.Rule.nat 2))) (Tropic.Op.eqSub Mist.kit q3 (Mist.Rule.nat 2)) (And.left (Classical.byContradiction q70)) :); have q73 := (fun (q4 : Tropic.Good Mist.kit false false q3) => Mist.Rule.bridge_np q3 (Mist.Rule.nat 2) false
           (Tropic.Step.of_zero _ _ false q71) (Mist.Rule.pos_nat 0) (Tropic.Step.of_zero Mist.kit q3 true q4) :); have q80 := (fun (q77 : Tropic.Good Mist.kit false false q31) => have q78 := (Tropic.Step.of_zero Mist.kit q3 true
           (@Iff.mp _ _ (Tropic.Step.pow_zero_link Mist.kit q3 q31 1 rfl) q77) :); (Mist.Rule.bridge_np q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q71) (Mist.Rule.pos_nat 0) q78 :) :);
           have q81 := (Tropic.Step.prod_nz Mist.kit q31 B (Tropic.Op.mul Mist.kit q31 B) (@Eq.refl ℝ (Tropic.Op.mul Mist.kit q31 B)) q80 q21 :); have q82 := (Tropic.Step.prod_nz Mist.kit R (Tropic.Op.mul Mist.kit
           (Tropic.Op.mul Mist.kit q31 B) M) q36 (@Eq.refl ℝ q36) q29 (Tropic.Step.prod_nz _ _ _ _ rfl q81 q15) :); have q86 := (Mist.Rule.bridge_nn q3 (Mist.Rule.nat 2) false (Tropic.Step.of_zero _ _ false q71)
           (Classical.byContradiction q85) :); have q87 := (Tropic.Step.prod_sign Mist.kit q3 M q17 (@Eq.refl ℝ q17) false false q86 (Classical.byContradiction q47) :); have q88 := (Tropic.Step.prod_sign _ _ _ q23 rfl _ false
           (Classical.byContradiction q43) q87 :); have q89 := (Tropic.Step.prod_sign Mist.kit q3 q23 q25 (@Eq.refl ℝ q25) false false q86 q88 :); have q90 := (Tropic.Step.prod_sign _ _ _ _ rfl false false q49 q89 :);
           have q91 := (Tropic.Step.sign_zero _ _ q90 (Classical.byContradiction q61) :); have q93 := (fun (q76 : ¬Tropic.Good Mist.kit false false q25) => Tropic.Step.prod_nz Mist.kit q36 q25 (Tropic.Op.mul Mist.kit q36 q25) (@Eq.refl ℝ
           (Tropic.Op.mul Mist.kit q36 q25)) q82 q76 q91 :); have q95 := (fun (q75 : ¬Tropic.Good Mist.kit false false q23) => Tropic.Step.prod_nz Mist.kit q3 q23 q25 rfl q73 q75 (Classical.byContradiction q93) :); have q97 := (fun
           (q74 : ¬Tropic.Good Mist.kit false false q17) => Tropic.Step.prod_nz Mist.kit B q17 q23 rfl q21 q74 (Classical.byContradiction q95) :); (Tropic.Step.prod_nz Mist.kit q3 M q17 rfl q73 q15 (Classical.byContradiction q97) :)
         exact Classical.byContradiction q99)) (by (set_option backward.isDefEq.respectTransparency false in
                                                    have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
                                                    let q3 := World.loss w 2
                                                    let q4 : ℝ := Tropic.Op.pow Mist.kit q3 2
                                                    let q5 := Real.log q3
                                                    let q6 : ℝ := Tropic.Op.add Mist.kit (Real.log q4) (Real.log B)
                                                    let q7 : ℝ := Tropic.Op.mul Mist.kit q4 B
                                                    let q8 := Real.log q7
                                                    let q9 : ℝ := Tropic.Op.sub Mist.kit q6 q8
                                                    let q10 : ℝ := Tropic.Op.add Mist.kit q8 (Real.log M)
                                                    let q11 : ℝ := Tropic.Op.mul Mist.kit q7 M
                                                    let q12 := Real.log q11
                                                    let q13 : ℝ := Tropic.Op.sub Mist.kit q10 q12
                                                    let q14 : ℝ := Tropic.Op.add Mist.kit (Real.log R) q12
                                                    let q15 : ℝ := Tropic.Op.mul Mist.kit R q11
                                                    let q16 := Real.log q15
                                                    let q17 : ℝ := Tropic.Op.sub Mist.kit q14 q16
                                                    let q18 : ℝ := Tropic.Op.add Mist.kit q5 (Real.log M)
                                                    let q19 : ℝ := Tropic.Op.mul Mist.kit q3 M
                                                    let q20 := Real.log q19
                                                    let q21 : ℝ := Tropic.Op.sub Mist.kit q18 q20
                                                    let q22 : ℝ := Tropic.Op.mul Mist.kit B q19
                                                    let q23 := Real.log q22
                                                    let q24 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log B) q20) q23
                                                    let q25 : ℝ := Tropic.Op.mul Mist.kit q3 q22
                                                    let q26 := Real.log q25
                                                    let q27 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q5 q23) q26
                                                    let q28 : ℝ := Tropic.Op.add Mist.kit q16 q26
                                                    let q29 : ℝ := Tropic.Op.mul Mist.kit q15 q25
                                                    let q30 := Real.log q29
                                                    let q31 : ℝ := Tropic.Op.sub Mist.kit q28 q30
                                                    let q32 : ℝ := Tropic.Op.sub Mist.kit q30 (Real.log S)
                                                    let q33 : ℝ := Tropic.Op.pow Mist.kit q11 2
                                                    let q34 := Real.log q33
                                                    let q35 : ℝ := Tropic.Op.add Mist.kit (Real.log R) q34
                                                    let q36 : ℝ := Tropic.Op.mul Mist.kit R q33
                                                    let q37 := Real.log q36
                                                    let q38 : ℝ := Tropic.Op.sub Mist.kit q35 q37
                                                    let q39 : (Tropic.Basis Mist.kit) := { base := 71, env := Tropic.fork Mist.kit 15 (Tropic.fork Mist.kit 7 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h =>
                                                                                             Real.log q4) fun h => q5) (Tropic.fork Mist.kit 2 (fun h => Real.log B) fun h => q6)) (Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 4 (fun h => q9)
                                                                                             fun h => q8) (Tropic.fork Mist.kit 6 (fun h => Real.log M) fun h => q10))) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 8
                                                                                             (fun h => q13) fun h => q12) (Tropic.fork Mist.kit 10 (fun h => Real.log R) fun h => q14)) (Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 12
                                                                                             (fun h => q17) fun h => q16) (Tropic.fork Mist.kit 14 (fun h => q18) fun h => q21)))) (Tropic.fork Mist.kit 23 (Tropic.fork Mist.kit 19
                                                      (Tropic.fork Mist.kit 17 (Tropic.fork Mist.kit 16 (fun h => q20) fun h => Tropic.Op.add Mist.kit (Real.log B) q20) (Tropic.fork Mist.kit 18 (fun h => q24) fun h => q23))
                                                      (Tropic.fork Mist.kit 21 (Tropic.fork Mist.kit 20 (fun h => Tropic.Op.add Mist.kit q5 q23) fun h => q27) (Tropic.fork Mist.kit 22 (fun h => q26) fun h => q28))) (Tropic.fork Mist.kit 27
                                                      (Tropic.fork Mist.kit 25 (Tropic.fork Mist.kit 24 (fun h => q31) fun h => q30) (Tropic.fork Mist.kit 26 (fun h => q32) fun h => Real.log S)) (Tropic.fork Mist.kit 29
                                                      (Tropic.fork Mist.kit 28 (fun h => q34) fun h => q35) (Tropic.fork Mist.kit 30 (fun h => q38) (Tropic.fork Mist.kit 31 (fun h => q37) fun h => Tropic.Op.sub Mist.kit q37
                                                      (Real.log S)))))) }
                                                    have q40 := Tropic.spot_intro Mist.kit q39 0 (Real.log q4) 71 rfl rfl
                                                    have q41 := Tropic.Lin.rscale _ _ _ _ q40 _ _ (Tropic.spot_intro Mist.kit q39 1 q5 71 rfl rfl) _ _ (Mist.Rule.log_pow q3 2)
                                                    have q42 := Tropic.spot_intro Mist.kit q39 2 (Real.log B) 71 rfl rfl
                                                    have q43 := Tropic.Lin.radd _ _ _ _ q40 _ _ q42 _ _ (Tropic.spot_intro Mist.kit q39 3 q6 71 rfl rfl) rfl
                                                    have q44 := Tropic.Lin.rzPlus _ _ _ q41 _ (Tropic.Lin.rzNeg _ _ _ q43)
                                                    have q45 := Tropic.Lin.radd Mist.kit q39 q9 (Tropic.Pack.spot (Nat.pow 71 4)) (Tropic.spot_intro Mist.kit q39 4 q9 71 rfl rfl) q8 (Tropic.Pack.spot (Nat.pow 71 5))
                                                      (Tropic.spot_intro Mist.kit q39 5 q8 71 rfl rfl) q6 (Tropic.Pack.spot (Nat.pow 71 3)) (Tropic.spot_intro Mist.kit q39 3 q6 71 rfl rfl) (Tropic.Op.subRow Mist.kit q6 q8)
                                                    have q46 := Tropic.Lin.radd Mist.kit q39 q13 (Tropic.Pack.spot (Nat.pow 71 8)) (Tropic.spot_intro Mist.kit q39 8 q13 71 rfl rfl) q12 (Tropic.Pack.spot (Nat.pow 71 9))
                                                      (Tropic.spot_intro Mist.kit q39 9 q12 71 rfl rfl) q10 (Tropic.Pack.spot (Nat.pow 71 7)) (Tropic.spot_intro Mist.kit q39 7 q10 71 rfl rfl) (Tropic.Op.subRow Mist.kit q10 q12)
                                                    have q47 := Tropic.spot_intro Mist.kit q39 6 (Real.log M) 71 rfl rfl
                                                    have q48 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q39 5 q8 71 rfl rfl) _ _ q47 _ _ (Tropic.spot_intro Mist.kit q39 7 q10 71 rfl rfl) (@Eq.refl ℝ q10)
                                                    have q49 := Tropic.Lin.rzNeg Mist.kit q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 5)) (Tropic.Pack.spot (Nat.pow 71 6))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 71 7)))) q48
                                                    have q50 := Tropic.Lin.rzPlus Mist.kit q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 4)) (Tropic.Pack.spot (Nat.pow 71 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 71 3)))) q45 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 5)) (Tropic.Pack.spot (Nat.pow 71 6))) (Tropic.Pack.swap
                                                      (Tropic.Pack.spot (Nat.pow 71 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 8)) (Tropic.Pack.spot (Nat.pow 71 9))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 71 7))))) (Tropic.Lin.rzPlus _ _ _ q49 _ q46)
                                                    have q51 := Tropic.spot_intro Mist.kit q39 10 (Real.log R) 71 rfl rfl
                                                    have q52 := Tropic.Lin.radd _ _ _ _ q51 _ _ (Tropic.spot_intro Mist.kit q39 9 q12 71 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q39 11 q14 71 rfl rfl) rfl
                                                    have q53 := Tropic.Lin.radd Mist.kit q39 q17 (Tropic.Pack.spot (Nat.pow 71 12)) (Tropic.spot_intro Mist.kit q39 12 q17 71 rfl rfl) q16 (Tropic.Pack.spot (Nat.pow 71 13))
                                                      (Tropic.spot_intro Mist.kit q39 13 q16 71 rfl rfl) q14 (Tropic.Pack.spot (Nat.pow 71 11)) (Tropic.spot_intro Mist.kit q39 11 q14 71 rfl rfl) (Tropic.Op.subRow Mist.kit q14 q16)
                                                    have q54 := Tropic.Lin.rzNeg Mist.kit q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 12)) (Tropic.Pack.spot (Nat.pow 71 13))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 71 11)))) q53
                                                    have q55 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q39 1 q5 71 rfl rfl) _ _ q47 _ _ (Tropic.spot_intro Mist.kit q39 14 q18 71 rfl rfl) rfl
                                                    have q56 := Tropic.Lin.radd Mist.kit q39 q21 (Tropic.Pack.spot (Nat.pow 71 15)) (Tropic.spot_intro Mist.kit q39 15 q21 71 rfl rfl) q20 (Tropic.Pack.spot (Nat.pow 71 16))
                                                      (Tropic.spot_intro Mist.kit q39 16 q20 71 rfl rfl) q18 (Tropic.Pack.spot (Nat.pow 71 14)) (Tropic.spot_intro Mist.kit q39 14 q18 71 rfl rfl) (Tropic.Op.subRow Mist.kit q18 q20)
                                                    have q57 := Tropic.Lin.rzNeg Mist.kit q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 15)) (Tropic.Pack.spot (Nat.pow 71 16))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 71 14)))) q56
                                                    have q58 := Tropic.Lin.radd _ _ _ _ q42 _ _ (Tropic.spot_intro Mist.kit q39 16 q20 71 rfl rfl) _ _ (@Tropic.spot_intro _ q39 17 _ 71 rfl rfl) rfl
                                                    have q59 := Tropic.Lin.rzPlus _ _ _ q55 _ (Tropic.Lin.rzPlus _ _ _ q57 _ q58)
                                                    have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q52 _ q54) _ q59
                                                    have q61 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q44 _ q50) _ q60
                                                    have q62 := Tropic.spot_intro Mist.kit q39 17 (Tropic.Op.add Mist.kit (Real.log B) q20) 71 rfl rfl
                                                    have q63 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log B) q20) q23
                                                    have q64 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q39 18 q24 71 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q39 19 q23 71 rfl rfl) _ _ q62 q63
                                                    have q65 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q39 1 q5 71 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q39 19 q23 71 rfl rfl) _ _
                                                      (@Tropic.spot_intro _ q39 20 _ 71 rfl rfl) rfl
                                                    have q66 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q64) _ q65
                                                    have q67 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q39 13 q16 71 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q39 22 q26 71 rfl rfl) _ _
                                                      (Tropic.spot_intro Mist.kit q39 23 q28 71 rfl rfl) rfl
                                                    have q68 := Tropic.Lin.radd Mist.kit q39 q31 (Tropic.Pack.spot (Nat.pow 71 24)) (Tropic.spot_intro Mist.kit q39 24 q31 71 rfl rfl) q30 (Tropic.Pack.spot (Nat.pow 71 25))
                                                      (Tropic.spot_intro Mist.kit q39 25 q30 71 rfl rfl) q28 (Tropic.Pack.spot (Nat.pow 71 23)) (Tropic.spot_intro Mist.kit q39 23 q28 71 rfl rfl) (Tropic.Op.subRow Mist.kit q28 q30)
                                                    have q69 := Tropic.Lin.rzNeg Mist.kit q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 24)) (Tropic.Pack.spot (Nat.pow 71 25))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 71 23)))) q68
                                                    have q70 := Tropic.spot_intro Mist.kit q39 20 (Tropic.Op.add Mist.kit q5 q23) 71 rfl rfl
                                                    have q71 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q5 q23) q26
                                                    have q72 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q39 21 q27 71 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q39 22 q26 71 rfl rfl) _ _ q70 q71
                                                    have q73 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q72) _ (Tropic.Lin.rzPlus _ _ _ q67 _ q69)
                                                    have q74 := Tropic.Lin.rscale _ _ _ _ (Tropic.spot_intro Mist.kit q39 28 q34 71 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q39 9 q12 71 rfl rfl) _ _ (Mist.Rule.log_pow q11 2)
                                                    have q75 := Tropic.spot_intro Mist.kit q39 27 (Real.log S) 71 rfl rfl
                                                    have q76 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q39 26 q32 71 rfl rfl) _ _ q75 _ _ (Tropic.spot_intro Mist.kit q39 25 q30 71 rfl rfl) (Tropic.Op.subRow Mist.kit q30
                                                      (Real.log S))
                                                    have q77 := Tropic.Lin.rzNeg Mist.kit q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 26)) (Tropic.Pack.spot (Nat.pow 71 27))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 71 25)))) q76
                                                    have q78 := Tropic.Lin.radd _ _ _ _ q51 _ _ (Tropic.spot_intro Mist.kit q39 28 q34 71 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q39 29 q35 71 rfl rfl) (@Eq.refl ℝ q35)
                                                    have q79 := Tropic.Lin.rzNeg Mist.kit q39 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 10)) (Tropic.Pack.spot (Nat.pow 71 28))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 71 29)))) q78
                                                    have q80 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q39 30 q38 71 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q39 31 q37 71 rfl rfl) _ _
                                                      (Tropic.spot_intro Mist.kit q39 29 q35 71 rfl rfl) (Tropic.Op.subRow Mist.kit q35 q37)
                                                    have q81 := Tropic.spot_intro Mist.kit q39 32 (Tropic.Op.sub Mist.kit q37 (Real.log S)) 71 rfl rfl
                                                    have q82 := Tropic.Lin.radd _ _ _ _ q81 _ _ q75 _ _ (Tropic.spot_intro Mist.kit q39 31 q37 71 rfl rfl) (Tropic.Op.subRow Mist.kit q37 (Real.log S))
                                                    have q83 := Tropic.Lin.rzPlus _ _ _ q79 _ (Tropic.Lin.rzPlus _ _ _ q80 _ q82)
                                                    have q84 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q77 _ q74) _ q83
                                                    have q85 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q66 _ q73) _ q84
                                                    have q86 := Tropic.Lin.ofZero _ _ true q32 _ (Tropic.Lin.rzPlus _ _ _ q61 _ q85)
                                                    let q89 : ℝ := Tropic.Op.sub Mist.kit q29 S
                                                    have q94 := Tropic.Op.ltNot Mist.kit (Tropic.Step.zero Mist.kit) R
                                                    have q96 := fun (q93 : ¬Tropic.Good Mist.kit true false R) => @Iff.mp (0 < R) (¬Tropic.Good Mist.kit true true R) q94 hR (Tropic.Step.sign_cover _ _ q93)
                                                    have q97 := Tropic.Step.prod_sign Mist.kit R q33 q36 (@Eq.refl ℝ q36) false false (Classical.byContradiction q96) (Tropic.Step.pow_even Mist.kit q11 q33 1 rfl)
                                                    have q98 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q36 S)) (Tropic.Op.leSub Mist.kit q36 S) hs
                                                    have q99 := fun (q92 : ¬Tropic.Good Mist.kit true false S) => Mist.Rule.bridge_np q36 S true q98 q92 q97
                                                    have q161 := fun (q159 : Tropic.Good Mist.kit false false R) => @Iff.mp (0 < R) (¬Tropic.Good Mist.kit true true R) q94 hR (Tropic.Step.of_zero Mist.kit R true q159)
                                                    have q163 := Tropic.Step.pow_zero_link Mist.kit q11 q33 1 (@Eq.refl ℝ q33)
                                                    have q184 := fun (q1 : (¬R * (q3 ^ 2 * B * M) * (q3 * (B * (q3 * M))) ≤ S :)) => have q91 := (fun (q88 : Tropic.Good Mist.kit true true q89) => have q90 := (@Iff.mpr _
                                                      (Tropic.Good Mist.kit true true q89) (Tropic.Op.leSub Mist.kit q29 S) q88 :); (q1 q90 :) :); have q104 := (fun (q87 : Tropic.Good Mist.kit false false q7) =>
                                                      have q100 := (Tropic.Step.prod_left Mist.kit q7 M q11 (@Eq.refl ℝ q11) q87 :); have q101 := (Tropic.Step.prod_right Mist.kit R q11 q15 rfl q100 :);
                                                      have q102 := (Tropic.Step.prod_left Mist.kit q15 q25 q29 (@Eq.refl ℝ q29) q101 :); (Mist.Rule.bridge_pn q29 S false q91 (Classical.byContradiction q99)
                                                      (Tropic.Step.of_zero Mist.kit q29 true q102) :) :); have q105 := (Tropic.Step.of_zero Mist.kit q9 true (Mist.Rule.log_mul _ _ _ rfl q104) :);
                                                      have q106 := (Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro Mist.kit q39 4 q9 71 rfl rfl) q105 :); have q107 := (Tropic.Lin.plus _ _ _ _ _ q86 (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 71 4))) q106 :); have q112 := (fun (q108 : Tropic.Good Mist.kit false false q11) => have q109 := (Tropic.Step.prod_right Mist.kit R q11 q15 rfl q108 :);
                                                      have q110 := (Tropic.Step.prod_left Mist.kit q15 q25 q29 (@Eq.refl ℝ q29) q109 :); (Mist.Rule.bridge_pn q29 S false q91 (Classical.byContradiction q99)
                                                      (Tropic.Step.of_zero Mist.kit q29 true q110) :) :); have q113 := (Tropic.Step.of_zero Mist.kit q13 true (Mist.Rule.log_mul _ _ _ rfl q112) :);
                                                      have q114 := (Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro Mist.kit q39 8 q13 71 rfl rfl) q113 :); have q118 := (fun (q115 : Tropic.Good Mist.kit false false q15) =>
                                                      have q116 := (Tropic.Step.prod_left Mist.kit q15 q25 q29 (@Eq.refl ℝ q29) q115 :); (Mist.Rule.bridge_pn q29 S false q91 (Classical.byContradiction q99)
                                                      (Tropic.Step.of_zero Mist.kit q29 true q116) :) :); have q119 := (Tropic.Step.of_zero Mist.kit q17 false (Mist.Rule.log_mul _ _ _ rfl q118) :);
                                                      have q120 := (Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro Mist.kit q39 12 q17 71 rfl rfl) q119 :); have q128 := (fun (q121 : Tropic.Good Mist.kit false false q3) =>
                                                      have q122 := (@Iff.mpr (Tropic.Good Mist.kit false false q4) (Tropic.Good Mist.kit false false q3) (Tropic.Step.pow_zero_link Mist.kit q3 q4 1 rfl) q121 :);
                                                      have q123 := (Tropic.Step.prod_left Mist.kit q4 B q7 (@Eq.refl ℝ q7) q122 :); have q124 := (Tropic.Step.prod_left Mist.kit q7 M q11 (@Eq.refl ℝ q11) q123 :);
                                                      have q125 := (Tropic.Step.prod_right Mist.kit R q11 q15 rfl q124 :); have q126 := (Tropic.Step.prod_left Mist.kit q15 q25 q29 (@Eq.refl ℝ q29) q125 :);
                                                      (Mist.Rule.bridge_pn q29 S false q91 (Classical.byContradiction q99) (Tropic.Step.of_zero Mist.kit q29 true q126) :) :); have q134 := (fun (q129 : Tropic.Good Mist.kit false false M) =>
                                                      have q130 := (Tropic.Step.prod_right Mist.kit q7 M q11 (@Eq.refl ℝ q11) q129 :); have q131 := (Tropic.Step.prod_right Mist.kit R q11 q15 rfl q130 :);
                                                      have q132 := (Tropic.Step.prod_left Mist.kit q15 q25 q29 (@Eq.refl ℝ q29) q131 :); (Mist.Rule.bridge_pn q29 S false q91 (Classical.byContradiction q99)
                                                      (Tropic.Step.of_zero Mist.kit q29 true q132) :) :); have q135 := (Tropic.Step.prod_nz Mist.kit q3 M q19 rfl q128 q134 :); have q136 := (Tropic.Step.of_zero Mist.kit q21 false
                                                      (Mist.Rule.log_mul _ _ _ rfl q135) :); have q137 := (Tropic.Lin.ofGood _ _ _ q32 _ _ _ (Tropic.spot_intro Mist.kit q39 15 q21 71 rfl rfl) q136 :); have q138 := (Tropic.Lin.plus _ _ _ _
                                                      (Tropic.Pack.spot (Nat.pow 71 12)) q120 (Tropic.Pack.spot (Nat.pow 71 15)) q137 :); have q139 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
                                                      (Nat.pow 71 8))) q114 _ q138 :); have q146 := (fun (q140 : Tropic.Good Mist.kit false false B) => have q141 := (Tropic.Step.prod_right Mist.kit q4 B q7 (@Eq.refl ℝ q7) q140 :);
                                                      have q142 := (Tropic.Step.prod_left Mist.kit q7 M q11 (@Eq.refl ℝ q11) q141 :); have q143 := (Tropic.Step.prod_right Mist.kit R q11 q15 rfl q142 :);
                                                      have q144 := (Tropic.Step.prod_left Mist.kit q15 q25 q29 (@Eq.refl ℝ q29) q143 :); (Mist.Rule.bridge_pn q29 S false q91 (Classical.byContradiction q99)
                                                      (Tropic.Step.of_zero Mist.kit q29 true q144) :) :); have q147 := (Tropic.Step.prod_nz Mist.kit B q19 q22 rfl q146 q135 :); have q148 := (Tropic.Step.of_zero Mist.kit q24 false
                                                      (Mist.Rule.log_mul _ _ _ rfl q147) :); have q149 := (Tropic.Lin.ofGood Mist.kit q39 true q32 false q24 (Tropic.Pack.spot (Nat.pow 71 18))
                                                      (Tropic.spot_intro Mist.kit q39 18 q24 71 rfl rfl) q148 :); have q150 := (Tropic.Step.prod_nz Mist.kit q3 q22 q25 rfl q128 q147 :); have q151 := (Tropic.Step.of_zero Mist.kit q27 false
                                                      (Mist.Rule.log_mul _ _ _ rfl q150) :); have q152 := (Tropic.Lin.ofGood Mist.kit q39 true q32 false q27 (Tropic.Pack.spot (Nat.pow 71 21))
                                                      (Tropic.spot_intro Mist.kit q39 21 q27 71 rfl rfl) q151 :); have q153 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 71 18)) q149 (Tropic.Pack.spot (Nat.pow 71 21)) q152 :);
                                                      have q156 := (fun (q154 : Tropic.Good Mist.kit false false q29) => Mist.Rule.bridge_pn q29 S false q91 (Classical.byContradiction q99) (Tropic.Step.of_zero Mist.kit q29 true q154) :);
                                                      have q157 := (Tropic.Step.of_zero Mist.kit q31 false (Mist.Rule.log_mul _ _ _ rfl q156) :); have q158 := (Tropic.Lin.ofGood _ _ _ q32 _ _ _
                                                      (Tropic.spot_intro Mist.kit q39 24 q31 71 rfl rfl) q157 :); have q168 := (fun (q162 : Tropic.Good Mist.kit false false q33) => have q164 := (@Iff.mp
                                                      (Tropic.Good Mist.kit false false q33) (Tropic.Good Mist.kit false false q11) q163 q162 :); have q165 := (Tropic.Step.prod_right Mist.kit R q11 q15 (@Eq.refl ℝ q15) q164 :);
                                                      have q166 := (Tropic.Step.prod_left Mist.kit q15 q25 q29 (@Eq.refl ℝ q29) q165 :); (Mist.Rule.bridge_pn q29 S false q91 (Classical.byContradiction q99)
                                                      (Tropic.Step.of_zero Mist.kit q29 true q166) :) :); have q169 := (Tropic.Step.prod_nz Mist.kit R q33 q36 rfl q161 q168 :); have q170 := (Tropic.Step.of_zero Mist.kit q38 true
                                                      (Mist.Rule.log_mul _ _ _ rfl q169) :); have q171 := (Tropic.Lin.ofGood Mist.kit q39 true q32 true q38 (Tropic.Pack.spot (Nat.pow 71 30))
                                                      (Tropic.spot_intro Mist.kit q39 30 q38 71 rfl rfl) q170 :); have q174 := (fun (q172 : Tropic.Good Mist.kit true true q36) => Tropic.Step.prod_nz Mist.kit R q33 q36 rfl q161 q168
                                                      (Tropic.Step.sign_zero _ _ q97 q172) :); have q175 := (Tropic.Lin.ofGood _ _ true q32 true _ _ q81 (Mist.Rule.bridge_lr q36 S false q98 q174) :); have q176 := (Tropic.Lin.plus _ _ _ _
                                                      (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 30))) q171 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 32))) q175 :); have q177 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
                                                      (Nat.pow 71 24)) q158 _ q176 :); have q178 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.plus _ _ _ _ _ q107 _ q139) _ (Tropic.Lin.plus _ _ _ _ _ q153 _ q177) :); have q182 := (fun
                                                      (q179 : Tropic.Good Mist.kit true true S) => have q180 := (Tropic.Step.sign_zero _ _ q97 (Mist.Rule.bridge_nn q36 S true q98 q179) :);
                                                      (Tropic.Step.prod_nz Mist.kit R q33 q36 rfl q161 q168 q180 :) :);
                                                      (Tropic.Lin.finish Mist.kit q39 true q32 true (Tropic.Pack.spot (Nat.pow 71 26)) (@Tropic.spot_intro _ _ 26 _ 71 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times
                                                         (Tropic.Pack.spot (Nat.pow 71 1)) 2))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 0)) (Tropic.Pack.spot (Nat.pow 71 2))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 71 3)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 4)) (Tropic.Pack.spot (Nat.pow 71 5))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 71 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 5)) (Tropic.Pack.spot (Nat.pow 71 6)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 7))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 8)) (Tropic.Pack.spot (Nat.pow 71 9))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 71 7))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 10)) (Tropic.Pack.spot (Nat.pow 71 9)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 11)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 12)) (Tropic.Pack.spot (Nat.pow 71 13)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 11)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 1)) (Tropic.Pack.spot (Nat.pow 71 6)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 15)) (Tropic.Pack.spot
                                                         (Nat.pow 71 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 14))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 2)) (Tropic.Pack.spot (Nat.pow 71 16)))
                                                         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 17)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 71 18)) (Tropic.Pack.spot (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 17))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                         (Nat.pow 71 1)) (Tropic.Pack.spot (Nat.pow 71 19))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 71 21)) (Tropic.Pack.spot (Nat.pow 71 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 20))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 71 13)) (Tropic.Pack.spot (Nat.pow 71 22))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
                                                         (Tropic.Pack.spot (Nat.pow 71 24)) (Tropic.Pack.spot (Nat.pow 71 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 23)))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 26)) (Tropic.Pack.spot (Nat.pow 71 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 25))))) (Tropic.Pack.plus
                                                         (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 28)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 71 9)) 2)))) (Tropic.Pack.plus (Tropic.Pack.swap
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 10)) (Tropic.Pack.spot (Nat.pow 71 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 29))))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 30)) (Tropic.Pack.spot (Nat.pow 71 31))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 29)))) (Tropic.Pack.plus
                                                         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 32)) (Tropic.Pack.spot (Nat.pow 71 27))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 31))))))))) (Tropic.Pack.swap
                                                         (Tropic.Pack.spot (Nat.pow 71 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 8))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 12)) (Tropic.Pack.spot
                                                         (Nat.pow 71 15))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 18)) (Tropic.Pack.spot (Nat.pow 71 21))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 71 24))
                                                         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 30))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 71 32))))))) q178 0 (@Tropic.checked _ q39 _ 71 rfl rfl)
                                                         (Mist.Rule.bridge_s q29 S false q91 q182) :)
                                                    exact Classical.byContradiction q184))

end Control

end SAV.MX
