-- Changed for Lean 4.33.1 / Mathlib v4.33.1 (see BACKPORT.patch).
module
public import OAI.NumberTheory.ShaAV.Disc.Eval

/-!
# Polynomial Lipschitz estimates

We use only the coefficient bounds, degree and number of terms.
-/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.World

open MvPolynomial

variable (w : World) {ι : Type*}

lemma v_prod_le (s : Finset ι) {B : ℝ} {x : ι → ℂ}
    (hx : ∀ i ∈ s, w.v (x i) ≤ B) :
    w.v (∏ i ∈ s, x i) ≤ B ^ s.card := by
  rw [map_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => w.v.nonneg _) hx

private lemma loss_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ w.loss t := by (set_option backward.isDefEq.respectTransparency false in
                                                                     let q2 := loss w t
                                                                     have q4 := Tropic.Op.eqSub Mist.kit q2 (Tropic.Step.one Mist.kit)
                                                                     have q14 := fun (q1 : ¬0 ≤ q2) => have q8 := (fun (q5 : q2 = t ∧ ¬Mist.Ultra (v w)) => have q6 := (@Iff.mp _ (Tropic.Good Mist.kit false false
                                                                       (Tropic.Op.sub Mist.kit q2 t)) (Tropic.Op.eqSub Mist.kit q2 t) (And.left q5) :); have q7 := (Mist.Rule.bridge_nn q2 t false (Tropic.Step.of_zero _ _ false q6) ht :);
                                                                       (q1 q7 :) :); have q9 := (And.left (Tropic.Op.orElim _ _ (loss_cases w t) q8) :); have q10 := (@Iff.mp (q2 = 1) (Tropic.Good Mist.kit false false
                                                                       (Tropic.Op.sub Mist.kit q2 (Tropic.Step.one Mist.kit))) q4 q9 :); have q12 := (fun (q3 : Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) =>
                                                                       have q11 := (Mist.Rule.bridge_nn q2 (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero _ _ false q10) q3 :); (q1 q11 :) :);
                                                                       (Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q12) :)
                                                                     exact Classical.byContradiction q14)

private lemma loss_mono : Monotone w.loss := by
  intro a b h; cases w <;> simp [h]

private lemma add_step {R : ℝ} {u v : ℂ} {n : ℝ}
    (hu : w.v u ≤ R) (hv : w.v v ≤ w.loss n * R) :
    w.v (u+v) ≤ w.loss (n+1) * R := by
  cases w with
  | inf e =>
    rw [loss_inf, add_mul, one_mul, add_comm (_ * _)]
    exact ((inf e).v.add_le ..).trans (add_le_add hu hv)
  | fin => (set_option backward.isDefEq.respectTransparency false in
            rename_i qi1 qi2
            let q2 := World.v (fin qi2)
            let q3 := DFunLike.coe q2 (u + v)
            let q4 := loss (fin qi2) (n + 1)
            let q6 : ℝ := Tropic.Op.mul Mist.kit q4 R
            have q10 := @loss_ultra _ (@instUltraComplexVFin qi1 qi2) (n + 1)
            have q11 := Mist.Rule.eq_sign _ (Tropic.Step.one Mist.kit) true q10
            have q13 := fun (q9 : ¬Tropic.Good Mist.kit true false q4) => have q12 := (@Iff.mp (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true (Tropic.Step.one Mist.kit)) q11 (Tropic.Step.sign_cover _ _ q9) :);
              (Tropic.Step.pos_one _ q12 :)
            let q15 := DFunLike.coe q2 u
            have q16 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 R)) (Tropic.Op.leSub Mist.kit q15 R) hu
            have q17 := And.left (@Mist.Abs.basic ℂ Complex.instField q2 u)
            have q18 := fun (q14 : ¬Tropic.Good Mist.kit true false R) => Mist.Rule.bridge_np q15 R true q16 q14 q17
            have q19 := Tropic.Step.prod_sign _ _ _ q6 rfl _ _ (Classical.byContradiction q13) (Classical.byContradiction q18)
            let q21 := DFunLike.coe q2 v
            let q22 : ℝ := Tropic.Op.sub Mist.kit q21 q3
            have q27 := fun (q25 : Tropic.Good Mist.kit false false q4) => have q26 := (@Iff.mp (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true (Tropic.Step.one Mist.kit)) q11
              (Tropic.Step.of_zero Mist.kit q4 true q25) :); (Tropic.Step.pos_one _ q26 :)
            let q30 : ℝ := Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q6)
            let q31 := loss (fin qi2) n
            let q32 : ℝ := Tropic.Op.mul Mist.kit q31 R
            let q33 : (Tropic.Basis Mist.kit) := { base := 31, env := Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 3 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q4) fun h => Real.log R) (Tropic.fork Mist.kit 2
                                                     (fun h => Tropic.Op.add Mist.kit (Real.log q4) (Real.log R)) fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log R)) (Real.log q6))) (Tropic.fork Mist.kit 5
                                                     (Tropic.fork Mist.kit 4 (fun h => Real.log q6) fun h => q30) (Tropic.fork Mist.kit 6 (fun h => Real.log q3) (Tropic.fork Mist.kit 7 (fun h => Real.log q31) fun h => Tropic.Op.add Mist.kit
                                                     (Real.log q31) (Real.log R))))) (Tropic.fork Mist.kit 12 (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q31)
              (Real.log R)) (Real.log q32)) fun h => Real.log q32) (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q32)) fun h => Real.log q21)) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 13 (fun h =>
              Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q3)) fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q15) (Real.log R)) (Tropic.fork Mist.kit 16 (fun h =>
              Real.log q15) fun h => Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q15))))) }
            have q34 := Tropic.spot_intro Mist.kit q33 0 (Real.log q4) 31 rfl rfl
            have q35 := Tropic.spot_intro Mist.kit q33 1 (Real.log R) 31 rfl rfl
            have q36 := Tropic.spot_intro Mist.kit q33 2 (Tropic.Op.add Mist.kit (Real.log q4) (Real.log R)) 31 rfl rfl
            have q37 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log q4) (Real.log R))
            have q38 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q34 _ _ q35 _ _ q36 q37)
            have q39 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q33 3 _ 31 rfl rfl) _ _ (@Tropic.spot_intro _ q33 4 _ 31 rfl rfl) _ _ q36 (@Tropic.Op.subRow _ _ _)
            have q40 := Tropic.spot_intro Mist.kit q33 4 (Real.log q6) 31 rfl rfl
            have q41 := Tropic.spot_intro Mist.kit q33 6 (Real.log q3) 31 rfl rfl
            have q42 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q6)
            have q43 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q33 5 q30 31 rfl rfl) _ _ q40 _ _ q41 q42
            have q44 := Tropic.spot_intro Mist.kit q33 7 (Real.log q31) 31 rfl rfl
            have q45 := Tropic.Lin.radd _ _ _ _ q44 _ _ q35 _ _ (@Tropic.spot_intro _ q33 8 _ 31 rfl rfl) rfl
            have q46 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q43) _ q45
            have q47 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q38 _ q39) _ q46
            have q48 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q33 _ _ (@Tropic.spot_intro _ q33 9 _ 31 rfl rfl) _ _ (@Tropic.spot_intro _ q33 10 _ 31 rfl rfl) _ _ (@Tropic.spot_intro _ q33 8 _ 31 rfl rfl) (@Tropic.Op.subRow _ _ _))
            have q49 := Tropic.spot_intro Mist.kit q33 10 (Real.log q32) 31 rfl rfl
            have q50 := Tropic.spot_intro Mist.kit q33 12 (Real.log q21) 31 rfl rfl
            have q51 := Tropic.Op.subRow Mist.kit (Real.log q21) (Real.log q32)
            have q52 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q33 11 _ 31 rfl rfl) _ _ q49 _ _ q50 q51
            have q53 := Tropic.spot_intro Mist.kit q33 14 (Real.log (Tropic.Step.one Mist.kit)) 31 rfl rfl
            have q54 := Mist.Rule.eq_log _ (Tropic.Step.one Mist.kit) (@loss_ultra _ (@instUltraComplexVFin qi1 qi2) n)
            have q55 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.req _ _ _ _ q44 _ _ q53 q54)
            have q56 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.req _ q33 _ _ q34 _ _ (@Tropic.spot_intro _ q33 14 _ 31 rfl rfl) (@Mist.Rule.eq_log q4 _ q10)) _ q55
            have q57 := Tropic.spot_intro Mist.kit q33 13 (Tropic.Op.sub Mist.kit (Real.log q21) (Real.log q3)) 31 rfl rfl
            have q58 := Tropic.Op.subRow Mist.kit (Real.log q21) (Real.log q3)
            have q59 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q57 _ _ q41 _ _ q50 q58)
            have q60 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q48 _ q52) _ (Tropic.Lin.rzPlus _ _ _ q59 _ q56)
            have q61 := Tropic.Lin.ofZero _ _ true q30 _ (Tropic.Lin.rzPlus _ _ _ q47 _ q60)
            have q62 := Tropic.spot_intro Mist.kit q33 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4) (Real.log R)) (Real.log q6)) 31 rfl rfl
            have q66 := Mist.Rule.eq_sign _ (Tropic.Step.one Mist.kit) true (@loss_ultra _ (@instUltraComplexVFin qi1 qi2) n)
            have q68 := fun (q65 : Tropic.Good Mist.kit false false q31) => have q67 := (@Iff.mp (Tropic.Good Mist.kit true true q31) (Tropic.Good Mist.kit true true (Tropic.Step.one Mist.kit)) q66
              (Tropic.Step.of_zero Mist.kit q31 true q65) :); (Tropic.Step.pos_one _ q67 :)
            have q77 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q21 q32)) (Tropic.Op.leSub Mist.kit q21 q32) hv
            let q86 : ℝ := Tropic.Op.sub Mist.kit q3 q15
            have q89 := Tropic.spot_intro Mist.kit q33 16 (Real.log q15) 31 rfl rfl
            have q90 := Tropic.Op.subRow Mist.kit (Real.log q15) (Real.log R)
            have q91 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q33 15 _ 31 rfl rfl) _ _ q35 _ _ q89 q90
            have q92 := Tropic.spot_intro Mist.kit q33 17 (Tropic.Op.sub Mist.kit (Real.log q3) (Real.log q15)) 31 rfl rfl
            have q93 := Tropic.Op.subRow Mist.kit (Real.log q3) (Real.log q15)
            have q94 := Mist.Rule.eq_log _ (Tropic.Step.one Mist.kit) q10
            have q95 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q92 _ _ q89 _ _ q41 q93) _ (Tropic.Lin.req _ _ _ _ q34 _ _ q53 q94)
            have q96 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzPlus _ q33 _ q38 _ (@Tropic.Lin.rzPlus _ q33 _ q39 _ (Tropic.Lin.rzNeg _ _ _ q43))) _ (Tropic.Lin.rzPlus _ _ _ q91 _ q95)
            have q98 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
            have q116 := fun (q1 : ¬q3 ≤ q4 * R) => have q8 := (fun (q5 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q6)) => have q7 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q3 q6))
              (Tropic.Op.leSub Mist.kit q3 q6) q5 :); (q1 q7 :) :); have q106 := (fun (q28 : ¬Tropic.Good Mist.kit false false q6) => have q63 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q4)
              (Real.log R)) (Real.log q6)) true (Mist.Rule.log_mul _ _ _ rfl q28) :); have q64 := (Tropic.Lin.plus _ _ _ _ _ q61 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q62 q63) :);
              have q71 := (fun (q69 : Tropic.Good Mist.kit false false R) => q28 (Tropic.Step.prod_right Mist.kit q4 R q6 rfl q69) :); have q72 := (Tropic.Step.prod_nz Mist.kit q31 R q32 rfl q68 q71 :);
              have q73 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q31) (Real.log R)) (Real.log q32)) false (Mist.Rule.log_mul _ _ _ rfl q72) :); have q74 := (Tropic.Lin.ofGood _ _ _ q30 _ _ _
              (@Tropic.spot_intro _ q33 9 _ 31 rfl rfl) q73 :); have q83 := (fun (q82 : Tropic.Good Mist.kit true true q6) => q28 (Tropic.Step.sign_zero _ _ q19 q82) :); have q85 := (fun (q29 : ¬DFunLike.coe q2
              (u + v) ≤ DFunLike.coe q2 u) => have q75 := (@Iff.mp _ (Tropic.Good Mist.kit false false q22) (Tropic.Op.eqSub Mist.kit q21 q3) (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.add _ _ q2 u v
              (@instUltraComplexVFin qi1 qi2))) q29) :); have q76 := (Mist.Rule.bridge_np q21 q3 false (Tropic.Step.of_zero Mist.kit q22 false q75) (Mist.Rule.bridge_pn q3 q6 false q8 q19) :);
              have q78 := (Tropic.Lin.ofGood _ _ true q30 true _ _ (@Tropic.spot_intro _ q33 11 _ 31 rfl rfl) (Mist.Rule.bridge_lr q21 q32 false q77 q76) :); have q79 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q21)
              (Real.log q3)) false (Mist.Rule.bridge_eq _ _ q75) :); have q80 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) q78 (Tropic.Pack.spot (Nat.pow 31 13))
              (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q57 q79) :); have q81 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 31 9)) q74 _ q80 :); (Tropic.Lin.finish Mist.kit q33 true q30 true (Tropic.Pack.spot (Nat.pow 31 5))
              (@Tropic.spot_intro _ _ 5 _ 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
              (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 31 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus
              (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 8))))) (Tropic.Pack.plus (Tropic.Pack.plus
              (Tropic.Pack.spot (Nat.pow 31 11)) (Tropic.Pack.spot (Nat.pow 31 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
              (Nat.pow 31 13)) (Tropic.Pack.spot (Nat.pow 31 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0)) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 31 14)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 7)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus
              (Tropic.Pack.spot (Nat.pow 31 9)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 11))) (Tropic.Pack.spot (Nat.pow 31 13))))) (Tropic.Lin.plus _ _ _ _ _ q64 _ q81) 0 (@Tropic.checked _ q33 _ 31 rfl rfl)
              (Mist.Rule.bridge_s q3 q6 false q8 q83) :) :); have q87 := (@Iff.mp _ (Tropic.Good Mist.kit true true q86) (Tropic.Op.leSub Mist.kit q3 q15) (Classical.byContradiction q85) :); have q97 := (Tropic.Lin.plus _ _ _ _ _
              (Tropic.Lin.ofZero _ _ true q30 _ q96) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3))) (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q62 q63) :); have q99 := (Mist.Rule.bridge_lr q3 q15 false q87
              (Mist.Rule.bridge_pn q3 q6 false q8 q19) :); have q100 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Lin.ofGood _ _ true q30 true _ _ q92 q99) (Tropic.Pack.spot (Nat.pow 31 14))
              (Tropic.Lin.ofGood _ _ _ q30 _ _ _ q53 q98) :); have q104 := (fun (q88 : ¬Tropic.Good Mist.kit true true q15) => have q101 := (Tropic.Lin.ofGood _ _ true q30 true _ _ (@Tropic.spot_intro _ q33 15 _ 31 rfl rfl)
              (Mist.Rule.bridge_lr q15 R false q16 q88) :); have q102 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) q101 _ q100 :); (Tropic.Lin.finish Mist.kit q33 true q30 true (Tropic.Pack.spot
              (Nat.pow 31 5)) (Tropic.spot_intro Mist.kit q33 5 q30 31 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
              (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 3)) (Tropic.Pack.spot (Nat.pow 31 4)))
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 5)) (Tropic.Pack.spot (Nat.pow 31 4))) (Tropic.Pack.swap (Tropic.Pack.spot
              (Nat.pow 31 6))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 15)) (Tropic.Pack.spot (Nat.pow 31 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 16)))) (Tropic.Pack.plus
              (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 17)) (Tropic.Pack.spot (Nat.pow 31 16))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 6)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 31 0))
              (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 14))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 31 15))) (Tropic.Pack.plus (Tropic.Pack.swap
              (Tropic.Pack.spot (Nat.pow 31 17))) (Tropic.Pack.spot (Nat.pow 31 14))))) (Tropic.Lin.plus _ _ _ _ _ q97 _ q102) 0 (@Tropic.checked _ q33 _ 31 rfl rfl) (Mist.Rule.bridge_s q3 q6 false q8 q83) :) :);
              have q105 := (Mist.Rule.bridge_nn q3 q15 true q87 (Classical.byContradiction q104) :); (Mist.Rule.bridge_pn q3 q6 false q8 q19 q105 :) :); have q108 := (fun (q24 : ¬Tropic.Good Mist.kit false false R) =>
              Tropic.Step.prod_nz Mist.kit q4 R q6 rfl q27 q24 (Classical.byContradiction q106) :); have q109 := (Tropic.Step.prod_right Mist.kit q31 R q32 rfl (Classical.byContradiction q108) :);
              have q110 := (Mist.Rule.bridge_nn q21 q32 true q77 (Tropic.Step.of_zero Mist.kit q32 true q109) :); have q112 := (fun (q20 : ¬DFunLike.coe q2 (u + v) ≤ DFunLike.coe q2 u) => have q23 := (@Iff.mp _
              (Tropic.Good Mist.kit false false q22) (Tropic.Op.eqSub Mist.kit q21 q3) (@Tropic.Op.orElim _ _ (@And.left _ _ (@Mist.Ultra.add _ _ q2 u v (@instUltraComplexVFin qi1 qi2))) q20) :); (Mist.Rule.bridge_np q21 q3 false
              (Tropic.Step.of_zero Mist.kit q22 false q23) (Mist.Rule.bridge_pn q3 q6 false q8 q19) q110 :) :); have q113 := (@Iff.mp _ (Tropic.Good Mist.kit true true q86) (Tropic.Op.leSub Mist.kit q3 q15)
              (Classical.byContradiction q112) :); have q114 := (Tropic.Step.of_zero Mist.kit R true (Classical.byContradiction q108) :); have q115 := (Mist.Rule.bridge_nn q3 q15 true q113 (Mist.Rule.bridge_nn q15 R true q16 q114) :);
              (Mist.Rule.bridge_pn q3 q6 false q8 q19 q115 :)
            exact Classical.byContradiction q116)

lemma v_prod_sub_le (s : Finset ι) {B D : ℝ} (hD : 0 ≤ D) {x y : ι → ℂ}
    (hx : ∀ i ∈ s, w.v (x i) ≤ B) (hy : ∀ i ∈ s, w.v (y i) ≤ B)
    (hxy : ∀ i ∈ s, w.v (x i - y i) ≤ D) :
    w.v ((∏ i ∈ s, x i) - ∏ i ∈ s, y i) ≤ w.loss s.card * B ^ (s.card - 1) * D := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using mul_nonneg (loss_nonneg w (show (0:ℝ) ≤ 0 from le_rfl)) hD
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hx hy hxy
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa [show w.loss 1 = 1 by (set_option backward.isDefEq.respectTransparency false in
                                   have q5 := fun (q1 : ¬loss w 1 = 1) => have q3 := (fun (q2 : loss w 1 = 1 ∧ ¬Mist.Ultra (v w)) => q1 (And.left q2) :); have q4 := (And.left (Tropic.Op.orElim _ _ (loss_cases w 1) q3) :); (q1 q4 :)
                                   exact Classical.byContradiction q5)] using hxy.1
    rw [show ∀ a b c d : ℂ, a*b-c*d = (a-c)*b+c*(b-d) by intros; ring,
      mul_assoc]
    refine add_step w ?_ ?_
    · (set_option backward.isDefEq.respectTransparency false in
       let q2 := x i - y i
       let q3 := ∏ x_1 ∈ s, x x_1
       let q4 := DFunLike.coe (v w) (q2 * q3)
       let q5 := B ^ Finset.card s
       let q6 := Real.log q5
       let q7 : ℝ := Tropic.Op.add Mist.kit q6 (Real.log D)
       let q8 : ℝ := Tropic.Op.mul Mist.kit q5 D
       let q9 := Real.log q8
       let q10 : ℝ := Tropic.Op.sub Mist.kit q7 q9
       let q11 := Real.log q4
       let q12 : ℝ := Tropic.Op.sub Mist.kit q11 q9
       let q13 := DFunLike.coe (v w) q2
       let q14 := Real.log q13
       let q15 := DFunLike.coe (v w) q3
       let q16 := Real.log q15
       let q17 : ℝ := Tropic.Op.mul Mist.kit q13 q15
       let q18 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q14 q16) (Real.log q17)
       let q19 : (Tropic.Basis Mist.kit) := { base := 29, env := Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => q6) (Tropic.fork Mist.kit 1 (fun h => Real.log D) fun h => q7)) (Tropic.fork Mist.kit 4
                                                (Tropic.fork Mist.kit 3 (fun h => q10) fun h => q9) (Tropic.fork Mist.kit 5 (fun h => q12) fun h => q11))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7 (fun h => Tropic.Op.sub Mist.kit q14
         (Real.log D)) (Tropic.fork Mist.kit 8 (fun h => q14) fun h => Tropic.Op.sub Mist.kit q16 q6)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q16) fun h => Tropic.Op.add Mist.kit q14 q16) (Tropic.fork Mist.kit 12
         (fun h => q18) fun h => Real.log q17))) }
       have q20 := Tropic.spot_intro Mist.kit q19 1 (Real.log D) 29 rfl rfl
       have q21 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q19 0 q6 29 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro Mist.kit q19 2 q7 29 rfl rfl) (@Eq.refl ℝ q7)
       have q22 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q19 3 q10 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 4 q9 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 2 q7 29 rfl rfl) (Tropic.Op.subRow Mist.kit q7 q9)
       have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q21) _ q22
       have q24 := Tropic.Lin.radd Mist.kit q19 q12 (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.spot_intro Mist.kit q19 5 q12 29 rfl rfl) q9 (Tropic.Pack.spot (Nat.pow 29 4)) (Tropic.spot_intro Mist.kit q19 4 q9 29 rfl rfl) q11
         (Tropic.Pack.spot (Nat.pow 29 6)) (Tropic.spot_intro Mist.kit q19 6 q11 29 rfl rfl) (Tropic.Op.subRow Mist.kit q11 q9)
       have q25 := Tropic.Lin.rzNeg Mist.kit q19 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6)))) q24
       have q26 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q19 7 _ 29 rfl rfl) _ _ q20 _ _ (Tropic.spot_intro Mist.kit q19 8 q14 29 rfl rfl) (Tropic.Op.subRow Mist.kit q14 (Real.log D))
       have q27 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzPlus _ _ _ q25 _ q26)
       have q28 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q19 q11 _ (Tropic.spot_intro Mist.kit q19 6 q11 29 rfl rfl) _ _ (@Tropic.spot_intro _ q19 13 _ 29 rfl rfl) (@Mist.Rule.eq_log q4 q17 (@Mist.Abs.mul _ _ _ q2 q3)))
       have q29 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q19 _ (@Tropic.Lin.radd _ q19 q18 _ (@Tropic.spot_intro _ q19 12 q18 29 rfl rfl) _ _ (@Tropic.spot_intro _ q19 13 _ 29 rfl rfl) _ _ (@Tropic.spot_intro _ q19 11 _ 29 rfl rfl)
         (@Tropic.Op.subRow _ _ _))) _ q28
       have q30 := Tropic.spot_intro Mist.kit q19 9 (Tropic.Op.sub Mist.kit q16 q6) 29 rfl rfl
       have q31 := Tropic.Lin.radd _ _ _ _ q30 _ _ (Tropic.spot_intro Mist.kit q19 0 q6 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 10 q16 29 rfl rfl) (Tropic.Op.subRow Mist.kit q16 q6)
       have q32 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q19 8 q14 29 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q19 10 q16 29 rfl rfl) _ _ (@Tropic.spot_intro _ q19 11 _ 29 rfl rfl) rfl
       have q33 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q31 _ q32) _ q29
       have q34 := Tropic.Lin.ofZero _ _ true q12 _ (Tropic.Lin.rzPlus _ _ _ q27 _ q33)
       let q37 : ℝ := Tropic.Op.sub Mist.kit q4 q8
       have q41 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q15 q5)) (Tropic.Op.leSub Mist.kit q15 q5) (v_prod_le _ _ (@And.right _ _ hx))
       have q42 := And.left (@Mist.Abs.basic ℂ Complex.instField (v w) q3)
       have q43 := fun (q40 : ¬Tropic.Good Mist.kit true false q5) => Mist.Rule.bridge_np q15 q5 true q41 q40 q42
       have q45 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q13 D)) (Tropic.Op.leSub Mist.kit q13 D) (@And.left _ _ hxy)
       have q46 := And.left (@Mist.Abs.basic ℂ Complex.instField (v w) q2)
       have q47 := fun (q44 : ¬Tropic.Good Mist.kit true false D) => Mist.Rule.bridge_np q13 D true q45 q44 q46
       have q48 := Tropic.Step.prod_sign _ _ _ q8 rfl _ _ (Classical.byContradiction q43) (Classical.byContradiction q47)
       have q49 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.mul ℂ Complex.instField (v w) q2 q3)
       have q66 := Tropic.spot_intro Mist.kit q19 7 (Tropic.Op.sub Mist.kit q14 (Real.log D)) 29 rfl rfl
       have q90 := fun (q1 : ¬q4 ≤ q5 * D) => have q39 := (fun (q36 : Tropic.Good Mist.kit true true q37) => have q38 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q37) (Tropic.Op.leSub Mist.kit q4 q8) q36 :); (q1 q38 :) :);
         have q53 := (fun (q35 : Tropic.Good Mist.kit false false q5) => have q50 := (Mist.Rule.bridge_nn q15 q5 true q41 (Tropic.Step.of_zero Mist.kit q5 true q35) :);
         have q51 := (Tropic.Step.prod_sign Mist.kit q13 q15 q17 rfl false true q46 q50 :); have q52 := (@Iff.mpr (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q17) q49 q51 :);
         (Mist.Rule.bridge_pn q4 q8 false q39 q48 q52 :) :); have q58 := (fun (q54 : Tropic.Good Mist.kit false false D) => have q55 := (Mist.Rule.bridge_nn q13 D true q45 (Tropic.Step.of_zero Mist.kit D true q54) :);
         have q56 := (Tropic.Step.prod_sign Mist.kit q13 q15 q17 rfl true false q55 q42 :); have q57 := (@Iff.mpr (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q17) q49 q56 :);
         (Mist.Rule.bridge_pn q4 q8 false q39 q48 q57 :) :); have q59 := (Mist.Rule.log_mul _ _ _ rfl (Tropic.Step.prod_nz Mist.kit q5 D q8 rfl q53 q58) :); have q60 := (Tropic.Lin.ofGood Mist.kit q19 true q12 true q10 (Tropic.Pack.spot
         (Nat.pow 29 3)) (Tropic.spot_intro Mist.kit q19 3 q10 29 rfl rfl) (Tropic.Step.of_zero Mist.kit q10 true q59) :); have q61 := (Tropic.Lin.plus _ _ _ _ _ q34 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3))) q60 :);
         have q65 := (fun (q62 : Tropic.Good Mist.kit true true q13) => have q63 := (Tropic.Step.prod_sign Mist.kit q13 q15 q17 (@Eq.refl ℝ q17) true false q62 q42 :); have q64 := (@Iff.mpr (Tropic.Good Mist.kit true true q4)
         (Tropic.Good Mist.kit true true q17) q49 q63 :); (Mist.Rule.bridge_pn q4 q8 false q39 q48 q64 :) :); have q67 := (Tropic.Lin.ofGood _ _ true q12 true _ _ q66 (Mist.Rule.bridge_lr q13 D false q45 q65) :); have q71 := (fun
         (q68 : Tropic.Good Mist.kit true true q15) => have q69 := (Tropic.Step.prod_sign Mist.kit q13 q15 q17 (@Eq.refl ℝ q17) false true q46 q68 :); have q70 := (@Iff.mpr (Tropic.Good Mist.kit true true q4)
         (Tropic.Good Mist.kit true true q17) q49 q69 :); (Mist.Rule.bridge_pn q4 q8 false q39 q48 q70 :) :); have q72 := (Tropic.Lin.ofGood _ _ true q12 true _ _ q30 (Mist.Rule.bridge_lr q15 q5 false q41 q71) :); have q76 := (fun
         (q73 : Tropic.Good Mist.kit false false q13) => have q74 := (Tropic.Step.prod_sign Mist.kit q13 q15 q17 (@Eq.refl ℝ q17) true false (Tropic.Step.of_zero Mist.kit q13 true q73) q42 :); have q75 := (@Iff.mpr
         (Tropic.Good Mist.kit true true q4) (Tropic.Good Mist.kit true true q17) q49 q74 :); (Mist.Rule.bridge_pn q4 q8 false q39 q48 q75 :) :); have q80 := (fun (q77 : Tropic.Good Mist.kit false false q15) =>
         have q78 := (Tropic.Step.prod_sign Mist.kit q13 q15 q17 (@Eq.refl ℝ q17) false true q46 (Tropic.Step.of_zero Mist.kit q15 true q77) :); have q79 := (@Iff.mpr (Tropic.Good Mist.kit true true q4)
         (Tropic.Good Mist.kit true true q17) q49 q78 :); (Mist.Rule.bridge_pn q4 q8 false q39 q48 q79 :) :); have q81 := (Tropic.Step.prod_nz Mist.kit q13 q15 q17 rfl q76 q80 :); have q82 := (Tropic.Step.of_zero Mist.kit q18 false
         (Mist.Rule.log_mul _ _ _ rfl q81) :); have q83 := (Tropic.Lin.ofGood Mist.kit q19 true q12 false q18 (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.spot_intro Mist.kit q19 12 q18 29 rfl rfl) q82 :); have q84 := (Tropic.Lin.plus _ _ _ _
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) q72 (Tropic.Pack.spot (Nat.pow 29 12)) q83 :); have q85 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) q67 _ q84 :); have q88 := (fun
         (q86 : Tropic.Good Mist.kit true true q8) => Tropic.Step.prod_nz Mist.kit q5 D q8 rfl q53 q58 (Tropic.Step.sign_zero _ _ q48 q86) :);
         (Tropic.Lin.finish Mist.kit q19 true q12 true (Tropic.Pack.spot (Nat.pow 29 5)) (@Tropic.spot_intro _ _ 5 _ 29 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap
            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 0)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
            (Nat.pow 29 3)) (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 2))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 5))
            (Tropic.Pack.spot (Nat.pow 29 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 7)) (Tropic.Pack.spot (Nat.pow 29 1))) (Tropic.Pack.swap
            (Tropic.Pack.spot (Nat.pow 29 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 9)) (Tropic.Pack.spot (Nat.pow 29 0))) (Tropic.Pack.swap (Tropic.Pack.spot
            (Nat.pow 29 10)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 8)) (Tropic.Pack.spot (Nat.pow 29 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.plus (Tropic.Pack.swap
            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 29 12)) (Tropic.Pack.spot (Nat.pow 29 13))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 11))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot
            (Nat.pow 29 6)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 13)))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 7))) (Tropic.Pack.plus
            (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 29 9))) (Tropic.Pack.spot (Nat.pow 29 12))))) (Tropic.Lin.plus _ _ _ _ _ q61 _ q85) 0 (@Tropic.checked _ q19 _ 29 rfl rfl) (Mist.Rule.bridge_s q4 q8 false q39 q88) :)
       exact Classical.byContradiction q90)
    · have he : B ^ s.card = B * B ^ (s.card - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hs.card_pos]
      (set_option backward.isDefEq.respectTransparency false in
       let q2 := ∏ x_1 ∈ s, x x_1 - ∏ x ∈ s, y x
       let q3 := DFunLike.coe (v w) (y i * q2)
       let q4 : ℝ := Nat.cast (Finset.card s)
       let q5 := loss w q4
       let q6 := B ^ Finset.card s
       let q9 : ℝ := Tropic.Op.mul Mist.kit q6 D
       let q10 : ℝ := Tropic.Op.mul Mist.kit q5 q9
       let q11 : ℝ := Tropic.Op.sub Mist.kit q3 q10
       have q17 := ih (@And.right _ _ hx) (@And.right _ _ hy) (@And.right _ _ hxy)
       let q18 := DFunLike.coe (v w) q2
       let q19 := B ^ (Finset.card s - 1)
       let q20 : ℝ := Tropic.Op.mul Mist.kit q5 q19
       let q21 : ℝ := Tropic.Op.mul Mist.kit q20 D
       have q22 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q18 q21)) (Tropic.Op.leSub Mist.kit q18 q21) q17
       let q25 := DFunLike.coe (v w) (y i)
       let q26 : ℝ := Tropic.Op.mul Mist.kit q25 q18
       have q28 := Mist.Rule.eq_sign _ _ true (@Mist.Abs.mul ℂ Complex.instField (v w) (y i) q2)
       have q45 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q25 B)) (Tropic.Op.leSub Mist.kit q25 B) (@And.left _ _ hy)
       have q52 := fun (q50 : ¬Tropic.Good Mist.kit true false B) => Mist.Rule.bridge_np q25 B true q45 q50 (@And.left _ _ (@Mist.Abs.basic _ _ _ _))
       have q53 := And.left (And.right (Mist.powFacts B (Finset.card s)))
       have q54 := Tropic.Op.impApp _ _ q53 (Classical.byContradiction q52)
       let q55 : ℝ := Tropic.Op.mul Mist.kit B q19
       have q119 := fun (q117 : ¬Tropic.Good Mist.kit true false q21) => Mist.Rule.bridge_np q18 q21 true q22 q117 (@And.left _ _ (@Mist.Abs.basic _ _ _ q2))
       have q121 := Tropic.Op.eqSub Mist.kit q5 (Tropic.Step.one Mist.kit)
       have q130 := fun (q128 : ¬Tropic.Good Mist.kit true false (Tropic.Step.one Mist.kit)) => Tropic.Step.pos_one _ (Tropic.Step.sign_cover _ _ q128)
       have q132 := fun (q120 : ¬Tropic.Good Mist.kit true false q5) => have q125 := (fun (q122 : q5 = q4 ∧ ¬Mist.Ultra (v w)) => have q123 := (@Iff.mp _ (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q5 q4))
         (Tropic.Op.eqSub Mist.kit q5 q4) (@And.left _ _ q122) :); have q124 := (Mist.Rule.bridge_nn q5 q4 false (Tropic.Step.of_zero _ _ false q123) (Mist.nnonneg (Finset.card s)) :); (q120 q124 :) :); have q126 := (And.left
         (Tropic.Op.orElim _ _ (loss_cases w q4) q125) :); have q127 := (@Iff.mp (q5 = 1) (Tropic.Good Mist.kit false false (Tropic.Op.sub Mist.kit q5 (Tropic.Step.one Mist.kit))) q121 q126 :); have q131 := (Mist.Rule.bridge_nn q5
         (Tropic.Step.one Mist.kit) false (Tropic.Step.of_zero _ _ false q127) (Classical.byContradiction q130) :); (q120 q131 :)
       have q133 := And.left (And.right (Mist.powFacts B (Finset.card s - 1)))
       have q134 := Tropic.Op.impApp _ _ q133 (Classical.byContradiction q52)
       have q135 := Tropic.Step.prod_sign Mist.kit q5 q19 q20 (@Eq.refl ℝ q20) false false (Classical.byContradiction q132) q134
       let q137 : ℝ := Tropic.Op.add Mist.kit (Real.log q6) (Real.log D)
       let q138 := Real.log q9
       let q139 : ℝ := Tropic.Op.sub Mist.kit q137 q138
       let q140 := Real.log q5
       let q141 : ℝ := Tropic.Op.add Mist.kit q140 q138
       let q142 := Real.log q10
       let q143 : ℝ := Tropic.Op.sub Mist.kit q141 q142
       let q144 := Real.log q3
       let q145 : ℝ := Tropic.Op.sub Mist.kit q144 q142
       let q146 := Real.log q19
       let q147 : ℝ := Tropic.Op.add Mist.kit (Real.log B) q146
       let q148 : ℝ := Tropic.Op.sub Mist.kit q147 (Real.log q55)
       let q149 := Real.log q25
       let q150 := Real.log q20
       let q151 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q140 q146) q150
       let q152 : ℝ := Tropic.Op.add Mist.kit q150 (Real.log D)
       let q153 := Real.log q21
       let q154 : ℝ := Tropic.Op.sub Mist.kit q152 q153
       let q155 := Real.log q18
       let q156 : ℝ := Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit q149 q155) (Real.log q26)
       let q157 : (Tropic.Basis Mist.kit) := { base := 59, env := Tropic.fork Mist.kit 13 (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q6) (Tropic.fork Mist.kit 1 (fun h => Real.log D) fun h =>
                                                 q137)) (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 3 (fun h => q139) fun h => q138) (Tropic.fork Mist.kit 5 (fun h => q140) fun h => q141))) (Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 7
                                                 (fun h => q143) (Tropic.fork Mist.kit 8 (fun h => q142) fun h => q145)) (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => q144) fun h => Real.log B) (Tropic.fork Mist.kit 12
                                                 (fun h => q146) fun h => q147)))) (Tropic.fork Mist.kit 20 (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 14 (fun h => q148) (Tropic.fork Mist.kit 15 (fun h => Real.log q55) fun h =>
         Tropic.Op.sub Mist.kit q149 (Real.log B))) (Tropic.fork Mist.kit 18 (Tropic.fork Mist.kit 17 (fun h => q149) fun h => Tropic.Op.add Mist.kit q140 q146) (Tropic.fork Mist.kit 19 (fun h => q151) fun h => q150)))
         (Tropic.fork Mist.kit 24 (Tropic.fork Mist.kit 22 (Tropic.fork Mist.kit 21 (fun h => q152) fun h => q154) (Tropic.fork Mist.kit 23 (fun h => q153) fun h => Tropic.Op.sub Mist.kit q155 q153)) (Tropic.fork Mist.kit 26
         (Tropic.fork Mist.kit 25 (fun h => q155) fun h => Tropic.Op.add Mist.kit q149 q155) (Tropic.fork Mist.kit 27 (fun h => q156) fun h => Real.log q26)))) }
       have q158 := Tropic.spot_intro Mist.kit q157 0 (Real.log q6) 59 rfl rfl
       have q159 := Tropic.spot_intro Mist.kit q157 1 (Real.log D) 59 rfl rfl
       have q160 := Tropic.spot_intro Mist.kit q157 2 q137 59 rfl rfl
       have q161 := Tropic.Lin.radd _ _ _ _ q158 _ _ q159 _ _ q160 (@Eq.refl ℝ q137)
       have q162 := Tropic.spot_intro Mist.kit q157 3 q139 59 rfl rfl
       have q163 := Tropic.spot_intro Mist.kit q157 4 q138 59 rfl rfl
       have q164 := Tropic.Lin.radd _ _ _ _ q162 _ _ q163 _ _ q160 (Tropic.Op.subRow Mist.kit q137 q138)
       have q165 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q161) _ q164
       have q166 := Tropic.spot_intro Mist.kit q157 7 q143 59 rfl rfl
       have q167 := Tropic.spot_intro Mist.kit q157 8 q142 59 rfl rfl
       have q168 := Tropic.spot_intro Mist.kit q157 6 q141 59 rfl rfl
       have q169 := Tropic.Lin.radd Mist.kit q157 q143 (Tropic.Pack.spot (Nat.pow 59 7)) q166 q142 (Tropic.Pack.spot (Nat.pow 59 8)) q167 q141 (Tropic.Pack.spot (Nat.pow 59 6)) q168 (Tropic.Op.subRow Mist.kit q141 q142)
       have q170 := Tropic.spot_intro Mist.kit q157 5 q140 59 rfl rfl
       have q171 := Tropic.Lin.radd _ _ _ _ q170 _ _ q163 _ _ q168 (@Eq.refl ℝ q141)
       have q172 := Tropic.Lin.rzNeg Mist.kit q157 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 5)) (Tropic.Pack.spot (Nat.pow 59 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 6)))) q171
       have q173 := Tropic.Lin.rzPlus _ _ _ q165 _ (Tropic.Lin.rzPlus _ _ _ q172 _ q169)
       have q174 := Tropic.spot_intro Mist.kit q157 9 q145 59 rfl rfl
       have q175 := Tropic.spot_intro Mist.kit q157 10 q144 59 rfl rfl
       have q176 := Tropic.Lin.radd Mist.kit q157 q145 (Tropic.Pack.spot (Nat.pow 59 9)) q174 q142 (Tropic.Pack.spot (Nat.pow 59 8)) q167 q144 (Tropic.Pack.spot (Nat.pow 59 10)) q175 (Tropic.Op.subRow Mist.kit q144 q142)
       have q177 := Tropic.Lin.rzNeg Mist.kit q157 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 9)) (Tropic.Pack.spot (Nat.pow 59 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 10)))) q176
       have q178 := Tropic.spot_intro Mist.kit q157 11 (Real.log B) 59 rfl rfl
       have q179 := Tropic.spot_intro Mist.kit q157 12 q146 59 rfl rfl
       have q180 := Tropic.spot_intro Mist.kit q157 13 q147 59 rfl rfl
       have q181 := Tropic.Lin.radd _ _ _ _ q178 _ _ q179 _ _ q180 (@Eq.refl ℝ q147)
       have q182 := Tropic.Lin.rzNeg Mist.kit q157 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 11)) (Tropic.Pack.spot (Nat.pow 59 12))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 13)))) q181
       have q183 := Tropic.spot_intro Mist.kit q157 14 q148 59 rfl rfl
       have q184 := Tropic.spot_intro Mist.kit q157 15 (Real.log q55) 59 rfl rfl
       have q185 := Tropic.Lin.radd _ _ _ _ q183 _ _ q184 _ _ q180 (Tropic.Op.subRow Mist.kit q147 (Real.log q55))
       have q186 := Tropic.Lin.req _ _ _ _ q158 _ _ q184 (Mist.Rule.eq_log _ _ he)
       have q187 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q177 _ q182) _ (Tropic.Lin.rzPlus _ _ _ q185 _ q186)
       have q188 := Tropic.spot_intro Mist.kit q157 20 q150 59 rfl rfl
       have q189 := Tropic.spot_intro Mist.kit q157 21 q152 59 rfl rfl
       have q190 := Tropic.Lin.radd _ _ _ _ q188 _ _ q159 _ _ q189 rfl
       have q191 := Tropic.spot_intro Mist.kit q157 19 q151 59 rfl rfl
       have q192 := Tropic.spot_intro Mist.kit q157 18 (Tropic.Op.add Mist.kit q140 q146) 59 rfl rfl
       have q193 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit q140 q146) q150
       have q194 := Tropic.Lin.radd _ _ _ _ q191 _ _ q188 _ _ q192 q193
       have q195 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q194) _ q190
       have q196 := Tropic.spot_intro Mist.kit q157 17 q149 59 rfl rfl
       have q197 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ q157 16 _ 59 rfl rfl) _ _ q178 _ _ q196 (Tropic.Op.subRow Mist.kit q149 (Real.log B))
       have q198 := Tropic.Lin.radd _ _ _ _ q170 _ _ q179 _ _ q192 rfl
       have q199 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q197 _ q198) _ q195
       have q200 := Tropic.spot_intro Mist.kit q157 22 q154 59 rfl rfl
       have q201 := Tropic.spot_intro Mist.kit q157 23 q153 59 rfl rfl
       have q202 := Tropic.Lin.radd Mist.kit q157 q154 (Tropic.Pack.spot (Nat.pow 59 22)) q200 q153 (Tropic.Pack.spot (Nat.pow 59 23)) q201 q152 (Tropic.Pack.spot (Nat.pow 59 21)) q189 (Tropic.Op.subRow Mist.kit q152 q153)
       have q203 := Tropic.Lin.rzNeg Mist.kit q157 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 22)) (Tropic.Pack.spot (Nat.pow 59 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 21)))) q202
       have q204 := Tropic.spot_intro Mist.kit q157 25 q155 59 rfl rfl
       have q205 := Tropic.spot_intro Mist.kit q157 24 (Tropic.Op.sub Mist.kit q155 q153) 59 rfl rfl
       have q206 := Tropic.Lin.radd _ _ _ _ q205 _ _ q201 _ _ q204 (Tropic.Op.subRow Mist.kit q155 q153)
       have q207 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q157 _ (@Tropic.Lin.radd _ q157 q156 _ (@Tropic.spot_intro _ q157 27 q156 59 rfl rfl) _ _ (@Tropic.spot_intro _ q157 28 _ 59 rfl rfl) _ _
         (@Tropic.spot_intro _ q157 26 _ 59 rfl rfl) (@Tropic.Op.subRow _ _ _))) _ (@Tropic.Lin.rzNeg _ q157 _ (@Tropic.Lin.req _ q157 q144 _ q175 _ _ (@Tropic.spot_intro _ q157 28 _ 59 rfl rfl) (@Mist.Rule.eq_log q3 q26
         (@Mist.Abs.mul ℂ Complex.instField (v w) (y i) q2))))
       have q208 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.radd _ q157 q149 _ q196 q155 _ q204 _ _ (@Tropic.spot_intro _ q157 26 _ 59 rfl rfl) rfl) _ q207
       have q209 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q203 _ q206) _ q208
       have q210 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q173 _ q187) _ (Tropic.Lin.rzPlus _ _ _ q199 _ q209)
       have q314 := Tropic.spot_intro Mist.kit q157 16 (Tropic.Op.sub Mist.kit q149 (Real.log B)) 59 rfl rfl
       have q327 := Tropic.spot_intro Mist.kit q157 27 q156 59 rfl rfl
       have q373 := fun (q1 : ¬q3 ≤ q5 * (q6 * D)) => have q13 := (fun (q8 : Tropic.Good Mist.kit true true q11) => have q12 := (@Iff.mpr _ (Tropic.Good Mist.kit true true q11) (Tropic.Op.leSub Mist.kit q3 q10) q8 :); (q1 q12 :) :);
         have q48 := (fun (q7 : Tropic.Good Mist.kit false false q5) => have q14 := (Tropic.Step.of_zero Mist.kit q10 false (Tropic.Step.prod_left Mist.kit q5 q9 q10 rfl q7) :); have q30 := (fun (q16 : Tropic.Good Mist.kit false false D) =>
         have q23 := (Tropic.Step.prod_right Mist.kit q20 D q21 (@Eq.refl ℝ q21) q16 :); have q24 := (Mist.Rule.bridge_nn q18 q21 true q22 (Tropic.Step.of_zero Mist.kit q21 true q23) :);
         have q27 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q24 :); have q29 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q27 :);
         (Mist.Rule.bridge_pn q3 q10 false q13 q14 q29 :) :); have q38 := (fun (q32 : Tropic.Good Mist.kit false false q5) => have q33 := (Tropic.Step.prod_left Mist.kit q5 q19 q20 rfl q32 :);
         have q34 := (Tropic.Step.prod_left Mist.kit q20 D q21 (@Eq.refl ℝ q21) q33 :); have q35 := (Mist.Rule.bridge_nn q18 q21 true q22 (Tropic.Step.of_zero Mist.kit q21 true q34) :);
         have q36 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q35 :); have q37 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q36 :);
         (Mist.Rule.bridge_pn q3 q10 false q13 q14 q37 :) :); have q40 := (fun (q31 : ¬Tropic.Good Mist.kit false false q9) => Tropic.Step.prod_nz Mist.kit q5 q9 q10 rfl q38 q31 (Tropic.Step.prod_left Mist.kit q5 q9 q10 rfl q7) :);
         have q42 := (fun (q15 : ¬Tropic.Good Mist.kit false false q6) => Tropic.Step.prod_nz Mist.kit q6 D q9 rfl q15 q30 (Classical.byContradiction q40) :); have q43 := (Iff.mp (@And.left _ _ (@Mist.powFacts B _))
         (Classical.byContradiction q42) :); have q44 := (Tropic.Step.of_zero Mist.kit B true (And.left q43) :); have q46 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl true false (Mist.Rule.bridge_nn q25 B true q45 q44) (@And.left _ _
         (@Mist.Abs.basic _ _ _ q2)) :); have q47 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q46 :); (Mist.Rule.bridge_pn q3 q10 false q13 q14 q47 :) :); have q86 := (fun
         (q49 : Tropic.Good Mist.kit false false q19) => have q56 := (Tropic.Step.prod_sign _ _ _ q55 rfl _ _ (Classical.byContradiction q52) (Tropic.Step.of_zero Mist.kit q19 true q49) :); have q57 := (@Iff.mpr
         (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q55) (Mist.Rule.eq_sign _ _ true he) q56 :); have q58 := (Tropic.Step.prod_left Mist.kit q6 D q9 rfl (Tropic.Step.sign_zero Mist.kit q6 q54 q57) :);
         have q59 := (Tropic.Step.prod_right Mist.kit q5 q9 q10 rfl q58 :); have q67 := (fun (q61 : Tropic.Good Mist.kit false false D) => have q62 := (Tropic.Step.prod_right Mist.kit q20 D q21 (@Eq.refl ℝ q21) q61 :);
         have q63 := (Mist.Rule.bridge_nn q18 q21 true q22 (Tropic.Step.of_zero Mist.kit q21 true q62) :); have q64 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q63 :);
         have q65 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q64 :); (Mist.Rule.bridge_pn q3 q10 false q13 (Tropic.Step.of_zero Mist.kit q10 false q59) q65 :) :); have q76 := (fun
         (q69 : Tropic.Good Mist.kit false false q5) => have q70 := (Tropic.Step.prod_left Mist.kit q5 q19 q20 rfl q69 :); have q71 := (Tropic.Step.prod_left Mist.kit q20 D q21 (@Eq.refl ℝ q21) q70 :);
         have q72 := (Mist.Rule.bridge_nn q18 q21 true q22 (Tropic.Step.of_zero Mist.kit q21 true q71) :); have q73 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q72 :);
         have q74 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q73 :); (Mist.Rule.bridge_pn q3 q10 false q13 (Tropic.Step.of_zero Mist.kit q10 false q59) q74 :) :); have q78 := (fun
         (q68 : ¬Tropic.Good Mist.kit false false q9) => Tropic.Step.prod_nz Mist.kit q5 q9 q10 rfl q76 q68 q59 :); have q80 := (fun (q60 : ¬Tropic.Good Mist.kit false false q6) => Tropic.Step.prod_nz Mist.kit q6 D q9 rfl q60 q67
         (Classical.byContradiction q78) :); have q81 := (Iff.mp (@And.left _ _ (Mist.powFacts B (Finset.card s))) (Classical.byContradiction q80) :); have q82 := (Tropic.Step.of_zero Mist.kit B true (And.left q81) :);
         have q83 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl true false (Mist.Rule.bridge_nn q25 B true q45 q82) (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) :); have q84 := (@Iff.mpr (Tropic.Good Mist.kit true true q3)
         (Tropic.Good Mist.kit true true q26) q28 q83 :); (Mist.Rule.bridge_pn q3 q10 false q13 (Tropic.Step.of_zero Mist.kit q10 false q59) q84 :) :); have q87 := (Tropic.Step.prod_nz Mist.kit q5 q19 q20 rfl q48 q86 :); have q116 := (fun
         (q88 : Tropic.Good Mist.kit false false D) => have q89 := (Tropic.Step.prod_right Mist.kit q5 q9 q10 rfl (Tropic.Step.prod_right Mist.kit q6 D q9 rfl q88) :); have q97 := (fun (q91 : Tropic.Good Mist.kit false false D) =>
         have q92 := (Tropic.Step.prod_right Mist.kit q20 D q21 (@Eq.refl ℝ q21) q91 :); have q93 := (Mist.Rule.bridge_nn q18 q21 true q22 (Tropic.Step.of_zero Mist.kit q21 true q92) :);
         have q94 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q93 :); have q95 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q94 :);
         (Mist.Rule.bridge_pn q3 q10 false q13 (Tropic.Step.of_zero Mist.kit q10 false q89) q95 :) :); have q106 := (fun (q99 : Tropic.Good Mist.kit false false q5) => have q100 := (Tropic.Step.prod_left Mist.kit q5 q19 q20 rfl q99 :);
         have q101 := (Tropic.Step.prod_left Mist.kit q20 D q21 (@Eq.refl ℝ q21) q100 :); have q102 := (Mist.Rule.bridge_nn q18 q21 true q22 (Tropic.Step.of_zero Mist.kit q21 true q101) :);
         have q103 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q102 :); have q104 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q103 :);
         (Mist.Rule.bridge_pn q3 q10 false q13 (Tropic.Step.of_zero Mist.kit q10 false q89) q104 :) :); have q108 := (fun (q98 : ¬Tropic.Good Mist.kit false false q9) => Tropic.Step.prod_nz Mist.kit q5 q9 q10 rfl q106 q98 q89 :);
         have q110 := (fun (q90 : ¬Tropic.Good Mist.kit false false q6) => Tropic.Step.prod_nz Mist.kit q6 D q9 rfl q90 q97 (Classical.byContradiction q108) :); have q111 := (Iff.mp (@And.left _ _ (Mist.powFacts B (Finset.card s)))
         (Classical.byContradiction q110) :); have q112 := (Tropic.Step.of_zero Mist.kit B true (And.left q111) :); have q113 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl true false (Mist.Rule.bridge_nn q25 B true q45 q112)
         (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) :); have q114 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q113 :); (Mist.Rule.bridge_pn q3 q10 false q13
         (Tropic.Step.of_zero Mist.kit q10 false q89) q114 :) :); have q239 := (fun (q211 : Tropic.Good Mist.kit false false q9) => have q212 := (Tropic.Step.prod_right Mist.kit q5 q9 q10 rfl q211 :); have q220 := (fun
         (q214 : Tropic.Good Mist.kit false false D) => have q215 := (Tropic.Step.prod_right Mist.kit q20 D q21 (@Eq.refl ℝ q21) q214 :); have q216 := (Mist.Rule.bridge_nn q18 q21 true q22 (Tropic.Step.of_zero Mist.kit q21 true q215) :);
         have q217 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q216 :); have q218 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q217 :);
         (Mist.Rule.bridge_pn q3 q10 false q13 (Tropic.Step.of_zero Mist.kit q10 false q212) q218 :) :); have q229 := (fun (q222 : Tropic.Good Mist.kit false false q5) => have q223 := (Tropic.Step.prod_left Mist.kit q5 q19 q20 rfl q222 :);
         have q224 := (Tropic.Step.prod_left Mist.kit q20 D q21 (@Eq.refl ℝ q21) q223 :); have q225 := (Mist.Rule.bridge_nn q18 q21 true q22 (Tropic.Step.of_zero Mist.kit q21 true q224) :);
         have q226 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q225 :); have q227 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q226 :);
         (Mist.Rule.bridge_pn q3 q10 false q13 (Tropic.Step.of_zero Mist.kit q10 false q212) q227 :) :); have q231 := (fun (q221 : ¬Tropic.Good Mist.kit false false q9) => Tropic.Step.prod_nz Mist.kit q5 q9 q10 rfl q229 q221 q212 :);
         have q233 := (fun (q213 : ¬Tropic.Good Mist.kit false false q6) => Tropic.Step.prod_nz Mist.kit q6 D q9 rfl q213 q220 (Classical.byContradiction q231) :); have q234 := (Iff.mp (@And.left _ _ (Mist.powFacts B (Finset.card s)))
         (Classical.byContradiction q233) :); have q235 := (Tropic.Step.of_zero Mist.kit B true (And.left q234) :); have q236 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl true false (Mist.Rule.bridge_nn q25 B true q45 q235)
         (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) :); have q237 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q236 :); (Mist.Rule.bridge_pn q3 q10 false q13
         (Tropic.Step.of_zero Mist.kit q10 false q212) q237 :) :); have q240 := (Tropic.Step.of_zero Mist.kit q139 true (Mist.Rule.log_mul _ _ _ rfl q239) :); have q241 := (Tropic.Lin.ofGood Mist.kit q157 true q145 true q139
         (Tropic.Pack.spot (Nat.pow 59 3)) q162 q240 :); have q242 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q145 _ q210) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 3))) q241 :); have q270 := (fun
         (q243 : Tropic.Good Mist.kit false false q10) => have q251 := (fun (q245 : Tropic.Good Mist.kit false false D) => have q246 := (Tropic.Step.prod_right Mist.kit q20 D q21 (@Eq.refl ℝ q21) q245 :);
         have q247 := (Mist.Rule.bridge_nn q18 q21 true q22 (Tropic.Step.of_zero Mist.kit q21 true q246) :); have q248 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q247 :);
         have q249 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q248 :); (Mist.Rule.bridge_pn q3 q10 false q13 (Tropic.Step.of_zero Mist.kit q10 false q243) q249 :) :); have q260 := (fun
         (q253 : Tropic.Good Mist.kit false false q5) => have q254 := (Tropic.Step.prod_left Mist.kit q5 q19 q20 rfl q253 :); have q255 := (Tropic.Step.prod_left Mist.kit q20 D q21 (@Eq.refl ℝ q21) q254 :);
         have q256 := (Mist.Rule.bridge_nn q18 q21 true q22 (Tropic.Step.of_zero Mist.kit q21 true q255) :); have q257 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q256 :);
         have q258 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q257 :); (Mist.Rule.bridge_pn q3 q10 false q13 (Tropic.Step.of_zero Mist.kit q10 false q243) q258 :) :); have q262 := (fun
         (q252 : ¬Tropic.Good Mist.kit false false q9) => Tropic.Step.prod_nz Mist.kit q5 q9 q10 rfl q260 q252 q243 :); have q264 := (fun (q244 : ¬Tropic.Good Mist.kit false false q6) => Tropic.Step.prod_nz Mist.kit q6 D q9 rfl q244 q251
         (Classical.byContradiction q262) :); have q265 := (Iff.mp (@And.left _ _ (Mist.powFacts B (Finset.card s))) (Classical.byContradiction q264) :); have q266 := (Tropic.Step.of_zero Mist.kit B true (And.left q265) :);
         have q267 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl true false (Mist.Rule.bridge_nn q25 B true q45 q266) (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) :); have q268 := (@Iff.mpr (Tropic.Good Mist.kit true true q3)
         (Tropic.Good Mist.kit true true q26) q28 q267 :); (Mist.Rule.bridge_pn q3 q10 false q13 (Tropic.Step.of_zero Mist.kit q10 false q243) q268 :) :); have q271 := (Tropic.Step.of_zero Mist.kit q143 true
         (Mist.Rule.log_mul _ _ _ rfl q270) :); have q303 := (fun (q272 : Tropic.Good Mist.kit false false B) => have q273 := (Tropic.Step.prod_sign Mist.kit B q19 q55 (@Eq.refl ℝ q55) true false
         (Tropic.Step.of_zero Mist.kit B true q272) q134 :); have q274 := (@Iff.mpr (Tropic.Good Mist.kit true true q6) (Tropic.Good Mist.kit true true q55) (Mist.Rule.eq_sign _ _ true he) q273 :);
         have q275 := (Tropic.Step.prod_left Mist.kit q6 D q9 rfl (Tropic.Step.sign_zero Mist.kit q6 q54 q274) :); have q276 := (Tropic.Step.prod_right Mist.kit q5 q9 q10 rfl q275 :); have q284 := (fun
         (q278 : Tropic.Good Mist.kit false false D) => have q279 := (Tropic.Step.prod_right Mist.kit q20 D q21 (@Eq.refl ℝ q21) q278 :); have q280 := (Mist.Rule.bridge_nn q18 q21 true q22 (Tropic.Step.of_zero Mist.kit q21 true q279) :);
         have q281 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q280 :); have q282 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q281 :);
         (Mist.Rule.bridge_pn q3 q10 false q13 (Tropic.Step.of_zero Mist.kit q10 false q276) q282 :) :); have q293 := (fun (q286 : Tropic.Good Mist.kit false false q5) => have q287 := (Tropic.Step.prod_left Mist.kit q5 q19 q20 rfl q286 :);
         have q288 := (Tropic.Step.prod_left Mist.kit q20 D q21 (@Eq.refl ℝ q21) q287 :); have q289 := (Mist.Rule.bridge_nn q18 q21 true q22 (Tropic.Step.of_zero Mist.kit q21 true q288) :);
         have q290 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q289 :); have q291 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q290 :);
         (Mist.Rule.bridge_pn q3 q10 false q13 (Tropic.Step.of_zero Mist.kit q10 false q276) q291 :) :); have q295 := (fun (q285 : ¬Tropic.Good Mist.kit false false q9) => Tropic.Step.prod_nz Mist.kit q5 q9 q10 rfl q293 q285 q276 :);
         have q297 := (fun (q277 : ¬Tropic.Good Mist.kit false false q6) => Tropic.Step.prod_nz Mist.kit q6 D q9 rfl q277 q284 (Classical.byContradiction q295) :); have q298 := (Iff.mp (@And.left _ _ (Mist.powFacts B (Finset.card s)))
         (Classical.byContradiction q297) :); have q299 := (Tropic.Step.of_zero Mist.kit B true (And.left q298) :); have q300 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl true false (Mist.Rule.bridge_nn q25 B true q45 q299)
         (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) :); have q301 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q300 :); (Mist.Rule.bridge_pn q3 q10 false q13
         (Tropic.Step.of_zero Mist.kit q10 false q276) q301 :) :); have q304 := (Tropic.Step.prod_nz Mist.kit B q19 q55 rfl q303 q86 :); have q305 := (Tropic.Step.of_zero Mist.kit q148 true (Mist.Rule.log_mul _ _ _ rfl q304) :);
         have q306 := (Tropic.Lin.ofGood Mist.kit q157 true q145 true q148 (Tropic.Pack.spot (Nat.pow 59 14)) q183 q305 :); have q307 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 7)))
         (Tropic.Lin.ofGood _ _ _ q145 _ _ _ q166 q271) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 14))) q306 :); have q316 := (Tropic.Step.of_zero Mist.kit q151 false (Mist.Rule.log_mul _ _ _ rfl q87) :);
         have q317 := (Tropic.Lin.ofGood Mist.kit q157 true q145 false q151 (Tropic.Pack.spot (Nat.pow 59 19)) q191 q316 :); have q319 := (Tropic.Step.prod_nz Mist.kit q20 D q21 (@Eq.refl ℝ q21) q87 q116 :);
         have q320 := (Tropic.Step.of_zero Mist.kit q154 false (Mist.Rule.log_mul _ _ _ rfl q319) :); have q321 := (Tropic.Lin.ofGood Mist.kit q157 true q145 false q154 (Tropic.Pack.spot (Nat.pow 59 22)) q200 q320 :); have q369 := (fun
         (q136 : Tropic.Good Mist.kit true false D) => have q309 := (Tropic.Step.prod_sign Mist.kit q6 D q9 (@Eq.refl ℝ q9) false false q54 q136 :); have q310 := (Tropic.Step.prod_sign _ _ _ q10 rfl _ false
         (Classical.byContradiction q132) q309 :); have q313 := (fun (q308 : Tropic.Good Mist.kit true true q25) => have q311 := (Tropic.Step.prod_sign _ _ q18 q26 rfl _ false q308 (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) :);
         have q312 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q311 :); (Mist.Rule.bridge_pn q3 q10 false q13 q310 q312 :) :); have q315 := (Tropic.Lin.ofGood _ _ true q145 true _ _ q314
         (Mist.Rule.bridge_lr q25 B false q45 q313) :); have q318 := (Tropic.Lin.plus Mist.kit q157 true q145 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 16))) q315 (Tropic.Pack.spot (Nat.pow 59 19)) q317 :); have q325 := (fun
         (q322 : Tropic.Good Mist.kit true true q18) => have q323 := (Tropic.Step.prod_sign _ q25 _ q26 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q322 :); have q324 := (@Iff.mpr (Tropic.Good Mist.kit true true q3)
         (Tropic.Good Mist.kit true true q26) q28 q323 :); (Mist.Rule.bridge_pn q3 q10 false q13 q310 q324 :) :); have q326 := (Tropic.Lin.ofGood _ _ true q145 true _ _ q205 (Mist.Rule.bridge_lr q18 q21 false q22 q325) :); have q331 := (fun
         (q328 : Tropic.Good Mist.kit false false q25) => have q329 := (Tropic.Step.prod_sign _ _ q18 q26 rfl _ false (Tropic.Step.of_zero Mist.kit q25 true q328) (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) :); have q330 := (@Iff.mpr
         (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q329 :); (Mist.Rule.bridge_pn q3 q10 false q13 q310 q330 :) :); have q335 := (fun (q332 : Tropic.Good Mist.kit false false q18) =>
         have q333 := (Tropic.Step.prod_sign _ q25 _ q26 rfl false _ (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) (Tropic.Step.of_zero Mist.kit q18 true q332) :); have q334 := (@Iff.mpr (Tropic.Good Mist.kit true true q3)
         (Tropic.Good Mist.kit true true q26) q28 q333 :); (Mist.Rule.bridge_pn q3 q10 false q13 q310 q334 :) :); have q336 := (Tropic.Step.prod_nz Mist.kit q25 q18 q26 rfl q331 q335 :); have q337 := (Tropic.Step.of_zero Mist.kit q156 false
         (Mist.Rule.log_mul _ _ _ rfl q336) :); have q338 := (Tropic.Lin.ofGood Mist.kit q157 true q145 false q156 (Tropic.Pack.spot (Nat.pow 59 27)) q327 q337 :); have q339 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 59 24))) q326 (Tropic.Pack.spot (Nat.pow 59 27)) q338 :); have q340 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 59 22)) q321 _ q339 :); have q341 := (Tropic.Lin.plus _ _ _ _ _
         (Tropic.Lin.plus _ _ _ _ _ q242 _ q307) _ (Tropic.Lin.plus _ _ _ _ _ q318 _ q340) :); have q367 := (fun (q342 : Tropic.Good Mist.kit true true q10) => have q343 := (Tropic.Step.of_zero Mist.kit q10 false
         (Tropic.Step.sign_zero _ _ q310 q342) :); have q350 := (fun (q345 : Tropic.Good Mist.kit false false D) => have q346 := (Tropic.Step.prod_right Mist.kit q20 D q21 (@Eq.refl ℝ q21) q345 :);
         have q347 := (Mist.Rule.bridge_nn q18 q21 true q22 (Tropic.Step.of_zero Mist.kit q21 true q346) :); have q348 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q347 :);
         have q349 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q348 :); (Mist.Rule.bridge_pn q3 q10 false q13 q343 q349 :) :); have q358 := (fun (q352 : Tropic.Good Mist.kit false false q5) =>
         have q353 := (Tropic.Step.prod_left Mist.kit q5 q19 q20 rfl q352 :); have q354 := (Tropic.Step.prod_left Mist.kit q20 D q21 (@Eq.refl ℝ q21) q353 :); have q355 := (Mist.Rule.bridge_nn q18 q21 true q22
         (Tropic.Step.of_zero Mist.kit q21 true q354) :); have q356 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl false true (@And.left _ _ (@Mist.Abs.basic _ _ _ _)) q355 :); have q357 := (@Iff.mpr (Tropic.Good Mist.kit true true q3)
         (Tropic.Good Mist.kit true true q26) q28 q356 :); (Mist.Rule.bridge_pn q3 q10 false q13 q343 q357 :) :); have q360 := (fun (q351 : ¬Tropic.Good Mist.kit false false q9) => Tropic.Step.prod_nz Mist.kit q5 q9 q10 rfl q358 q351
         (Tropic.Step.sign_zero _ _ q310 q342) :); have q362 := (fun (q344 : ¬Tropic.Good Mist.kit false false q6) => Tropic.Step.prod_nz Mist.kit q6 D q9 rfl q344 q350 (Classical.byContradiction q360) :); have q363 := (Iff.mp
         (@And.left _ _ (Mist.powFacts B (Finset.card s))) (Classical.byContradiction q362) :); have q364 := (Tropic.Step.of_zero Mist.kit B true (And.left q363) :); have q365 := (Tropic.Step.prod_sign Mist.kit q25 q18 q26 rfl true false
         (Mist.Rule.bridge_nn q25 B true q45 q364) (@And.left _ _ (@Mist.Abs.basic _ _ _ q2)) :); have q366 := (@Iff.mpr (Tropic.Good Mist.kit true true q3) (Tropic.Good Mist.kit true true q26) q28 q365 :);
         (Mist.Rule.bridge_pn q3 q10 false q13 q343 q366 :) :); (Tropic.Lin.finish Mist.kit q157 true q145 true (Tropic.Pack.spot (Nat.pow 59 9)) (@Tropic.spot_intro _ _ 9 _ 59 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 0)) (Tropic.Pack.spot (Nat.pow 59 1))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 59 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 3)) (Tropic.Pack.spot (Nat.pow 59 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 2))))) (Tropic.Pack.plus (Tropic.Pack.swap
         (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 5)) (Tropic.Pack.spot (Nat.pow 59 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 6))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 7))
         (Tropic.Pack.spot (Nat.pow 59 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 6)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 9))
         (Tropic.Pack.spot (Nat.pow 59 8))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 10))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 11)) (Tropic.Pack.spot (Nat.pow 59 12)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 13)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 14)) (Tropic.Pack.spot (Nat.pow 59 15))) (Tropic.Pack.swap (Tropic.Pack.spot
         (Nat.pow 59 13)))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 15))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.spot (Nat.pow 59 16)) (Tropic.Pack.spot (Nat.pow 59 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 17)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 5)) (Tropic.Pack.spot (Nat.pow 59 12)))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 18))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 19)) (Tropic.Pack.spot (Nat.pow 59 20))) (Tropic.Pack.swap
         (Tropic.Pack.spot (Nat.pow 59 18))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 20)) (Tropic.Pack.spot (Nat.pow 59 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 21)))))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 22)) (Tropic.Pack.spot (Nat.pow 59 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 21))))) (Tropic.Pack.plus
         (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 24)) (Tropic.Pack.spot (Nat.pow 59 23))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 25))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
         (Nat.pow 59 17)) (Tropic.Pack.spot (Nat.pow 59 25))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 26)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 27))
         (Tropic.Pack.spot (Nat.pow 59 28))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 26))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 10)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 28))))))))))
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 3)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 7))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 14))))) (Tropic.Pack.plus (Tropic.Pack.plus
         (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 16))) (Tropic.Pack.spot (Nat.pow 59 19))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 59 22)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 59 24)))
         (Tropic.Pack.spot (Nat.pow 59 27)))))) q341 0 (@Tropic.checked _ q157 _ 59 rfl rfl) (Mist.Rule.bridge_s q3 q10 false q13 q367) :) :); have q370 := (Tropic.Step.prod_sign _ _ _ _ rfl false true q135
         (Tropic.Step.sign_cover _ _ q369) :); have q371 := (Tropic.Step.sign_zero _ _ (Classical.byContradiction q119) q370 :); (Tropic.Step.prod_nz Mist.kit q20 D q21 (@Eq.refl ℝ q21) q87 q116 q371 :)
       exact Classical.byContradiction q373)

lemma v_monomial_sub_le (d : ι →₀ ℕ) {B D : ℝ} (hD : 0 ≤ D) {x y : ι → ℂ}
    (hx : ∀ i, w.v (x i) ≤ B) (hy : ∀ i, w.v (y i) ≤ B)
    (hxy : ∀ i, w.v (x i - y i) ≤ D) :
    w.v ((∏ i ∈ d.support, x i ^ d i) - ∏ i ∈ d.support, y i ^ d i) ≤
      w.loss d.degree * B ^ (d.degree - 1) * D := by
  simpa [Finset.prod_sigma, Finsupp.degree_apply] using
    w.v_prod_sub_le (d.support.sigma fun i => Finset.range (d i)) hD
      (x := fun p => x p.1) (y := fun p => y p.1)
      (fun _ _ => hx _) (fun _ _ => hy _) (fun _ _ => hxy _)

private lemma v_eval_sub_le_of_support (P : MvPolynomial ι ℂ) {B C D M : ℝ}
    (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hd : ∀ d ∈ P.support, w.loss d.degree * B ^ (d.degree - 1) ≤ M)
    (hc : ∀ d, w.v (P.coeff d) ≤ C) {x y : ι → ℂ}
    (hx : ∀ i, w.v (x i) ≤ B) (hy : ∀ i, w.v (y i) ≤ B)
    (hxy : ∀ i, w.v (x i - y i) ≤ D) :
    w.v (P.eval x - P.eval y) ≤ w.loss P.support.card * C * M * D := by
  have hC := (w.v.nonneg _).trans (hc 0)
  rw [eval_eq, eval_eq, ← Finset.sum_sub_distrib, mul_assoc, mul_assoc]
  refine w.v_sum _ _ (by positivity) fun d hd' => ?_
  rw [← mul_sub, map_mul]
  exact mul_le_mul (hc d) ((w.v_monomial_sub_le d hD hx hy hxy).trans
    (mul_le_mul_of_nonneg_right (hd d hd') hD)) (w.v.nonneg _) hC

lemma v_eval_sub_le (P : MvPolynomial ι ℂ) {B C D : ℝ} (hB : 1 ≤ B) (hD : 0 ≤ D)
    (hc : ∀ d, w.v (P.coeff d) ≤ C) {x y : ι → ℂ}
    (hx : ∀ i, w.v (x i) ≤ B) (hy : ∀ i, w.v (y i) ≤ B)
    (hxy : ∀ i, w.v (x i - y i) ≤ D) :
    w.v (P.eval x - P.eval y) ≤
      w.loss P.support.card * C * w.loss P.totalDegree * B ^ (P.totalDegree - 1) * D := by
  have h0 := loss_nonneg w (Nat.cast_nonneg (α := ℝ) P.totalDegree)
  rw [mul_assoc _ (w.loss P.totalDegree)]
  refine v_eval_sub_le_of_support w P hD (by positivity) ?_ hc hx hy hxy
  intro d hd
  have he : d.degree ≤ P.totalDegree := le_totalDegree hd
  exact mul_le_mul (loss_mono w (by exact_mod_cast he))
    (pow_le_pow_right₀ hB (Nat.sub_le_sub_right he _)) (by positivity) h0

lemma v_eval_sub_le_of_isHomogeneous {P : MvPolynomial ι ℂ} {n : ℕ}
    (hP : P.IsHomogeneous n) {B C D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hc : ∀ d, w.v (P.coeff d) ≤ C) {x y : ι → ℂ}
    (hx : ∀ i, w.v (x i) ≤ B) (hy : ∀ i, w.v (y i) ≤ B)
    (hxy : ∀ i, w.v (x i - y i) ≤ D) :
    w.v (P.eval x - P.eval y) ≤ w.loss P.support.card * C * w.loss n * B ^ (n - 1) * D := by
  have h0 := loss_nonneg w (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_assoc _ (w.loss n)]
  refine v_eval_sub_le_of_support w P hD (by positivity) ?_ hc hx hy hxy
  intro d hd
  rw [Finsupp.degree_apply, ← hP.degree_eq_sum_deg_support hd]

end OAI.NumberTheory.RankCircuits.EC.World
