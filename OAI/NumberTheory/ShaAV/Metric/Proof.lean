-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.ShaAV.Metric.API
import OAI.NumberTheory.ShaAV.Metric.Complete
import OAI.NumberTheory.ShaAV.Metric.FirstOrder
import OAI.NumberTheory.ShaAV.Metric.Weight

/-!
# Existence of canonical metrics

We finish the construction in `MetricKit`. The last ingredient is
division by n in the good reduction ball: choose an approximate inverse
a, solve first for multiplication by na via contraction, and multiply
by a.
-/

noncomputable section
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC

namespace SAV

private lemma approx_inv (w : World) [Mist.Ultra w.v] (n : ℕ) (hn : w.v n = 1) :
    ∃ a m : ℕ, n * a = m + 1 ∧ w.v m < 1 := by
  cases w with
  | inf g => exact (World.not_ultra g inferInstance).elim
  | @fin p e =>
    have hnd := (World.v_nat_unit e n).mp hn
    have hn0 : 0 < n := Nat.pos_of_ne_zero (fun h => hnd (h.symm ▸ dvd_zero _))
    have hpow := Nat.ModEq.pow_totient (p.property.coprime_iff_not_dvd.mpr hnd).symm
    have ht := Nat.totient_pos.mpr p.property.pos
    have hm := pow_pos hn0 p.val.totient
    refine ⟨n ^ (p.val.totient - 1), n ^ p.val.totient - 1, ?_, ?_⟩
    · rw [← pow_succ', Nat.sub_add_cancel ht, Nat.sub_add_cancel hm]
    · have hd := (Nat.modEq_iff_dvd' hm).mp hpow.symm
      refine lt_of_le_of_ne (Mist.Ultra.nat ..) ?_
      exact fun h => (World.v_nat_unit _ _).mp h hd

namespace AV.MetricInput

variable {X : AV} [X.Standard] {w : World}

private lemma surj [Mist.Ultra w.v] (h : X.MetricInput w 1)
    (n : ℕ) (hn : w.v n = 1) (x : X) (hx : X.chord w x 0 < 1) :
    ∃ y, X.chord w y 0 < 1 ∧ n • y = x := by
  obtain ⟨a,m,ha,hm⟩ := approx_inv w n hn
  let r := X.chord w x 0
  let f (y : X) := x - m • y
  have hf y (hy : X.chord w y 0 ≤ r) : X.chord w (f y) 0 ≤ r := by
    have he := X.gap_sub w x (m • y) 0 0
    simp only [sub_zero, h.gap_eq] at he
    exact he.trans (max_le le_rfl ((h.chord_nsmul_zero_le m y).trans hy))
  have hc y z (hy : X.chord w y 0 ≤ r) (hz : X.chord w z 0 ≤ r) :
      X.chord w (f y) (f z) ≤ max (w.v m) r * X.chord w y z := by
    have ed : X.chord w (y-z) 0 = X.chord w y z := by simp [← h.gap_eq]
    have hr : X.chord w (y-z) 0 ≤ r := by
      rw [ed]
      exact (X.chord_triangle_ultra w y 0 z).trans
        (max_le hy ((X.chord_comm ..).le.trans hz))
    rw [X.chord_comm, ← h.gap_eq,
      X.gap_eq w (show f z - f y = m • (y-z) - 0 by unfold f; rw [smul_sub]; abel),
      h.gap_eq]
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 qi2
     let q2 := PV.chord X.toPV w (m • (y - z)) 0
     let q3 := DFunLike.coe (World.v w) (Nat.cast m)
     let q4 := PV.chord X.toPV w y z
     let q5 := PV.chord X.toPV w x 0
     let q6 : ℝ := Tropic.Op.sup Mist.kit q3 q5
     let q7 : ℝ := Tropic.Op.mul Mist.kit q6 q4
     let q8 := Real.log q7
     let q9 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) q8
     let q10 := PV.chord X.toPV w (y - z) 0
     let q11 : ℝ := Tropic.Op.sup Mist.kit q3 q10
     let q12 : ℝ := Tropic.Op.mul Mist.kit q11 q10
     let q13 : (Tropic.Basis Mist.kit) := { base := 37, env := Tropic.fork Mist.kit 9 (Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q3)) fun h =>
                                              Real.log q3) (Tropic.fork Mist.kit 2 (fun h => Real.log q6) (Tropic.fork Mist.kit 3 (fun h => Real.log q4) fun h => Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)))) (Tropic.fork Mist.kit 6
                                              (Tropic.fork Mist.kit 5 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) q8) fun h => q8) (Tropic.fork Mist.kit 7 (fun h => q9) (Tropic.fork Mist.kit 8
                                              (fun h => Real.log q2) fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q3))))) (Tropic.fork Mist.kit 14 (Tropic.fork Mist.kit 11 (Tropic.fork Mist.kit 10 (fun h => Real.log q11)
       fun h => Real.log q10) (Tropic.fork Mist.kit 12 (fun h => Tropic.Op.add Mist.kit (Real.log q11) (Real.log q10)) (Tropic.fork Mist.kit 13 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q11) (Real.log q10))
       (Real.log q12)) fun h => Real.log q12))) (Tropic.fork Mist.kit 16 (Tropic.fork Mist.kit 15 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) fun h => Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q5))
       (Tropic.fork Mist.kit 17 (fun h => Real.log q5) (Tropic.fork Mist.kit 18 (fun h => Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q10)) fun h => Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q5))))) }
     have q14 := Tropic.spot_intro Mist.kit q13 0 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q3)) 37 rfl rfl
     have q15 := Tropic.spot_intro Mist.kit q13 1 (Real.log q3) 37 rfl rfl
     have q16 := Tropic.spot_intro Mist.kit q13 2 (Real.log q6) 37 rfl rfl
     have q17 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q3)
     have q18 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q17)
     have q19 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ q13 _ _ q16 _ _ (@Tropic.spot_intro _ q13 3 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ q13 4 _ 37 rfl rfl) rfl)
     have q20 := Tropic.spot_intro Mist.kit q13 5 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) q8) 37 rfl rfl
     have q21 := Tropic.spot_intro Mist.kit q13 4 (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) 37 rfl rfl
     have q22 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) q8
     have q23 := Tropic.Lin.radd _ _ _ _ q20 _ _ (Tropic.spot_intro Mist.kit q13 6 q8 37 rfl rfl) _ _ q21 q22
     have q24 := Tropic.spot_intro Mist.kit q13 8 (Real.log q2) 37 rfl rfl
     have q25 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q13 7 q9 37 rfl rfl) _ _ (Tropic.spot_intro Mist.kit q13 6 q8 37 rfl rfl) _ _ q24 (Tropic.Op.subRow Mist.kit (Real.log q2) q8)
     have q26 := Tropic.Lin.rzPlus _ _ _ q23 _ (Tropic.Lin.rzNeg _ _ _ q25)
     have q27 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q18 _ q19) _ q26
     have q28 := Tropic.spot_intro Mist.kit q13 15 (Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q12)) 37 rfl rfl
     have q29 := Tropic.spot_intro Mist.kit q13 14 (Real.log q12) 37 rfl rfl
     have q30 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q12)
     have q31 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.req _ q13 _ _ (@Tropic.spot_intro _ q13 11 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ q13 3 _ 37 rfl rfl) (@Mist.Rule.eq_log q10 q4 ed))
     have q32 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q24 q30) _ q31
     have q33 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ q13 _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 13 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ q13 14 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ q13 12 _ 37 rfl rfl)
       (@Tropic.Op.subRow _ _ _))) _ q32
     have q34 := Tropic.spot_intro Mist.kit q13 9 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q3)) 37 rfl rfl
     have q35 := Tropic.spot_intro Mist.kit q13 10 (Real.log q11) 37 rfl rfl
     have q36 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q3)
     have q37 := Tropic.Lin.radd _ _ _ _ q35 _ _ (@Tropic.spot_intro _ q13 11 _ 37 rfl rfl) _ _ (@Tropic.spot_intro _ q13 12 _ 37 rfl rfl) rfl
     have q38 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q34 _ _ q15 _ _ q35 q36) _ q37
     have q39 := Tropic.Lin.rzPlus _ _ _ q27 _ (Tropic.Lin.rzPlus _ _ _ q38 _ q33)
     have q45 := Mist.Rule.bridge_nn q6 q5 false (Tropic.Op.maxY Mist.kit q3 q5) (PV.chord_nonneg X.toPV w x 0)
     have q46 := @Iff.mp (Tropic.Good Mist.kit true false q10) (Tropic.Good Mist.kit true false q4) (Mist.Rule.eq_sign _ _ false ed) (PV.chord_nonneg X.toPV w (y - z) 0)
     have q47 := Tropic.Step.prod_sign Mist.kit q6 q4 q7 (@Eq.refl ℝ q7) false false q45 q46
     have q48 := Mist.Rule.bridge_nn q11 q10 false (Tropic.Op.maxY Mist.kit q3 q10) (PV.chord_nonneg X.toPV w (y - z) 0)
     have q50 := @chord_nsmul_zero_contraction _ qi1 _ qi2 h m _ (LE.le.trans_lt hr hx)
     have q51 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q12)) (Tropic.Op.leSub Mist.kit q2 q12) q50
     have q55 := Tropic.spot_intro Mist.kit q13 17 (Real.log q5) 37 rfl rfl
     have q56 := Tropic.spot_intro Mist.kit q13 16 (Tropic.Op.sub Mist.kit (Real.log q6) (Real.log q5)) 37 rfl rfl
     have q57 := Tropic.Op.subRow Mist.kit (Real.log q6) (Real.log q5)
     have q58 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q56 _ _ q55 _ _ q16 q57)
     have q59 := Tropic.spot_intro Mist.kit q13 18 (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q10)) 37 rfl rfl
     have q60 := Tropic.spot_intro Mist.kit q13 11 (Real.log q10) 37 rfl rfl
     have q61 := Tropic.Op.subRow Mist.kit (Real.log q11) (Real.log q10)
     have q62 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q25) _ (Tropic.Lin.radd _ _ _ _ q59 _ _ q60 _ _ q35 q61)
     have q63 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzPlus _ _ _ q58 _ q19) _ (Tropic.Lin.rzPlus _ _ _ q23 _ q62)
     have q64 := Tropic.Lin.rzPlus _ _ _ q37 _ (@Tropic.Lin.rzNeg _ q13 _ (@Tropic.Lin.radd _ q13 _ _ (@Tropic.spot_intro _ q13 13 _ 37 rfl rfl) _ _ q29 _ _ (@Tropic.spot_intro _ q13 12 _ 37 rfl rfl) (@Tropic.Op.subRow _ _ _)))
     have q65 := Tropic.spot_intro Mist.kit q13 19 (Tropic.Op.sub Mist.kit (Real.log q10) (Real.log q5)) 37 rfl rfl
     have q66 := Tropic.Op.subRow Mist.kit (Real.log q10) (Real.log q5)
     have q67 := Tropic.Lin.rzPlus _ _ _ q31 _ (Tropic.Lin.radd _ _ _ _ q65 _ _ q55 _ _ q60 q66)
     have q68 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q28 _ _ q29 _ _ q24 q30) _ q67
     have q69 := Tropic.Lin.rzPlus _ _ _ q63 _ (Tropic.Lin.rzPlus _ _ _ q64 _ q68)
     have q71 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q10 q5)) (Tropic.Op.leSub Mist.kit q10 q5) hr
     have q122 := fun (q1 : ¬q2 ≤ max q3 r * q4) => have q44 := (fun (q42 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q7)) => have q43 := (@Iff.mpr _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q7))
       (Tropic.Op.leSub Mist.kit q2 q7) q42 :); (q1 q43 :) :); have q53 := (fun (q41 : Tropic.Good Mist.kit true true q10) => have q49 := (Tropic.Step.prod_sign Mist.kit q11 q10 q12 (@Eq.refl ℝ q12) false true q48 q41 :);
       (Mist.Rule.bridge_pn q2 q7 false q44 q47 (Mist.Rule.bridge_nn q2 q12 true q51 q49) :) :); have q74 := (fun (q70 : Tropic.Good Mist.kit true true q5) => have q72 := (Tropic.Step.prod_sign Mist.kit q11 q10 q12
       (@Eq.refl ℝ q12) false true q48 (Mist.Rule.bridge_nn q10 q5 true q71 q70) :); (Mist.Rule.bridge_pn q2 q7 false q44 q47 (Mist.Rule.bridge_nn q2 q12 true q51 q72) :) :); have q75 := (Mist.Rule.bridge_l q6 q5 false
       (Tropic.Op.maxY Mist.kit q3 q5) q74 :); have q78 := (fun (q76 : Tropic.Good Mist.kit false false q6) => Mist.Rule.bridge_np q6 q5 false (Tropic.Op.maxY Mist.kit q3 q5) q74 (Tropic.Step.of_zero Mist.kit q6 true q76) :);
       have q83 := (fun (q79 : Tropic.Good Mist.kit false false q4) => have q80 := (@Iff.mpr (Tropic.Good Mist.kit true true q10) (Tropic.Good Mist.kit true true q4) (Mist.Rule.eq_sign _ _ true ed)
       (Tropic.Step.of_zero Mist.kit q4 true q79) :); have q81 := (Tropic.Step.prod_sign Mist.kit q11 q10 q12 (@Eq.refl ℝ q12) false true q48 q80 :); (Mist.Rule.bridge_pn q2 q7 false q44 q47 (Mist.Rule.bridge_nn q2 q12 true q51 q81) :) :);
       have q84 := (Tropic.Step.prod_nz Mist.kit q6 q4 q7 (@Eq.refl ℝ q7) q78 q83 :); have q85 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q6) (Real.log q4)) q8) true
       (Mist.Rule.log_mul _ _ _ rfl q84) :); have q86 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Lin.ofGood _ _ true q9 false _ _ q56 q75) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5)))
       (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q20 q85) :); have q87 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q69) _ q86 :); have q88 := (Mist.Rule.bridge_np q11 q10 false (Tropic.Op.maxY Mist.kit q3 q10) q53 :);
       have q93 := (fun (q91 : Tropic.Good Mist.kit false false q11) => Mist.Rule.bridge_np q11 q10 false (Tropic.Op.maxY Mist.kit q3 q10) q53 (Tropic.Step.of_zero Mist.kit q11 true q91) :); have q97 := (fun
       (q94 : Tropic.Good Mist.kit false false q10) => have q95 := (Tropic.Step.prod_sign Mist.kit q11 q10 q12 (@Eq.refl ℝ q12) false true q48 (Tropic.Step.of_zero Mist.kit q10 true q94) :); (Mist.Rule.bridge_pn q2 q7 false q44 q47
       (Mist.Rule.bridge_nn q2 q12 true q51 q95) :) :); have q98 := (Tropic.Step.prod_nz Mist.kit q11 q10 q12 (@Eq.refl ℝ q12) q93 q97 :); have q99 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
       (Real.log q11) (Real.log q10)) (Real.log q12)) false (Mist.Rule.log_mul _ _ _ rfl q98) :); have q100 := (Tropic.Lin.ofGood _ _ _ q9 _ _ _ (@Tropic.spot_intro _ q13 13 _ 37 rfl rfl) q99 :);
       have q102 := (Mist.Rule.bridge_lr q2 q12 false q51 (Mist.Rule.bridge_pn q2 q7 false q44 q47) :); have q103 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q65 (Mist.Rule.bridge_lr q10 q5 false q71 q53) :);
       have q104 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q28 q102) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19))) q103 :); have q108 := (fun
       (q106 : Tropic.Good Mist.kit true true q7) => Tropic.Step.prod_nz Mist.kit q6 q4 q7 (@Eq.refl ℝ q7) q78 q83 (Tropic.Step.sign_zero _ _ q47 q106) :); have q110 := (fun (q54 : ¬Tropic.Good Mist.kit false false
       (Tropic.Op.sub Mist.kit q11 q3)) => have q89 := (Tropic.Step.of_zero _ _ true (Tropic.Op.maxComp Mist.kit q3 q10 q54) :); have q90 := (Tropic.Lin.ofGood _ _ true q9 true _ _ q59 (Mist.Rule.bridge_lr q11 q10 false q89 q88) :);
       have q101 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) q90 (Tropic.Pack.spot (Nat.pow 37 13)) q100 :); have q105 := (Tropic.Lin.plus _ _ _ _ _ q87 _ (Tropic.Lin.plus _ _ _ _ _ q101 _ q104) :);
       (Tropic.Lin.finish Mist.kit q13 true q9 true (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.spot_intro Mist.kit q13 7 q9 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16)) (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5)) (Tropic.Pack.spot
       (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 8))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 18)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10))))))) (Tropic.Pack.plus
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus
       (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15))
       (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3)))))
       (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 19)) (Tropic.Pack.spot (Nat.pow 37 17))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 11)))))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 16))
       (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 18))) (Tropic.Pack.spot (Nat.pow 37 13))) (Tropic.Pack.plus (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 19)))))) q105 0 (@Tropic.checked _ q13 _ 37 rfl rfl) (Mist.Rule.bridge_s q2 q7 false q44 q108) :) :); have q111 := (Tropic.Step.of_zero _ _ true
       (Classical.byContradiction q110) :); have q113 := (fun (q40 : Tropic.Good Mist.kit true true q3) => Mist.Rule.bridge_np q11 q10 false (Tropic.Op.maxY Mist.kit q3 q10) q53 (Mist.Rule.bridge_nn q11 q3 true q111 q40) :);
       have q114 := (Mist.Rule.bridge_l q6 q3 false (Tropic.Op.maxX Mist.kit q3 q5) q113 :); have q115 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Lin.ofGood _ _ true q9 false _ _ q14 q114) (Tropic.Pack.swap
       (Tropic.Pack.spot (Nat.pow 37 5))) (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q20 q85) :); have q116 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q9 _ q39) _ q115 :); have q117 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot
       (Nat.pow 37 13)) q100 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15))) (Tropic.Lin.ofGood _ _ true q9 true _ _ q28 q102) :); have q118 := (Mist.Rule.bridge_eq _ _ (Classical.byContradiction q110) :);
       have q119 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Real.log q11) (Real.log q3)) true q118 :); have q120 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 9)))
       (Tropic.Lin.ofGood _ _ _ q9 _ _ _ q34 q119) _ q117 :); (Tropic.Lin.finish Mist.kit q13 true q9 true (Tropic.Pack.spot (Nat.pow 37 7)) (@Tropic.spot_intro _ _ 7 _ 37 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.spot (Nat.pow 37 1)))
                                                                 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 2))))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 2)) (Tropic.Pack.spot
                                                                 (Nat.pow 37 3))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 5))
                                                                 (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 4)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                                                                 (Nat.pow 37 7)) (Tropic.Pack.spot (Nat.pow 37 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 8))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 9)) (Tropic.Pack.spot (Nat.pow 37 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 10)))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 10)) (Tropic.Pack.spot (Nat.pow 37 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 12))))) (Tropic.Pack.plus
                                                                 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 37 12))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 15)) (Tropic.Pack.spot (Nat.pow 37 14))) (Tropic.Pack.swap
                                                                 (Tropic.Pack.spot (Nat.pow 37 8)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 11)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 3)))))))))
                                                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 0)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 5))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot
                                                                 (Nat.pow 37 9))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 37 13)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 37 15)))))) (Tropic.Lin.plus _ _ _ _ _ q116 _ q120) 0
                                                                 (@Tropic.checked _ q13 _ 37 rfl rfl) (Mist.Rule.bridge_s q2 q7 false q44 q108) :)
     exact Classical.byContradiction q122)
  obtain ⟨y, hy, he⟩ := X.chord_fixedPoint w 0 (X.chord_nonneg ..) hx
    (le_max_of_le_left (w.v.nonneg _)) (max_lt hm hx) f hf hc
  refine ⟨a • y, (h.chord_nsmul_zero_le a y).trans_lt (hy.trans_lt hx), ?_⟩
  rw [← mul_smul, ha, add_smul, one_smul, add_comm]
  exact (sub_eq_iff_eq_add.mp he).symm

private lemma finish {C : ℝ} (h : X.MetricInput w C) :
    ∃ wt, X.MetricLaws w (C ^ 2) wt := by
  obtain ⟨wt, H⟩ := h.exists_dupWeight
  have hC : C ≤ C ^ 2 := by (set_option backward.isDefEq.respectTransparency false in
                             let q2 : ℝ := Tropic.Op.pow Mist.kit C 2
                             have q3 := Tropic.Op.subRow Mist.kit (Real.log C) (Real.log q2)
                             let q4 : ℝ := Tropic.Op.sub Mist.kit (Real.log C) (Real.log q2)
                             have q5 := Tropic.spot_intro Mist.kit ({ base := 13, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log C) (Tropic.fork Mist.kit 2 (fun h => q4)
                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)) fun h => Real.log (Tropic.Step.one Mist.kit))) }) 2 q4 13 rfl rfl
                             have q6 := Tropic.spot_intro Mist.kit ({ base := 13, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log C) (Tropic.fork Mist.kit 2 (fun h => q4)
                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)) fun h => Real.log (Tropic.Step.one Mist.kit))) }) 0 (Real.log q2) 13 rfl rfl
                             have q7 := Tropic.spot_intro Mist.kit ({ base := 13, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log C) (Tropic.fork Mist.kit 2 (fun h => q4)
                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)) fun h => Real.log (Tropic.Step.one Mist.kit))) }) 1 (Real.log C) 13 rfl rfl
                             have q8 := Tropic.Lin.rzNeg _ _ _ (Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 q3)
                             have q9 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)
                             have q10 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 3 _ 13 rfl rfl) _ _ q7 _ _ (@Tropic.spot_intro _ _ 4 _ 13 rfl rfl) q9
                             have q11 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 13 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 13 rfl rfl) 1 2 (@Mist.Rule.log_pow C 2)) _
                               (Tropic.Lin.rzPlus _ _ _ q8 _ q10)
                             have q12 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) C
                             have q13 := @Iff.mp (1 ≤ C) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) C)) q12 (one_le h)
                             have q14 := Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) C false q13 (Tropic.Step.pos_one Mist.kit)
                             have q15 := Tropic.spot_intro Mist.kit ({ base := 13, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log C) (Tropic.fork Mist.kit 2 (fun h => q4)
                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)) fun h => Real.log (Tropic.Step.one Mist.kit))) }) 3 (Tropic.Op.sub Mist.kit (Real.log
                               (Tropic.Step.one Mist.kit)) (Real.log C)) 13 rfl rfl
                             have q16 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
                             have q17 := Tropic.spot_intro Mist.kit ({ base := 13, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log C) (Tropic.fork Mist.kit 2 (fun h => q4)
                               (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)) fun h => Real.log (Tropic.Step.one Mist.kit))) }) 4 (Real.log (Tropic.Step.one Mist.kit)) 13 rfl rfl
                             have q18 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q17 q16) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3)))
                               (Tropic.Lin.ofGood _ _ true q4 true _ _ q15 q14)
                             have q19 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q4 _ q11) _ q18
                             have q29 := fun (q1 : (¬C ≤ C ^ 2 :)) => have q22 := (fun (q20 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit C q2)) => have q21 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                               (Tropic.Op.sub Mist.kit C q2)) (Tropic.Op.leSub Mist.kit C q2) q20 :); (q1 q21 :) :); have q27 := (fun (q23 : Tropic.Good Mist.kit true true q2) => have q24 := (Tropic.Step.sign_zero _ _
                               (Tropic.Step.pow_even Mist.kit C q2 1 rfl) q23 :); have q25 := (@Iff.mp (Tropic.Good Mist.kit false false q2) (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q2 1 rfl) q24 :);
                               (Mist.Rule.bridge_pn C q2 false q22 (Tropic.Step.pow_even Mist.kit C q2 1 rfl) (Tropic.Step.of_zero Mist.kit C true q25) :) :);
                               (Tropic.Lin.finish Mist.kit ({ base := 13, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log q2) fun h => Real.log C) (Tropic.fork Mist.kit 2 (fun h => q4) (Tropic.fork Mist.kit 3
                                  (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)) fun h => Real.log (Tropic.Step.one Mist.kit))) }) true q4 true (Tropic.Pack.spot (Nat.pow 13 2))
                                  (@Tropic.spot_intro _ _ 2 _ 13 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 13 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot
                                  (Nat.pow 13 1)) 2))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 2)) (Tropic.Pack.spot (Nat.pow 13 0))) (Tropic.Pack.swap (Tropic.Pack.spot
                                  (Nat.pow 13 1))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 13 3)) (Tropic.Pack.spot (Nat.pow 13 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 4)))))) (Tropic.Pack.plus
                                  (Tropic.Pack.spot (Nat.pow 13 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 13 3))))) q19 0 (@Tropic.checked _ _ _ 13 rfl rfl) (Mist.Rule.bridge_s C q2 false q22 q27) :)
                             exact Classical.byContradiction q29)
  have h1 (h' : C ^ 2 = 1) : X.MetricInput w 1 := by
    simpa only [show C = 1 by (set_option backward.isDefEq.respectTransparency false in
                               let q2 : ℝ := Tropic.Op.sub Mist.kit (Real.log C) (Real.log (Tropic.Step.one Mist.kit))
                               have q3 := Tropic.Op.subRow Mist.kit (Real.log C) (Real.log (Tropic.Step.one Mist.kit))
                               let q4 : (Tropic.Basis Mist.kit) := { base := 15, env := Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => q2) fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 2 (fun h => Real.log C)
                                 (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)) fun h => Real.log (Tropic.Op.pow Mist.kit C 2))) }
                               have q5 := Tropic.spot_intro Mist.kit q4 1 (Real.log (Tropic.Step.one Mist.kit)) 15 rfl rfl
                               have q6 := Tropic.spot_intro Mist.kit q4 2 (Real.log C) 15 rfl rfl
                               have q7 := Tropic.Lin.radd _ _ _ _ (Tropic.spot_intro Mist.kit q4 0 q2 15 rfl rfl) _ _ q5 _ _ q6 q3
                               have q8 := Tropic.spot_intro Mist.kit q4 3 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)) 15 rfl rfl
                               have q9 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)
                               have q10 := Tropic.Lin.rzPlus _ _ _ q7 _ (Tropic.Lin.radd _ _ _ _ q8 _ _ q6 _ _ q5 q9)
                               have q11 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) C
                               have q12 := @Iff.mp (1 ≤ C) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) C)) q11 (one_le h)
                               have q13 := Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) C false q12 (Tropic.Step.pos_one Mist.kit)
                               have q14 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q10) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3))) (Tropic.Lin.ofGood _ _ true q2 true _ _ q8 q13)
                               let q16 : ℝ := Tropic.Op.sub Mist.kit C (Tropic.Step.one Mist.kit)
                               have q17 := Tropic.Op.eqSub Mist.kit C (Tropic.Step.one Mist.kit)
                               have q20 := Tropic.spot_intro Mist.kit q4 4 (Real.log (Tropic.Op.pow Mist.kit C 2)) 15 rfl rfl
                               have q21 := Tropic.Lin.rscale _ _ _ _ q20 _ _ q6 _ _ (Mist.Rule.log_pow C 2)
                               have q22 := Tropic.Lin.rzPlus _ _ _ q21 _ (@Tropic.Lin.rzNeg _ q4 _ (@Tropic.Lin.req _ q4 _ _ q20 _ _ q5 (@Mist.Rule.eq_log _ _ h')))
                               have q23 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzTimes _ q4 _ (@Tropic.Lin.rzNeg _ q4 _ q7) 2) _ q22
                               have q24 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
                               have q25 := Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q2 _ q23) (Tropic.Pack.spot (Nat.pow 15 1)) (Tropic.Lin.ofGood _ _ _ q2 _ _ _ q5 q24)
                               have q27 := fun (q19 : ¬Tropic.Good Mist.kit true true q2) => Tropic.Lin.finish Mist.kit q4 true q2 true (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.spot_intro Mist.kit q4 0 q2 15 rfl rfl) (Tropic.Pack.plus
                                 (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot
                                 (Nat.pow 15 2))))) 2) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 4)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 15 2)) 2))) (Tropic.Pack.swap
                                 (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 4)) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))))) (Tropic.Pack.spot (Nat.pow 15 1))) q25 1 (@Tropic.checked _ q4 _ 15 rfl rfl) q19
                               have q29 := fun (q18 : ¬Tropic.Good Mist.kit true true q16) => Mist.Rule.bridge_s _ _ false q18 (Tropic.Step.pos_one Mist.kit) (Classical.byContradiction q27)
                               have q35 := fun (q33 : Tropic.Good Mist.kit true true C) => have q34 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) C true q12 q33 :); (Tropic.Step.pos_one _ q34 :)
                               have q38 := fun (q1 : ¬C = 1) => have q32 := (fun (q15 : Tropic.Good Mist.kit true false q16) => have q30 := (Tropic.Step.sign_zero _ _ q15 (Classical.byContradiction q29) :); have q31 := (@Iff.mpr (C = 1)
                                 (Tropic.Good Mist.kit false false q16) q17 q30 :); (q1 q31 :) :); have q36 := (Mist.Rule.bridge_sr C (Tropic.Step.one Mist.kit) false q32 q35 :);
                                 (Tropic.Lin.finish Mist.kit q4 true q2 false (Tropic.Pack.spot (Nat.pow 15 0)) (@Tropic.spot_intro _ _ 0 _ 15 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus
                                    (Tropic.Pack.spot (Nat.pow 15 0)) (Tropic.Pack.spot (Nat.pow 15 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 2)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 15 3))
                                    (Tropic.Pack.spot (Nat.pow 15 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 1))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 15 3)))) q14 0 (@Tropic.checked _ q4 _ 15 rfl rfl) q36 :)
                               exact Classical.byContradiction q38)] using h
  exact ⟨wt, {
    one_le := h.one_le.trans hC
    pos := H.pos
    zero := H.zero
    upper x := (H.bound x).2.trans hC
    lower x := by (set_option backward.isDefEq.respectTransparency false in
                   let q2 : ℝ := Tropic.Op.inv Mist.kit (Tropic.Op.pow Mist.kit C 2)
                   let q3 : ℝ := Tropic.Op.mul Mist.kit (wt x) (PV.size X.toPV w x)
                   let q4 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q3)
                   have q5 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit C 2)) fun h => Real.log C)
                                                              (Tropic.fork Mist.kit 2 (fun h => Real.log q2) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                     (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)) (Tropic.fork Mist.kit 7 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 8 (fun h =>
                     Real.log (Tropic.Op.inv Mist.kit C)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit C)) (Real.log q3)))) }) 2 (Real.log q2) 23 rfl rfl
                   have q6 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit C 2)) fun h => Real.log C)
                                                              (Tropic.fork Mist.kit 2 (fun h => Real.log q2) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                     (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)) (Tropic.fork Mist.kit 7 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 8 (fun h =>
                     Real.log (Tropic.Op.inv Mist.kit C)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit C)) (Real.log q3)))) }) 0 (Real.log (Tropic.Op.pow Mist.kit C 2)) 23 rfl rfl
                   have q7 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit C 2)) fun h => Real.log C)
                                                              (Tropic.fork Mist.kit 2 (fun h => Real.log q2) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                     (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)) (Tropic.fork Mist.kit 7 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 8 (fun h =>
                     Real.log (Tropic.Op.inv Mist.kit C)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit C)) (Real.log q3)))) }) 3 (Tropic.Step.zero Mist.kit) 23 rfl rfl
                   have q8 := Tropic.Lin.radd _ _ _ _ q5 _ _ q6 _ _ q7 (Mist.Rule.log_inv (Tropic.Op.pow Mist.kit C 2))
                   have q9 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q3)
                   have q10 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 4 q4 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 5 _ 23 rfl rfl) _ _ q5 q9
                   have q11 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.rzNeg _ _ _ q8) _ (Tropic.Lin.rzNeg _ _ _ q10)
                   have q12 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rscale _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 23 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 23 rfl rfl) 1 2 (@Mist.Rule.log_pow C 2)) _ q11
                   have q13 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)
                   have q14 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit C 2)) fun h => Real.log C)
                                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q2) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                     (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)) (Tropic.fork Mist.kit 7 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 8 (fun h =>
                     Real.log (Tropic.Op.inv Mist.kit C)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit C)) (Real.log q3)))) }) 6 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)) 23 rfl rfl
                   have q15 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit C 2)) fun h => Real.log C)
                                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q2) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                     (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)) (Tropic.fork Mist.kit 7 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 8 (fun h =>
                     Real.log (Tropic.Op.inv Mist.kit C)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit C)) (Real.log q3)))) }) 1 (Real.log C) 23 rfl rfl
                   have q16 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit C 2)) fun h => Real.log C)
                                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q2) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                     (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)) (Tropic.fork Mist.kit 7 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 8 (fun h =>
                     Real.log (Tropic.Op.inv Mist.kit C)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit C)) (Real.log q3)))) }) 7 (Real.log (Tropic.Step.one Mist.kit)) 23 rfl rfl
                   have q17 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 8 _ 23 rfl rfl) _ _ q15 _ _ q7 (Mist.Rule.log_inv C)
                   have q18 := Tropic.Op.subRow Mist.kit (Real.log (Tropic.Op.inv Mist.kit C)) (Real.log q3)
                   have q19 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit C 2)) fun h => Real.log C)
                                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q2) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                     (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)) (Tropic.fork Mist.kit 7 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 8 (fun h =>
                     Real.log (Tropic.Op.inv Mist.kit C)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit C)) (Real.log q3)))) }) 9 (Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit C)) (Real.log q3)) 23 rfl rfl
                   have q20 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit C 2)) fun h => Real.log C)
                                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q2) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                     (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)) (Tropic.fork Mist.kit 7 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 8 (fun h =>
                     Real.log (Tropic.Op.inv Mist.kit C)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit C)) (Real.log q3)))) }) 5 (Real.log q3) 23 rfl rfl
                   have q21 := Tropic.spot_intro Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit C 2)) fun h => Real.log C)
                                                               (Tropic.fork Mist.kit 2 (fun h => Real.log q2) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5
                     (fun h => Real.log q3) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)) (Tropic.fork Mist.kit 7 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 8 (fun h =>
                     Real.log (Tropic.Op.inv Mist.kit C)) fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit C)) (Real.log q3)))) }) 8 (Real.log (Tropic.Op.inv Mist.kit C)) 23 rfl rfl
                   have q22 := Tropic.Lin.rzPlus _ _ _ q17 _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q21 q18)
                   have q23 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q14 _ _ q15 _ _ q16 q13) _ q22
                   have q24 := Tropic.Lin.ofZero _ _ true q4 _ (Tropic.Lin.rzPlus _ _ _ q12 _ q23)
                   have q25 := Tropic.Step.of_zero Mist.kit (Real.log (Tropic.Step.one Mist.kit)) false Real.log_one
                   have q26 := Tropic.Lin.plus _ _ _ _ _ q24 (Tropic.Pack.spot (Nat.pow 23 7)) (Tropic.Lin.ofGood _ _ _ q4 _ _ _ q16 q25)
                   have q27 := Tropic.Op.leSub Mist.kit (Tropic.Step.one Mist.kit) C
                   have q28 := @Iff.mp (1 ≤ C) (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Step.one Mist.kit) C)) q27 (one_le h)
                   have q29 := Mist.Rule.bridge_lr (Tropic.Step.one Mist.kit) C false q28 (Tropic.Step.pos_one Mist.kit)
                   have q31 := Tropic.Step.inv_good Mist.kit C (Tropic.Op.inv Mist.kit C) rfl true true
                   have q33 := fun (q30 : Tropic.Good Mist.kit true true (Tropic.Op.inv Mist.kit C)) => have q32 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) C true q28 (Iff.mp q31 q30) :); (Tropic.Step.pos_one _ q32 :)
                   have q34 := Tropic.Op.leSub Mist.kit (Tropic.Op.inv Mist.kit C) q3
                   have q35 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit (Tropic.Op.inv Mist.kit C) q3)) q34 (@And.left _ _ (@DupWeight.bound X w C wt H x))
                   have q36 := Mist.Rule.bridge_lr (Tropic.Op.inv Mist.kit C) q3 false q35 q33
                   have q37 := Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Lin.ofGood _ _ true q4 true _ _ q14 q29) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))
                     (Tropic.Lin.ofGood _ _ true q4 true _ _ q19 q36)
                   have q44 := fun (q41 : Tropic.Good Mist.kit true true q3) => have q42 := (Mist.Rule.bridge_nn (Tropic.Op.inv Mist.kit C) q3 true q35 q41 :); have q43 := (Mist.Rule.bridge_nn (Tropic.Step.one Mist.kit) C true q28
                     (Iff.mp q31 q42) :); (Tropic.Step.pos_one _ q43 :)
                   have q46 := fun (q1 : (¬(C ^ 2)⁻¹ ≤ wt x * PV.size X.toPV w x :)) => have q40 := (fun (q38 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q3)) => have q39 := (@Iff.mpr _ (Tropic.Good Mist.kit true true
                     (Tropic.Op.sub Mist.kit q2 q3)) (Tropic.Op.leSub Mist.kit q2 q3) q38 :); (q1 q39 :) :);
                     (Tropic.Lin.finish Mist.kit ({ base := 23, env := Tropic.fork Mist.kit 4 (Tropic.fork Mist.kit 1 (Tropic.fork Mist.kit 0 (fun h => Real.log (Tropic.Op.pow Mist.kit C 2)) fun h => Real.log C) (Tropic.fork Mist.kit 2
                                                      (fun h => Real.log q2) (Tropic.fork Mist.kit 3 (fun h => Tropic.Step.zero Mist.kit) fun h => q4))) (Tropic.fork Mist.kit 6 (Tropic.fork Mist.kit 5 (fun h => Real.log q3) fun h =>
                        Tropic.Op.sub Mist.kit (Real.log (Tropic.Step.one Mist.kit)) (Real.log C)) (Tropic.fork Mist.kit 7 (fun h => Real.log (Tropic.Step.one Mist.kit)) (Tropic.fork Mist.kit 8 (fun h => Real.log (Tropic.Op.inv Mist.kit C))
                        fun h => Tropic.Op.sub Mist.kit (Real.log (Tropic.Op.inv Mist.kit C)) (Real.log q3)))) }) true q4 true (Tropic.Pack.spot (Nat.pow 23 4)) (@Tropic.spot_intro _ _ 4 _ 23 rfl rfl) (Tropic.Pack.plus (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 0)) 1) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.spot (Nat.pow 23 1)) 2))) (Tropic.Pack.plus
                        (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 2)) (Tropic.Pack.spot (Nat.pow 23 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3))))) (Tropic.Pack.swap (Tropic.Pack.plus
                        (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 4)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 2))))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                        (Nat.pow 23 6)) (Tropic.Pack.spot (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 7)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 8)) (Tropic.Pack.spot
                        (Nat.pow 23 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 3)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 23 9)) (Tropic.Pack.spot (Nat.pow 23 5))) (Tropic.Pack.swap (Tropic.Pack.spot
                        (Nat.pow 23 8))))))) (Tropic.Pack.spot (Nat.pow 23 7))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 6))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 23 9)))))
                        (Tropic.Lin.plus _ _ _ _ _ q26 _ q37) 0 (@Tropic.checked _ _ _ 23 rfl rfl) (Mist.Rule.bridge_s q2 q3 false q40 q44) :)
                   exact Classical.byContradiction q46)
    normer := H.normer h
    para := H.para h
    const := fun _ _ => H.const h
    dup i d := (h.dup i d).trans hC
    addPoly i j d := (h.addPoly i j d).trans hC
    add x y a b := by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := PV.chord X.toPV w (x + y) (a + b)
                       let q3 : ℝ := Tropic.Op.pow Mist.kit C 2
                       let q4 : ℝ := Tropic.Op.sup Mist.kit (PV.chord X.toPV w x a) (PV.chord X.toPV w y b)
                       let q5 := Real.log q4
                       let q6 : ℝ := Tropic.Op.mul Mist.kit q3 q4
                       let q7 := Real.log q6
                       let q8 : ℝ := Tropic.Op.sub Mist.kit (Real.log q2) q7
                       let q9 : ℝ := Tropic.Op.mul Mist.kit C q4
                       have q10 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => q5) fun h =>
                                                                   Tropic.Op.add Mist.kit (Real.log q3) q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q5) q7) (Tropic.fork Mist.kit 4
                                                                   (fun h => q7) fun h => q8))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log C) fun h =>
                         Tropic.Op.add Mist.kit (Real.log C) q5)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) q5) (Real.log q9)) fun h => Real.log q9)
                         (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log q3)))) }) 3 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                         (Real.log q3) q5) q7) 27 rfl rfl
                       have q11 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => q5) fun h =>
                                                                   Tropic.Op.add Mist.kit (Real.log q3) q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q5) q7) (Tropic.fork Mist.kit 4
                                                                   (fun h => q7) fun h => q8))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log C) fun h =>
                         Tropic.Op.add Mist.kit (Real.log C) q5)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) q5) (Real.log q9)) fun h => Real.log q9)
                         (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log q3)))) }) 4 q7 27 rfl rfl
                       have q12 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => q5) fun h =>
                                                                   Tropic.Op.add Mist.kit (Real.log q3) q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q5) q7) (Tropic.fork Mist.kit 4
                                                                   (fun h => q7) fun h => q8))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log C) fun h =>
                         Tropic.Op.add Mist.kit (Real.log C) q5)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) q5) (Real.log q9)) fun h => Real.log q9)
                         (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log q3)))) }) 2 (Tropic.Op.add Mist.kit (Real.log q3) q5) 27 rfl rfl
                       have q13 := Tropic.Op.subRow Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q5) q7
                       have q14 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => q5) fun h =>
                                                                   Tropic.Op.add Mist.kit (Real.log q3) q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q5) q7) (Tropic.fork Mist.kit 4
                                                                   (fun h => q7) fun h => q8))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log C) fun h =>
                         Tropic.Op.add Mist.kit (Real.log C) q5)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) q5) (Real.log q9)) fun h => Real.log q9)
                         (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log q3)))) }) 5 q8 27 rfl rfl
                       have q15 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => q5) fun h =>
                                                                   Tropic.Op.add Mist.kit (Real.log q3) q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q5) q7) (Tropic.fork Mist.kit 4
                                                                   (fun h => q7) fun h => q8))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log C) fun h =>
                         Tropic.Op.add Mist.kit (Real.log C) q5)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) q5) (Real.log q9)) fun h => Real.log q9)
                         (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log q3)))) }) 6 (Real.log q2) 27 rfl rfl
                       have q16 := Tropic.Lin.radd _ _ _ _ q14 _ _ q11 _ _ q15 (Tropic.Op.subRow Mist.kit (Real.log q2) q7)
                       have q17 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q10 _ _ q11 _ _ q12 q13) _ (Tropic.Lin.rzNeg _ _ _ q16)
                       have q18 := Tropic.Lin.rzPlus _ _ _ (@Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 1 _ 27 rfl rfl) _ _
                         (@Tropic.spot_intro _ _ 2 _ 27 rfl rfl) rfl)) _ q17
                       have q19 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => q5) fun h =>
                                                                   Tropic.Op.add Mist.kit (Real.log q3) q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q5) q7) (Tropic.fork Mist.kit 4
                                                                   (fun h => q7) fun h => q8))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log C) fun h =>
                         Tropic.Op.add Mist.kit (Real.log C) q5)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) q5) (Real.log q9)) fun h => Real.log q9)
                         (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log q3)))) }) 7 (Real.log C) 27 rfl rfl
                       have q20 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => q5) fun h =>
                                                                   Tropic.Op.add Mist.kit (Real.log q3) q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q5) q7) (Tropic.fork Mist.kit 4
                                                                   (fun h => q7) fun h => q8))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log C) fun h =>
                         Tropic.Op.add Mist.kit (Real.log C) q5)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) q5) (Real.log q9)) fun h => Real.log q9)
                         (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log q3)))) }) 1 q5 27 rfl rfl
                       have q21 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => q5) fun h =>
                                                                   Tropic.Op.add Mist.kit (Real.log q3) q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q5) q7) (Tropic.fork Mist.kit 4
                                                                   (fun h => q7) fun h => q8))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log C) fun h =>
                         Tropic.Op.add Mist.kit (Real.log C) q5)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) q5) (Real.log q9)) fun h => Real.log q9)
                         (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log q3)))) }) 8 (Tropic.Op.add Mist.kit (Real.log C) q5) 27 rfl rfl
                       have q22 := @Eq.refl ℝ (Tropic.Op.add Mist.kit (Real.log C) q5)
                       have q23 := Tropic.Lin.rzNeg _ _ _ (@Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 9 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 10 _ 27 rfl rfl) _ _ q21 (@Tropic.Op.subRow _ _ _))
                       have q24 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q19 _ _ q20 _ _ q21 q22) _ q23
                       have q25 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => q5) fun h =>
                                                                   Tropic.Op.add Mist.kit (Real.log q3) q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q5) q7) (Tropic.fork Mist.kit 4
                                                                   (fun h => q7) fun h => q8))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log C) fun h =>
                         Tropic.Op.add Mist.kit (Real.log C) q5)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) q5) (Real.log q9)) fun h => Real.log q9)
                         (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log q3)))) }) 11 (Tropic.Op.sub Mist.kit (Real.log q2)
                         (Real.log q9)) 27 rfl rfl
                       have q26 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => q5) fun h =>
                                                                   Tropic.Op.add Mist.kit (Real.log q3) q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q5) q7) (Tropic.fork Mist.kit 4
                                                                   (fun h => q7) fun h => q8))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log C) fun h =>
                         Tropic.Op.add Mist.kit (Real.log C) q5)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) q5) (Real.log q9)) fun h => Real.log q9)
                         (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log q3)))) }) 10 (Real.log q9) 27 rfl rfl
                       have q27 := Tropic.Op.subRow Mist.kit (Real.log q2) (Real.log q9)
                       have q28 := Tropic.Op.subRow Mist.kit (Real.log C) (Real.log q3)
                       have q29 := Tropic.Lin.radd _ _ _ _ (@Tropic.spot_intro _ _ 12 _ 27 rfl rfl) _ _ (@Tropic.spot_intro _ _ 0 _ 27 rfl rfl) _ _ q19 q28
                       have q30 := Tropic.Lin.rzPlus _ _ _ (Tropic.Lin.radd _ _ _ _ q25 _ _ q26 _ _ q15 q27) _ q29
                       have q31 := Tropic.Lin.rzPlus _ _ _ q18 _ (Tropic.Lin.rzPlus _ _ _ q24 _ q30)
                       have q36 := Tropic.Op.maxY Mist.kit (PV.chord X.toPV w x a) (PV.chord X.toPV w y b)
                       have q37 := Mist.Rule.bridge_nn q4 (PV.chord X.toPV w y b) false q36 (PV.chord_nonneg X.toPV w y b)
                       have q38 := Tropic.Step.prod_sign _ _ _ _ rfl false false (Tropic.Step.pow_even Mist.kit C q3 1 rfl) q37
                       have q39 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit C q3)) (Tropic.Op.leSub Mist.kit C q3) hC
                       have q42 := @Iff.mp _ (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q9)) (Tropic.Op.leSub Mist.kit q2 q9) (add h x y a b)
                       have q64 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => q5) fun h =>
                                                                   Tropic.Op.add Mist.kit (Real.log q3) q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q5) q7) (Tropic.fork Mist.kit 4
                                                                   (fun h => q7) fun h => q8))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log C) fun h =>
                         Tropic.Op.add Mist.kit (Real.log C) q5)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) q5) (Real.log q9)) fun h => Real.log q9)
                         (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log q3)))) }) 9 (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit
                         (Real.log C) q5) (Real.log q9)) 27 rfl rfl
                       have q69 := Tropic.spot_intro Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => q5) fun h =>
                                                                   Tropic.Op.add Mist.kit (Real.log q3) q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q5) q7) (Tropic.fork Mist.kit 4
                                                                   (fun h => q7) fun h => q8))) (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log C) fun h =>
                         Tropic.Op.add Mist.kit (Real.log C) q5)) (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) q5) (Real.log q9)) fun h => Real.log q9)
                         (Tropic.fork Mist.kit 11 (fun h => Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log q3)))) }) 12 (Tropic.Op.sub Mist.kit (Real.log C)
                         (Real.log q3)) 27 rfl rfl
                       have q78 := fun (q1 : (¬q2 ≤ C ^ 2 * max (PV.chord X.toPV w x a) (PV.chord X.toPV w y b) :)) => have q35 := (fun (q33 : Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) => have q34 := (@Iff.mpr _
                         (Tropic.Good Mist.kit true true (Tropic.Op.sub Mist.kit q2 q6)) (Tropic.Op.leSub Mist.kit q2 q6) q33 :); (q1 q34 :) :); have q44 := (fun (q32 : Tropic.Good Mist.kit false false q3) =>
                         have q40 := (Mist.Rule.bridge_nn C q3 true q39 (Tropic.Step.of_zero Mist.kit q3 true q32) :); have q41 := (Tropic.Step.prod_sign Mist.kit C q4 q9 rfl true false q40 q37 :); (Mist.Rule.bridge_pn q2 q6 false q35 q38
                         (Mist.Rule.bridge_nn q2 q9 true q42 q41) :) :); have q49 := (fun (q46 : ¬Tropic.Good Mist.kit true false C) => have q47 := (Tropic.Step.prod_sign Mist.kit C q4 q9 rfl true false
                         (Tropic.Step.sign_cover _ _ q46) q37 :); (Mist.Rule.bridge_pn q2 q6 false q35 q38 (Mist.Rule.bridge_nn q2 q9 true q42 q47) :) :); have q52 := (fun (q45 : Tropic.Good Mist.kit false false q4) =>
                         have q50 := (Tropic.Step.prod_sign _ _ _ q9 rfl _ _ (Classical.byContradiction q49) (Tropic.Step.of_zero Mist.kit q4 true q45) :); (Mist.Rule.bridge_pn q2 q6 false q35 q38
                         (Mist.Rule.bridge_nn q2 q9 true q42 q50) :) :); have q53 := (Tropic.Step.prod_nz Mist.kit q3 q4 q6 (@Eq.refl ℝ q6) q44 q52 :); have q54 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit
                         (Tropic.Op.add Mist.kit (Real.log q3) q5) q7) true (Mist.Rule.log_mul _ _ _ rfl q53) :); have q55 := (Tropic.Lin.plus _ _ _ _ _ (Tropic.Lin.ofZero _ _ true q8 _ q31) (Tropic.Pack.swap (Tropic.Pack.spot
                         (Nat.pow 27 3))) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q10 q54) :); have q61 := (fun (q56 : Tropic.Good Mist.kit false false C) => have q57 := (@Iff.mpr (Tropic.Good Mist.kit false false q3)
                         (Tropic.Good Mist.kit false false C) (Tropic.Step.pow_zero_link Mist.kit C q3 1 rfl) q56 :); have q58 := (Mist.Rule.bridge_nn C q3 true q39 (Tropic.Step.of_zero Mist.kit q3 true q57) :);
                         have q59 := (Tropic.Step.prod_sign Mist.kit C q4 q9 rfl true false q58 q37 :); (Mist.Rule.bridge_pn q2 q6 false q35 q38 (Mist.Rule.bridge_nn q2 q9 true q42 q59) :) :); have q62 := (Mist.Rule.log_mul _ _ _ rfl
                         (Tropic.Step.prod_nz Mist.kit C q4 q9 rfl q61 q52) :); have q63 := (Tropic.Step.of_zero Mist.kit (Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) q5) (Real.log q9)) false q62 :); have q68 := (fun
                         (q65 : Tropic.Good Mist.kit true true C) => have q66 := (Tropic.Step.prod_sign Mist.kit C q4 q9 (@Eq.refl ℝ q9) true false q65 q37 :); (Mist.Rule.bridge_pn q2 q6 false q35 q38
                         (Mist.Rule.bridge_nn q2 q9 true q42 q66) :) :); have q70 := (Tropic.Lin.ofGood _ _ true q8 true _ _ q69 (Mist.Rule.bridge_lr C q3 false q39 q68) :); have q71 := (Mist.Rule.bridge_lr q2 q9 false q42
                         (Mist.Rule.bridge_pn q2 q6 false q35 q38) :); have q72 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Lin.ofGood _ _ true q8 true _ _ q25 q71) (Tropic.Pack.swap
                         (Tropic.Pack.spot (Nat.pow 27 12))) q70 :); have q73 := (Tropic.Lin.plus _ _ _ _ (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Lin.ofGood _ _ _ q8 _ _ _ q64 q63) _ q72 :); have q76 := (fun
                         (q74 : Tropic.Good Mist.kit true true q6) => Tropic.Step.prod_nz Mist.kit q3 q4 q6 (@Eq.refl ℝ q6) q44 q52 (Tropic.Step.sign_zero _ _ q38 q74) :);
                         (Tropic.Lin.finish Mist.kit ({ base := 27, env := Tropic.fork Mist.kit 5 (Tropic.fork Mist.kit 2 (Tropic.fork Mist.kit 0 (fun h => Real.log q3) (Tropic.fork Mist.kit 1 (fun h => q5) fun h => Tropic.Op.add Mist.kit
                                                          (Real.log q3) q5)) (Tropic.fork Mist.kit 3 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log q3) q5) q7) (Tropic.fork Mist.kit 4 (fun h => q7) fun h => q8)))
                                                          (Tropic.fork Mist.kit 8 (Tropic.fork Mist.kit 6 (fun h => Real.log q2) (Tropic.fork Mist.kit 7 (fun h => Real.log C) fun h => Tropic.Op.add Mist.kit (Real.log C) q5))
                            (Tropic.fork Mist.kit 10 (Tropic.fork Mist.kit 9 (fun h => Tropic.Op.sub Mist.kit (Tropic.Op.add Mist.kit (Real.log C) q5) (Real.log q9)) fun h => Real.log q9) (Tropic.fork Mist.kit 11 (fun h =>
                            Tropic.Op.sub Mist.kit (Real.log q2) (Real.log q9)) fun h => Tropic.Op.sub Mist.kit (Real.log C) (Real.log q3)))) }) true q8 true (Tropic.Pack.spot (Nat.pow 27 5)) (@Tropic.spot_intro _ _ 5 _ 27 rfl rfl)
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 0)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap
                            (Tropic.Pack.spot (Nat.pow 27 2))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 3)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot
                            (Nat.pow 27 2)))) (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 5)) (Tropic.Pack.spot (Nat.pow 27 4))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))))))
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 7)) (Tropic.Pack.spot (Nat.pow 27 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))) (Tropic.Pack.swap
                            (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 9)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 8)))))) (Tropic.Pack.plus (Tropic.Pack.plus
                            (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow 27 11)) (Tropic.Pack.spot (Nat.pow 27 10))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 6)))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 27 12)) (Tropic.Pack.spot (Nat.pow 27 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 7))))))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 3)))) (Tropic.Pack.plus (Tropic.Pack.spot
                            (Nat.pow 27 9)) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 11))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow 27 12)))))) (Tropic.Lin.plus _ _ _ _ _ q55 _ q73) 0
                            (@Tropic.checked _ _ _ 27 rfl rfl) (Mist.Rule.bridge_s q2 q6 false q35 q76) :)
                       exact Classical.byContradiction q78)
    nsmul := fun h' n hn _ => (h1 h').chord_nsmul_zero n hn
    surj := fun h' => (h1 h').surj
  }⟩

end AV.MetricInput

public instance metricKit : MetricKit where
  exists_laws X _ _ := by
    obtain ⟨c,h⟩ := X.exists_metricInput
    exact ⟨c ^ 2, fun w => (h w).finish⟩

end SAV
