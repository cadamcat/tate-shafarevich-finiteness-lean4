-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Assembly.Threshold
public import Mathlib.Algebra.Order.BigOperators.Expect

/- Modified from ShaFiniteness.Assembly.Discrepancy; see also credits in ShaFiniteness. -/

/-!
# Averaged cut discrepancy
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR MeasureTheory Finset
open scoped BigOperators

private lemma youngV {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    a * b ≤ a ^ 2 / r + r * b ^ 2 := by
  rw [← sub_le_iff_le_add, le_div_iff₀ hr]
  linarith only [sq_nonneg (a - r*b/2), sq_nonneg (r*b)]

lemma discrepancyV {ι : Type*} {e : Finset ι} (he : e.Nonempty)
    {u : ParamV} {s : ℝ} (hs : 0 < s) (I : Set ℝ)
    {X : ι → Type*} [∀ i, Flags (X i)] [∀ i, CutTheory (X i)]
    (bound : ∀ i, rate (X i) ≤ s * u.P)
    {x y : (i : ι) → X i}
    (h : (𝔼 i ∈ e, dist (x i) (y i) ^ 2) ≤ s * u.P / u.L ^ (0.01 : ℝ)) :
    SmallIntegral I (fun t => ∑ i ∈ e, dist (cut (x i) t) (cut (y i) t))
      (e.card * (s * u.P / (u.Y : ℝ) ^ 20)) := by
  have j := integrable_finsetSum e (fun i _ => integrable_dist_cut (x i) (y i))
  refine ⟨j.integrableOn, (setIntegral_le_integral j (.of_forall fun _ =>
    Finset.sum_nonneg fun _ _ => dist_nonneg)).trans ?_⟩
  rw [integral_finsetSum _ (fun i _ => integrable_dist_cut ..)]
  have hr : 0 < (u.Y : ℝ) ^ 21 := by (set_option backward.isDefEq.respectTransparency false in
                                      let q2 : ℝ := Nat.cast u.Y
                                      have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
                                      have q4 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
                                        (@HeckeWeil.Money.NormLemma.qp_nat 9) (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
                                        (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
                                      have q5 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q4
                                      have q6 := HeckeWeil.Money.NormLemma.tr _ _ _ q5 (@HeckeWeil.Money.NormLemma.ti1' _)
                                      have q7 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q6
                                      have q8 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q7) (HeckeWeil.Money.NormLemma.rr q2)
                                      have q9 := HeckeWeil.Money.Translate.yes _ _ q8 (ParamV.y_big u)
                                      have q10 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q9
                                      have q15 := fun (q11 : (q2 ^ 21 ≤ 0 :)) => have q14 := (fun (q12 : 0 < q2) => have q13 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.oddSame q2 10) q12 :);
                                        (HeckeWeil.Money.absurdLt _ _ q13 q11 :) :); (HeckeWeil.Money.refuteLt _ _ q14 :)
                                      have q16 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q2) (HeckeWeil.Money.NormLemma.qp_nat 20)
                                      have q17 := HeckeWeil.Money.NormLemma.tr _ _ _ q16 (HeckeWeil.Money.NormLemma.rpnat q2 20)
                                      have q18 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q2 21) q17
                                      have q19 := HeckeWeil.Money.Translate.r_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) q18
                                      have q22 := fun (q1 : (¬0 < q2 ^ 21 :)) => have q20 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q19 q1) :);
                                        (HeckeWeil.Money.badPair _ _ q10 (HeckeWeil.Money.protectCut _ q15 q20) :)
                                      exact Classical.byContradiction q22)
  apply le_trans (b := ∑ i ∈ e,
    (s * u.P / (u.Y : ℝ) ^ 21 + (u.Y : ℝ) ^ 21 * dist (x i) (y i) ^ 2))
  · refine sum_le_sum fun i _ => ?_
    rw [integral_dist_cut]
    refine (d1_le ..).trans ((youngV hr ..).trans ?_)
    rw [Real.sq_sqrt rate_nonneg]
    gcongr
    exact bound i
  · rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have : 0 < (e.card : ℝ) := by exact_mod_cast he.card_pos
    rw [expect_eq_sum_div_card, div_le_iff₀ this] at h
    (set_option backward.isDefEq.respectTransparency false in
     rename_i qi1 _
     let q2 := s * ParamV.P u
     let q3 : ℝ := Nat.cast u.Y
     let q4 := q3 ^ 21
     let q5 := ∑ i ∈ e, dist (x i) (y i) ^ 2
     let q6 := q3 ^ 20
     let q7 := Real.log q6
     let q8 := Real.log q3
     have q9 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000000000000 q8) _ (HeckeWeil.Money.payLeaf 0 4096000000 q7)
     have q10 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log 1)) _ q9
     have q11 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q10
     let q12 := q6⁻¹
     let q13 := Real.log q12
     let q14 := HeckeWeil.Money.scale 4096000000 q13
     let q15 := ParamV.P u * (s * Nat.cast #e)
     let q16 := Real.log q15
     let q17 := HeckeWeil.Money.scale 4096000000 q16
     let q18 := q12 * q15
     let q19 := Real.log q18
     let q20 := q17 + HeckeWeil.Money.scale 4096000000 q19
     let q21 := q14 + q20
     let q22 := q3 ^ 21
     let q23 := Real.log q22
     let q24 := HeckeWeil.Money.scale 4096000000 q23
     let q25 := q5 * q22
     let q26 := Real.log q25
     let q27 := Real.log q5
     let q28 := HeckeWeil.Money.scale 4096000000 q27
     let q29 := HeckeWeil.Money.scale 4096000000 q26 + q28
     let q30 := q21 + (q24 + q29)
     let q31 := Real.log (Nat.cast (Param.r u.base))
     let q32 := HeckeWeil.Money.scale 40960000 (Real.log q31)
     let q33 := HeckeWeil.Money.NormLemma.qp 99 0 * q31
     let q34 := HeckeWeil.Money.scale 40960000 (Real.log q33)
     let q35 := q34 + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     let q36 := q32 + q35
     let q37 := q33 ^ HeckeWeil.Money.NormLemma.qp 0 99
     let q38 := Real.log q37
     let q39 := HeckeWeil.Money.scale 4096000000 q38
     let q40 := q37⁻¹
     let q41 := Real.log q40
     let q42 := HeckeWeil.Money.scale 4096000000 q41
     let q43 := Real.log (q40 * q15)
     let q44 := HeckeWeil.Money.scale 4096000000 q43
     let q45 : ℝ := Nat.cast u.base.t
     let q46 := Real.log (q45 ^ HeckeWeil.Money.NormLemma.qp 0 99999999)
     let q47 := HeckeWeil.Money.scale 4096000000000000 q46
     let q48 := Real.log q45
     let q49 := HeckeWeil.Money.scale 40960000 q48 + HeckeWeil.Money.scale 4095832064000000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let q50 := q47 + q49
     let q51 := Real.log (HeckeWeil.Money.NormLemma.qp 1 0) * q45
     let q52 := Real.log q51
     let q53 := HeckeWeil.Money.scale 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 40960000 q52
     let q54 := q53 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
     let q55 := q50 + q54
     let q56 := q36 + (q39 + (q42 + q44)) + q55
     have q57 := HeckeWeil.Money.payLeft _ _ _ q56 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q11)
     have q58 := HeckeWeil.Money.payLeaf 4096000000000000 81920000000 q8
     let q59 := HeckeWeil.Money.scale 0 q7
     have q60 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q59 _ q58)
     have q61 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q60
     have q62 := HeckeWeil.Money.payLeft _ _ _ q56 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q61)
     have q63 := HeckeWeil.Money.payScale 4096000000 20
       (HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 81920000 (Real.log 1) + (q59 + HeckeWeil.Money.scale 4096000000000000 q8)) + q30 + q56)
       (HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 81920000 (Real.log 1) + (q59 + HeckeWeil.Money.scale 4096081920000000 q8)) + q30 + q56) q8 q62
     have q64 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q3 20)
     have q65 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096081920000000 q8) _ (HeckeWeil.Money.payLeaf 0 4096000000 q7)
     have q66 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log 1)) _ q65
     have q67 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q66
     have q68 := HeckeWeil.Money.payLeft _ _ _ q56 _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q67)
     let q69 := HeckeWeil.Money.scale 4096000000 q7
     let q70 := HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 81920000 (Real.log 1) + (q69 + HeckeWeil.Money.scale 4096081920000000 q8))
     have q71 := HeckeWeil.Money.payLeft _ _ _ (q24 + q29) _ (@HeckeWeil.Money.payLeft 4096000000 q14 _ q20 q13 (@HeckeWeil.Money.payLeaf 4096000000 4096000000 q13))
     have q72 := HeckeWeil.Money.payLeft _ _ _ q56 _ (HeckeWeil.Money.payRight _ _ _ q70 _ q71)
     have q73 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q68) q72 (HeckeWeil.Money.flipEq _ _ (Real.log_inv q6))
     have q74 := HeckeWeil.Money.payLeft _ _ _ q29 _ (HeckeWeil.Money.payLeaf 0 4096000000 q23)
     have q75 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000000 q13 + q20) _ q74
     have q76 := HeckeWeil.Money.payLeft _ _ _ q56 _ (HeckeWeil.Money.payRight _ _ _ q70 _ q75)
     have q77 := HeckeWeil.Money.payLeaf 4096081920000000 86016000000 q8
     have q78 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q69 _ q77)
     have q79 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q78
     let q80 := HeckeWeil.Money.scale 0 q23 + q29
     let q81 := HeckeWeil.Money.scale 8192000000 q13 + q20 + q80
     have q82 := HeckeWeil.Money.payLeft _ _ _ q56 _ (HeckeWeil.Money.payLeft _ _ _ q81 _ q79)
     let q83 := q69 + HeckeWeil.Money.scale 4096167936000000 q8
     let q84 := HeckeWeil.Money.scale 81920000 (Real.log 1) + q83
     let q85 := HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q84 + q81
     have q86 := HeckeWeil.Money.payScale 4096000000 21 (q70 + q81 + q56) (q85 + q56) q8 q82
     have q87 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q3 21)
     have q88 := HeckeWeil.Money.stepLL _ _ _ q73 (HeckeWeil.Money.payLe _ _ _ _ _ _ q76 q86 q87)
     have q89 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q57 q63 q64) q88
     have q90 := HeckeWeil.Money.payRight _ _ _ q36 _ (@HeckeWeil.Money.payRight 4096000000 _ _ q39 q41 (@HeckeWeil.Money.payLeft 4096000000 _ q42 q44 q41 (@HeckeWeil.Money.payLeaf 0 4096000000 q41)))
     have q91 := HeckeWeil.Money.payRight _ _ _ q85 _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q90)
     let q92 := HeckeWeil.Money.scale 0 q41 + q44
     have q93 := HeckeWeil.Money.payLeft _ _ _ q92 _ (HeckeWeil.Money.payLeaf 0 4096000000 q38)
     have q94 := HeckeWeil.Money.payLeft _ _ _ q55 _ (HeckeWeil.Money.payRight _ _ _ q36 _ q93)
     have q95 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q85 _ q94)
     have q96 := HeckeWeil.Money.payLe _ _ _ _ _ _ q91 q95 (@HeckeWeil.Money.weakenEq q41 _ (@Real.log_inv q37))
     have q97 := HeckeWeil.Money.payLeaf 283882120355839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 40958320640000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q98 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q97
     have q99 := HeckeWeil.Money.payLeft _ _ _ q81 _ (HeckeWeil.Money.payLeft _ _ _ q84 _ q98)
     let q100 := HeckeWeil.Money.scale 0 q38 + q92
     let q101 := q36 + q100
     let q102 := q101 + q55
     let q103 := HeckeWeil.Money.scale 283882120355839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q84 + q81
     let q104 := q103 + q102
     have q105 := HeckeWeil.Money.payScale 4095832064000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q104 (q85 + q102) 1 (HeckeWeil.Money.payLeft _ _ _ q102 _ q99)
     have q106 := HeckeWeil.Money.payLeaf 4095832064000000 4095832064000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q107 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0))) _ q106
     have q108 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 283882120355839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1) _ q107
     have q109 := HeckeWeil.Money.payLeft _ _ _ q81 _ (HeckeWeil.Money.payLeft _ _ _ q84 _ q108)
     have q110 := HeckeWeil.Money.payScale 4095832064000000 1 q104
       (HeckeWeil.Money.scale 283882120355839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 8191664128000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q84 + q81 + q102) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (HeckeWeil.Money.payLeft _ _ _ q102 _ q109)
     have q111 := HeckeWeil.Money.payLe _ _ _ _ _ _ q105 q110 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have q112 := HeckeWeil.Money.payLeft _ _ _ q54 _ (@HeckeWeil.Money.payRight 4095832064000000 q49 _ q47 _ (@HeckeWeil.Money.payRight 4095832064000000 _ _ _ _ (@HeckeWeil.Money.payLeaf 4095832064000000 4095832064000000 _)))
     have q113 := HeckeWeil.Money.payRight _ _ _ q103 _ (HeckeWeil.Money.payRight _ _ _ q101 _ q112)
     have q114 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q102 _ q109) q113 (@HeckeWeil.Money.flipEq _ _ (@Real.log_exp _))
     have q115 := HeckeWeil.Money.stepLL _ _ _ q96 (HeckeWeil.Money.stepLL _ _ _ q111 q114)
     have q116 := HeckeWeil.Money.payLeaf 81920000 81920000 (Real.log 1)
     have q117 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 283882120355839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q83 _ q116)
     let q118 := HeckeWeil.Money.scale 40960000 q48 + HeckeWeil.Money.scale 8191664128000000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let q119 := q47 + q118
     have q120 := HeckeWeil.Money.payLeft _ _ _ (q101 + (q119 + q54)) _ (HeckeWeil.Money.payLeft _ _ _ q81 _ q117)
     have q121 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 81920000 _) q120 (HeckeWeil.Money.flipEq _ _ Real.log_one)
     have q122 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))
     have q123 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q122
     have q124 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payRight _ _ _ q53 _ q123)
     let q125 := HeckeWeil.Money.scale 283882120355839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 163840000 (Real.log 1) + q83) + q81
     have q126 := HeckeWeil.Money.payRight _ _ _ q125 _ (HeckeWeil.Money.payRight _ _ _ q101 _ q124)
     let q127 := q119 + (q53 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     have q128 := HeckeWeil.Money.payScale 40960000 1 (q125 + (q101 + q127)) (q125 + (q101 + (q119 + (q53 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 0 (Real.log
       (HeckeWeil.Money.NormLemma.qp 3 0))))))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q126
     have q129 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))
     have q130 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q129
     have q131 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payRight _ _ _ q53 _ q130)
     have q132 := HeckeWeil.Money.payRight _ _ _ q125 _ (HeckeWeil.Money.payRight _ _ _ q101 _ q131)
     have q133 := HeckeWeil.Money.payLeft _ _ _ q100 _ (@HeckeWeil.Money.payRight 40960000 q35 _ q32 _ (@HeckeWeil.Money.payRight 40960000 _ _ q34 _ (@HeckeWeil.Money.payLeaf 40960000 40960000 _)))
     have q134 := HeckeWeil.Money.payRight _ _ _ q125 _ (HeckeWeil.Money.payLeft _ _ _ q127 _ q133)
     have q135 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q128 q132) q134 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl))
     let q136 := HeckeWeil.Money.scale 122880000 (Real.log 1) + q83
     have q137 := HeckeWeil.Money.payLeaf 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929159720000 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q138 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095832064000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q137
     have q139 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 283882120355839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1) _ q138
     have q140 := HeckeWeil.Money.payLeft _ _ _ q81 _ (HeckeWeil.Money.payLeft _ _ _ q136 _ q139)
     let q141 := q32 + (q34 + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) + q100
     let q142 := q141 + q127
     let q143 := HeckeWeil.Money.scale 283882120355839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929159720000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q136
     let q144 := q143 + q81
     have q145 := HeckeWeil.Money.payScale 40960000 2 (q144 + q142)
       (HeckeWeil.Money.scale 283882120355839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q136 + q81 + q142) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q142 _ q140)
     have q146 := HeckeWeil.Money.payLeaf 122880000 40960000 (Real.log 1)
     have q147 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 283882120355839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q83 _ q146)
     have q148 := HeckeWeil.Money.payLeft _ _ _ q142 _ (HeckeWeil.Money.payLeft _ _ _ q81 _ q147)
     have q149 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q129
     have q150 := HeckeWeil.Money.payRight _ _ _ q119 _ (HeckeWeil.Money.payRight _ _ _ q53 _ q149)
     have q151 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q141 _ q150)
     have q152 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q145 q148) q151 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl))
     have q153 := HeckeWeil.Money.stepLL _ _ _ q121 (HeckeWeil.Money.stepLL _ _ _ q135 q152)
     let q154 := q53 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
     have q155 := HeckeWeil.Money.payLeft _ _ _ q154 _ (@HeckeWeil.Money.payLeft 4096000000000000 _ q47 q118 q46 (@HeckeWeil.Money.payLeaf 0 4096000000000000 q46))
     have q156 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q141 _ q155)
     let q157 := HeckeWeil.Money.scale 0 q46
     let q158 := q157 + q118
     let q159 := q144 + (q141 + (q158 + q154))
     have q160 := HeckeWeil.Money.payScale 40960000 100000000 q159 (q144 + (q141 + (q119 + q154))) q46 q156
     have q161 := HeckeWeil.Money.payLeft _ _ _ q154 _ (@HeckeWeil.Money.payRight 40960000 q118 _ q157 q48 (@HeckeWeil.Money.payLeft 40960000 _ _ _ q48 (@HeckeWeil.Money.payLeaf 40960000 40960000 q48)))
     have q162 := HeckeWeil.Money.payRight _ _ _ q144 _ (HeckeWeil.Money.payRight _ _ _ q141 _ q161)
     let q163 := q141 + (q157 + (HeckeWeil.Money.scale 81920000 q48 + HeckeWeil.Money.scale 8191664128000000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) + q154)
     have q164 := HeckeWeil.Money.payScale 40960000 1 q159 (q144 + q163) q48 q162
     have q165 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q45)
     have q166 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 99999999 q165)
     have q167 := HeckeWeil.Money.payLeaf 4096000000 4096000000 q13
     let q168 := HeckeWeil.Money.scale 0 q16
     have q169 := HeckeWeil.Money.payLeft _ _ _ (q168 + HeckeWeil.Money.scale 4096000000 q19) _ q167
     have q170 := HeckeWeil.Money.payRight _ _ _ q143 _ (HeckeWeil.Money.payLeft _ _ _ q80 _ q169)
     have q171 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4096000000 q19) _ (HeckeWeil.Money.payLeaf 0 4096000000 q16)
     have q172 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8192000000 q13) _ q171
     have q173 := HeckeWeil.Money.payRight _ _ _ q143 _ (HeckeWeil.Money.payLeft _ _ _ q80 _ q172)
     have q174 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q163 _ q170) (HeckeWeil.Money.payLeft _ _ _ q163 _ q173)
     have q175 := HeckeWeil.Money.payLeft _ _ _ q80 _ (@HeckeWeil.Money.payRight 4096000000 _ _ q14 q19 (@HeckeWeil.Money.payRight 4096000000 _ _ q168 q19 (@HeckeWeil.Money.payLeaf 4096000000 4096000000 q19)))
     have q176 := HeckeWeil.Money.payLeft _ _ _ q163 _ (HeckeWeil.Money.payRight _ _ _ q143 _ q175)
     have q177 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q178 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
       (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q179 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q178
     have q180 := HeckeWeil.Money.NormLemma.tr _ _ _ q179 (@HeckeWeil.Money.NormLemma.ti1' _)
     have q181 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q180
     have q182 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co Real.exp _ _ q181) (HeckeWeil.Money.NormLemma.rr q3)
     have q183 := HeckeWeil.Money.Translate.yes _ _ q182 (ParamV.y_big u)
     have q184 := HeckeWeil.Money.stepTL _ _ _ (@Real.exp_pos _) q183
     have q185 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q6) (HeckeWeil.Money.DB.evenPos _ 20 q184)
     have q186 := HeckeWeil.Money.DB.rpPos _ q45 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q187 := HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
     have q188 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 u.base.t) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rpowN _ _) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q45 q45
       (@HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q45)))
     have q189 := HeckeWeil.Money.Translate.yes _ _ (HeckeWeil.Money.Translate.n_eq _ _ _ _ q187 q188) (Param.r_eq u.base)
     have q190 := HeckeWeil.Money.stepTL _ _ _ q186 (HeckeWeil.Money.flipEq _ _ q189)
     have q191 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100) (@HeckeWeil.Money.NormLemma.tr _ _ _
       (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q187 (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat _ 99))
     have q192 := HeckeWeil.Money.Translate.r_le _ _ _ _ q191 (HeckeWeil.Money.NormLemma.rr (ParamV.P u))
     have q193 := HeckeWeil.Money.Translate.yes _ _ q192 (@And.left _ _ (@ParamV.P_bounds u))
     have q194 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.DB.evenPos _ 100 q190) q193
     have q195 := HeckeWeil.Money.DB.mulPP _ _ q194 (HeckeWeil.Money.DB.mulPP _ _ hs this)
     have q196 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q185 q195)
     have q197 := HeckeWeil.Money.payLe _ _ _ _ _ _ q174 q176 (HeckeWeil.Money.flipEq _ _ q196)
     have q198 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))
     have q199 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 q52) _ q198
     have q200 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q199
     have q201 := HeckeWeil.Money.payRight _ _ _ q141 _ (HeckeWeil.Money.payRight _ _ _ q158 _ q200)
     let q202 := HeckeWeil.Money.scale 8192000000 q19
     let q203 := q143 + (q14 + (q168 + q202) + q80)
     have q204 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q203 _ q201) (@HeckeWeil.Money.payRight 40960000 _ q163 q203 q48 (HeckeWeil.Money.payRight _ _ _ q141 _ q161))
     have q205 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q52)
     have q206 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q205
     have q207 := HeckeWeil.Money.payRight _ _ _ q141 _ (HeckeWeil.Money.payRight _ _ _ q158 _ q206)
     have q208 := HeckeWeil.Money.Bridge.right (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q214 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
     have q218 := fun (q209 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q210 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) => have q212 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _
       (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _ (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q209 :);
       have q213 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _ (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _
       (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q210 :); have q217 := (fun (q211 : HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
       have q215 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q214 q211 :);
       have q216 := (HeckeWeil.Money.stepTT _ _ _ q212 (HeckeWeil.Money.stepTT _ _ _ q213 q215) :); (HeckeWeil.Money.crash _ q216 :) :); (HeckeWeil.Money.refuteLt _ _ q217 :)
     have q219 := HeckeWeil.Money.protectCut _ q218 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
     have q220 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q208 2) HeckeWeil.Money.DB.onePos q219
     have q221 := HeckeWeil.Money.DB.mulPP _ _ q220 (@HeckeWeil.Money.stepTL _ _ q45 (@Real.exp_pos _) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_le _ q45 _ q45 (HeckeWeil.Money.NormLemma.co Real.exp _ _ q181)
       (HeckeWeil.Money.NormLemma.rr q45)) (@Param.t_big _)))
     have q222 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q221)
     have q223 := HeckeWeil.Money.payLe _ _ _ _ _ _ q204 (HeckeWeil.Money.payRight _ _ _ q203 _ q207) q222
     have q224 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q160 q164 q166) (HeckeWeil.Money.stepLL _ _ _ q197 q223)
     have q225 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q89 q115) (HeckeWeil.Money.stepLL _ _ _ q153 q224)
     have q226 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))
     have q227 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log q31)) _ (HeckeWeil.Money.payRight _ _ _ q34 _ q226)
     let q228 := HeckeWeil.Money.scale 0 (Real.log (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 81920000 q52
     let q229 := q158 + (q228 + (HeckeWeil.Money.scale 0 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))))
     have q230 := HeckeWeil.Money.payLeft _ _ _ q229 _ (HeckeWeil.Money.payLeft _ _ _ q100 _ q227)
     have q231 := HeckeWeil.Money.payLeaf 0 40960000 (Real.log q31)
     have q232 := HeckeWeil.Money.payLeft _ _ _ (q34 + HeckeWeil.Money.scale 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q231
     have q233 := HeckeWeil.Money.payLeft _ _ _ q229 _ (HeckeWeil.Money.payLeft _ _ _ q100 _ q232)
     have q234 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q203 _ q230) (HeckeWeil.Money.payRight _ _ _ q203 _ q233)
     have q235 := HeckeWeil.Money.payLeaf 40960000 40960000 (Real.log q33)
     have q236 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 99 0))) _ q235
     have q237 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (Real.log q31)) _ q236
     have q238 := HeckeWeil.Money.payLeft _ _ _ q229 _ (HeckeWeil.Money.payLeft _ _ _ q100 _ q237)
     have q242 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q45)) :) _ (HeckeWeil.Money.payLeaf 0 1 q51)
     have q243 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q31) _ q242
     have q244 := HeckeWeil.Money.payLeaf 1 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q45) :)
     have q245 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q51) _ q244
     have q246 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q31) _ q245
     have q251 := fun (q239 : (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q45) = q51 :)) (q240 : (Real.log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q45) ≤ q31 :)) => have q247 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q243 q246
       (HeckeWeil.Money.flipEq _ _ q239) :); have q250 := (fun (q241 : q31 < q51) => have q248 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ _ q31 q246 (@HeckeWeil.Money.payLeft 1 _ _ _ q31
       (@HeckeWeil.Money.payLeaf 1 1 q31)) q240) (@HeckeWeil.Money.payLt 0 _ _ _ q31 q51 (@HeckeWeil.Money.payLeft 1 _ _ _ q31 (@HeckeWeil.Money.payLeaf 1 1 q31)) q243 q241) :); (HeckeWeil.Money.crash _
       (HeckeWeil.Money.stepLT _ _ _ q247 q248) :) :); (HeckeWeil.Money.refuteLt _ _ q250 :)
     have q252 := HeckeWeil.Money.NormLemma.ticomm q45 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q253 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
     have q254 := HeckeWeil.Money.DB.logPosLe _ _ q186 (HeckeWeil.Money.flipEq _ _ q189)
     have q255 := HeckeWeil.Money.protectCut _ q251 (HeckeWeil.Money.DB.rpLog _ _ _ q252 q253) q254
     have q256 := HeckeWeil.Money.Bridge.pay _ _ _ (HeckeWeil.Money.Bridge.right q51) _ _ _ (HeckeWeil.Money.Bridge.right q31) q221 q255
     have q257 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 99 0 q31) q256
     have q258 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q257)
     have q259 := HeckeWeil.Money.payLe _ _ _ _ _ _ q234 (HeckeWeil.Money.payRight _ _ _ q203 _ q238) q258
     let q260 := HeckeWeil.Money.scale 0 (Real.log q31) + q35
     have q261 := HeckeWeil.Money.payScale 40960000 100 (q203 + (q260 + q100 + q229)) (q203 + (q260 + (q39 + q92) + q229)) q38 (@HeckeWeil.Money.payRight 4096000000 _ _ q203 q38 (@HeckeWeil.Money.payLeft 4096000000 _ _ q229 q38
       (@HeckeWeil.Money.payRight 4096000000 q100 _ _ q38 q93)))
     have q262 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 99 0 q31) (HeckeWeil.Money.relax _ _ q256)
     have q263 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpQ _ 0 99 q262)
     have q264 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 40960000 1 _ _ _ (HeckeWeil.Money.payRight _ _ _ q203 _ q238)) q261 q263
     have q265 := HeckeWeil.Money.payRight _ _ _ q260 _ (@HeckeWeil.Money.payRight 4096000000 _ q92 q39 q43 (@HeckeWeil.Money.payRight 4096000000 _ q44 _ q43 (@HeckeWeil.Money.payLeaf 0 4096000000 q43)))
     have q266 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payLeft _ _ _ q229 _ q265)
     have q267 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q43) _ (HeckeWeil.Money.payLeaf 0 4096000000 q41)
     have q268 := HeckeWeil.Money.payRight _ _ _ q260 _ (HeckeWeil.Money.payRight _ _ _ q39 _ q267)
     have q269 := HeckeWeil.Money.payRight _ _ _ q203 _ (HeckeWeil.Money.payLeft _ _ _ q229 _ q268)
     have q270 := HeckeWeil.Money.payRight _ _ _ q143 _ (@HeckeWeil.Money.payLeft 4096000000 _ _ q80 q16 (@HeckeWeil.Money.payRight 4096000000 _ _ q14 q16 (@HeckeWeil.Money.payLeft 4096000000 q168 q17 q202 q16
       (HeckeWeil.Money.payLeaf 0 4096000000 q16))))
     let q271 := q39 + (q42 + HeckeWeil.Money.scale 0 q43)
     let q272 := q260 + q271
     let q273 := q272 + q229
     have q274 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q269 (HeckeWeil.Money.payLeft _ _ _ q273 _ q270)
     have q275 := HeckeWeil.Money.DB.rpPos _ (HeckeWeil.Money.NormLemma.qp 0 99) q257
     have q276 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q37) q275
     have q277 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q276 q195)
     have q278 := HeckeWeil.Money.payLe _ _ _ _ _ _ q266 q274 (HeckeWeil.Money.weakenEq _ _ q277)
     have q279 := HeckeWeil.Money.stepLL _ _ _ q259 (HeckeWeil.Money.stepLL _ _ _ q264 q278)
     let q280 := q14 + (q17 + q202)
     have q281 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q23) _ (@HeckeWeil.Money.payLeft 4096000000 _ _ q28 q26 (@HeckeWeil.Money.payLeaf 0 4096000000 q26))
     have q282 := HeckeWeil.Money.payRight _ _ _ q143 _ (HeckeWeil.Money.payRight _ _ _ q280 _ q281)
     have q283 := HeckeWeil.Money.payLeaf 4096000000 4096000000 q27
     let q284 := HeckeWeil.Money.scale 0 q26
     have q285 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q23) _ (HeckeWeil.Money.payRight _ _ _ q284 _ q283)
     have q286 := HeckeWeil.Money.payRight _ _ _ q143 _ (HeckeWeil.Money.payRight _ _ _ q280 _ q285)
     have q287 := HeckeWeil.Money.payLeft _ _ _ (q284 + HeckeWeil.Money.scale 8192000000 q27) _ (HeckeWeil.Money.payLeaf 0 4096000000 q23)
     have q288 := HeckeWeil.Money.payRight _ _ _ q143 _ (HeckeWeil.Money.payRight _ _ _ q280 _ q287)
     have q289 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q273 _ q286) (HeckeWeil.Money.payLeft _ _ _ q273 _ q288)
     let q291 := q22⁻¹
     let q292 := q291 * q15
     let q293 := q292 + q25
     let q297 := HeckeWeil.Money.scale 2 q292
     have q299 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q25) _ (HeckeWeil.Money.payLeaf 2 1 q292)
     have q300 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q293 + HeckeWeil.Money.scale 1 q18) _ q299
     have q301 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3 q292) _ (HeckeWeil.Money.payLeaf 1 1 q25)
     have q302 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q293 + HeckeWeil.Money.scale 1 q18) _ q301
     let q304 := HeckeWeil.Money.scale 2 q25
     have q305 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q293) _ (HeckeWeil.Money.payLeaf 0 1 q18)
     have q306 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3 q292 + q304) _ q305
     let q307 := HeckeWeil.Money.scale 0 q18
     have q308 := HeckeWeil.Money.payLeft _ _ _ q307 _ (HeckeWeil.Money.payLeaf 0 1 q293)
     have q309 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3 q292 + q304) _ q308
     let q311 := HeckeWeil.Money.scale 1 q293 + q307
     have q312 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 3 q292 + q304 + q311)
     have q313 := HeckeWeil.Money.payLeft _ _ _ q311 _ (@HeckeWeil.Money.payLeft 1 _ _ q304 q292 (@HeckeWeil.Money.payLeaf 3 1 q292))
     let q314 := q297 + q304
     let q315 := HeckeWeil.Money.scale 4 q292
     have q316 := HeckeWeil.Money.payScale 1 2 (q314 + q311) (q315 + q304 + q311) q292 (@HeckeWeil.Money.payLeft 2 _ _ q311 q292 (@HeckeWeil.Money.payLeft 2 q297 _ q304 q292 (@HeckeWeil.Money.payLeaf 2 2 q292)))
     have q322 := fun (q290 : q293 = q293) (q294 : q18 < q293) (q295 : 0 < q292) (q296 : q297 < q18) => have q303 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q293 (@HeckeWeil.Money.payLeft 1 _ _ _ q293
       (@HeckeWeil.Money.payLeaf 0 1 q293))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q300 q302) (HeckeWeil.Money.weakenEq _ _ q290) :); have q310 := (HeckeWeil.Money.stepLT _ _ _ q303 (HeckeWeil.Money.payLt _ _ _ _ _ _ q306 q309 q294) :);
       have q317 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q316 (@HeckeWeil.Money.payRight 1 q311 _ q314 q18 (@HeckeWeil.Money.payRight 1 q307 _ _ q18 (HeckeWeil.Money.payLeaf 0 1 q18))) q296 :); have q321 := (fun (q298 : q25 ≤ 0) =>
       have q318 := (HeckeWeil.Money.stepTL _ _ _ q317 (@HeckeWeil.Money.payLe 1 _ _ _ q25 _ (@HeckeWeil.Money.payLeft 1 _ q314 _ q25 (@HeckeWeil.Money.payRight 1 _ q304 q297 q25 (HeckeWeil.Money.payLeaf 1 1 q25)))
       (@HeckeWeil.Money.payZero 1 _) q298) :); have q319 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q312 q313 q295) q318 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q310 q319) :) :);
       (HeckeWeil.Money.refuteLe _ _ q321 :)
     have q323 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.qp_nat 20)
     have q324 := HeckeWeil.Money.NormLemma.tr _ _ _ q323 (HeckeWeil.Money.NormLemma.rpnat q3 20)
     have q325 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q3 21) q324
     have q326 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.ticomm s (ParamV.P u)) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q325)
     have q327 := HeckeWeil.Money.NormLemma.ticomm (ParamV.P u * s) q291
     have q328 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv q2 q4) (HeckeWeil.Money.NormLemma.tr _ _ _ q326 q327)
     have q329 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast #e)) q328
     have q330 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tr _ _ q292 (@HeckeWeil.Money.NormLemma.tiass q291 _ _) (@HeckeWeil.Money.NormLemma.co₂ _ q291 q291 _ q15
       (@HeckeWeil.Money.NormLemma.rr q291) (@HeckeWeil.Money.NormLemma.tiass _ s _)))
     have q331 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q329 q330) (@HeckeWeil.Money.NormLemma.tr _ _ q25 (@HeckeWeil.Money.NormLemma.co₂ _ q4 q22 q5 q5 q325 (@HeckeWeil.Money.NormLemma.rr q5))
       (@HeckeWeil.Money.NormLemma.ticomm q22 q5))
     have q332 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.qp_nat 19)
     have q333 := HeckeWeil.Money.NormLemma.tr _ _ _ q332 (HeckeWeil.Money.NormLemma.rpnat q3 19)
     have q334 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN q3 20) q333
     have q335 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.ticomm s (ParamV.P u)) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q334)
     have q336 := HeckeWeil.Money.NormLemma.ticomm (ParamV.P u * s) q12
     have q337 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv q2 (q3 ^ 20 :)) (HeckeWeil.Money.NormLemma.tr _ _ _ q335 q336)
     have q338 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (Nat.cast #e)) q337
     have q339 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm _ _) (@HeckeWeil.Money.NormLemma.tr _ _ q18 (@HeckeWeil.Money.NormLemma.tiass q12 _ _) (@HeckeWeil.Money.NormLemma.co₂ _ q12 q12 _ q15
       (@HeckeWeil.Money.NormLemma.rr q12) (@HeckeWeil.Money.NormLemma.tiass _ s _)))
     have q340 := HeckeWeil.Money.Translate.r_le _ _ _ _ q331 (HeckeWeil.Money.NormLemma.tr _ _ _ q338 q339)
     have q342 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q22) (@HeckeWeil.Money.Translate.yes _ _ (@HeckeWeil.Money.Translate.r_lt _ q4 _ q22 (@HeckeWeil.Money.NormLemma.rr _) q325) hr)
     let q344 := Real.log q292
     let q345 := HeckeWeil.Money.scale 1 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) + q344
     have q350 := fun (q343 : q345 < q19) (q346 : 0 < q18) => have q349 := (fun (q347 : q18 ≤ q297) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q18 q19 (@HeckeWeil.Money.Bridge.right q18) _ q297 q345
       (@HeckeWeil.Money.Bridge.dyadic _ q292 q344 (@HeckeWeil.Money.Bridge.right q292) 1) q346 q347) q343 :); (HeckeWeil.Money.refuteLe _ _ q349 :)
     let q352 := Real.log q291
     let q364 := HeckeWeil.Money.scale 10000 q16
     let q365 := HeckeWeil.Money.scale 10000 q19 + HeckeWeil.Money.scale 10000 q23
     let q366 := q364 + q365
     let q367 := HeckeWeil.Money.scale 10000 q352
     let q368 := HeckeWeil.Money.scale 10000 q344
     let q369 := q368 + HeckeWeil.Money.scale 10000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let q370 := q367 + q369
     let q371 := q366 + q370
     let q372 := HeckeWeil.Money.scale 10000 q13
     let q373 := HeckeWeil.Money.scale 210000 q8 + q372
     have q374 := HeckeWeil.Money.payLeft _ _ _ q373 _ (HeckeWeil.Money.payLeaf 0 10000 q7)
     have q375 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q374
     have q376 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 200000 q373 _ q59 q8 (@HeckeWeil.Money.payLeft 200000 _ _ q372 q8 (@HeckeWeil.Money.payLeaf 210000 200000 q8)))
     have q377 := HeckeWeil.Money.payScale 10000 20 (HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q59 + q373) + q371)
       (HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q59 + (HeckeWeil.Money.scale 410000 q8 + q372)) + q371) q8 (HeckeWeil.Money.payLeft _ _ _ q371 _ q376)
     have q379 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 410000 q8 + q372) _ (HeckeWeil.Money.payLeaf 0 10000 q7)
     have q380 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q379
     have q381 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q371 _ q380)
     let q382 := HeckeWeil.Money.scale 10000 q7
     have q383 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 410000 q8) _ (HeckeWeil.Money.payLeaf 10000 10000 q13)
     have q384 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q382 _ q383)
     let q386 := HeckeWeil.Money.scale 20000 q13
     have q387 := HeckeWeil.Money.payLeft _ _ _ q386 _ (HeckeWeil.Money.payLeaf 200000 210000 q8)
     have q388 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q382 _ q387)
     let q389 := q382 + (HeckeWeil.Money.scale 200000 q8 + q386)
     let q390 := HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q389
     have q391 := HeckeWeil.Money.payScale 10000 21 (q390 + q371) (HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (q382 + (HeckeWeil.Money.scale 410000 q8 + q386)) + q371) q8 (HeckeWeil.Money.payLeft _ _ _ q371 _ q388)
     have q392 := HeckeWeil.Money.payLeft _ _ _ q370 _ (@HeckeWeil.Money.payRight 10000 q365 _ q364 q23 (@HeckeWeil.Money.payRight 10000 _ _ _ q23 (@HeckeWeil.Money.payLeaf 10000 10000 q23)))
     have q395 := HeckeWeil.Money.payRight _ _ _ (q364 + (HeckeWeil.Money.scale 10000 q19 + HeckeWeil.Money.scale 20000 q23)) _ (@HeckeWeil.Money.payLeft 10000 _ q367 q369 q352 (@HeckeWeil.Money.payLeaf 0 10000 q352))
     let q396 := HeckeWeil.Money.scale 0 q352 + q369
     have q397 := HeckeWeil.Money.payLeft _ _ _ q396 _ (@HeckeWeil.Money.payRight 10000 q365 _ q364 q23 (@HeckeWeil.Money.payRight 10000 _ _ _ q23 (@HeckeWeil.Money.payLeaf 10000 10000 q23)))
     have q398 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q390 _ q397)
     let q400 := q366 + q396
     have q401 := HeckeWeil.Money.payLeaf 693099999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
     have q402 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q401
     have q403 := HeckeWeil.Money.payLeft _ _ _ q400 _ (HeckeWeil.Money.payLeft _ _ _ q389 _ q402)
     let q404 := HeckeWeil.Money.scale 693099999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q389
     let q405 := q404 + q400
     have q406 := HeckeWeil.Money.payScale 10000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q405 (q390 + q400) 1 q403
     have q407 := HeckeWeil.Money.payLeaf 10000 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q408 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q407
     have q409 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693099999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1) _ q408
     have q410 := HeckeWeil.Money.payLeft _ _ _ q400 _ (HeckeWeil.Money.payLeft _ _ _ q389 _ q409)
     have q411 := HeckeWeil.Money.payScale 10000 1 q405 (HeckeWeil.Money.scale 693099999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + (HeckeWeil.Money.scale 20000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q389 + q400) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q410
     have q413 := HeckeWeil.Money.payLeaf 10000 10000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q414 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q352) _ (HeckeWeil.Money.payRight _ _ _ q368 _ q413)
     have q415 := HeckeWeil.Money.payRight _ _ _ q404 _ (HeckeWeil.Money.payRight _ _ _ q366 _ q414)
     let q418 := HeckeWeil.Money.scale 0 q352 + (q368 + HeckeWeil.Money.scale 20000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
     have q419 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 200000 q8) _ (HeckeWeil.Money.payLeaf 10000 10000 q13)
     have q420 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693099999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q382 _ q419)
     have q421 := HeckeWeil.Money.payLeft _ _ _ (q168 + q365 + q418) _ q420
     have q422 := HeckeWeil.Money.payRight _ _ _ q404 _ (@HeckeWeil.Money.payLeft 10000 _ q366 q418 q16 (@HeckeWeil.Money.payLeft 10000 q168 q364 q365 q16 (@HeckeWeil.Money.payLeaf 0 10000 q16)))
     have q423 := HeckeWeil.Money.payLeft _ _ _ q418 _ (@HeckeWeil.Money.payRight 10000 q365 _ q168 q19 (@HeckeWeil.Money.payLeft 10000 _ _ _ q19 (@HeckeWeil.Money.payLeaf 10000 10000 q19)))
     let q424 := q382 + (HeckeWeil.Money.scale 200000 q8 + q372)
     let q425 := HeckeWeil.Money.scale 693099999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q424
     let q427 := HeckeWeil.Money.scale 20000 q19 + HeckeWeil.Money.scale 10000 q23
     have q428 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _
       (HeckeWeil.Money.payLeaf 0 10000 q344)
     have q429 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q352) _ q428
     have q430 := HeckeWeil.Money.payRight _ _ _ (q168 + q427) _ q429
     let q431 := HeckeWeil.Money.scale 0 q344
     have q432 := HeckeWeil.Money.payLeft _ _ _ (q431 + HeckeWeil.Money.scale 20000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 0 10000 q352)
     have q433 := HeckeWeil.Money.payRight _ _ _ (q168 + q427) _ q432
     have q434 := HeckeWeil.Money.payLeft _ _ _ q427 _ (HeckeWeil.Money.payLeaf 0 10000 q16)
     have q435 := HeckeWeil.Money.payLeft _ _ _ (q367 + (q431 + HeckeWeil.Money.scale 20000 (Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))) _ q434
     have q436 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q425 _ q433) (HeckeWeil.Money.payRight _ _ _ q425 _ q435)
     let q438 := q364 + q427
     let q439 := q438 + (q367 + (q431 + HeckeWeil.Money.scale 20000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
     have q440 := HeckeWeil.Money.payLeaf 0 693099999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1
     have q441 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q440
     have q442 := HeckeWeil.Money.payLeft _ _ _ q439 _ (HeckeWeil.Money.payLeft _ _ _ q424 _ q441)
     let q443 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q424 + q439
     have q444 := HeckeWeil.Money.payScale 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993068 6931 q443 (q425 + q439) 1 q442
     have q445 := HeckeWeil.Money.payLeaf 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q446 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q445
     have q447 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q446
     have q448 := HeckeWeil.Money.payLeft _ _ _ q439 _ (HeckeWeil.Money.payLeft _ _ _ q424 _ q447)
     let q449 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999861370000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q424 + q439
     have q450 := HeckeWeil.Money.payScale 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993068 10000 q443 q449 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q448
     have q452 := HeckeWeil.Money.payLeaf 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q453 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q452
     have q454 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q453
     have q455 := HeckeWeil.Money.payLeft _ _ _ q439 _ (HeckeWeil.Money.payLeft _ _ _ q424 _ q454)
     let q456 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q424 + q439
     have q457 := HeckeWeil.Money.payScale 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993069 10000 q456 q449 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q455
     have q458 := HeckeWeil.Money.payLeaf 0 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1
     have q459 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q458
     have q460 := HeckeWeil.Money.payLeft _ _ _ q439 _ (HeckeWeil.Money.payLeft _ _ _ q424 _ q459)
     let q461 := HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q424
     have q462 := HeckeWeil.Money.payScale 99999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999993069 6932 q456 (q461 + q439) 1 q460
     have q463 := HeckeWeil.Money.payRight _ _ _ q461 _ (@HeckeWeil.Money.payRight 10000 _ _ q438 _ (@HeckeWeil.Money.payRight 10000 _ _ q367 _ (@HeckeWeil.Money.payRight 10000 _ _ q431 _ q413)))
     have q464 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (@HeckeWeil.Money.payRight 10000 _ q373 q382 q8 (@HeckeWeil.Money.payLeft 10000 _ _ q372 q8 (@HeckeWeil.Money.payLeaf 200000 10000 q8)))
     let q465 := q367 + (q431 + HeckeWeil.Money.scale 10000 (Real.log (Real.exp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
     have q466 := HeckeWeil.Money.payLeft _ _ _ (q438 + q465) _ q464
     have q467 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 q23) _ (HeckeWeil.Money.payLeaf 10000 10000 q19)
     have q468 := HeckeWeil.Money.payLeft _ _ _ q465 _ (HeckeWeil.Money.payRight _ _ _ q364 _ q467)
     let q469 := q382 + q373
     let q470 := HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q469
     have q471 := HeckeWeil.Money.payLeaf 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930680000 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q472 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q471
     have q473 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1) _ q472
     let q474 := q366 + q465
     have q475 := HeckeWeil.Money.payLeft _ _ _ q474 _ (HeckeWeil.Money.payLeft _ _ _ q469 _ q473)
     let q476 := HeckeWeil.Money.scale 693199999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999951954308 1 + (HeckeWeil.Money.scale 10000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999930690000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q469
     have q477 := HeckeWeil.Money.payScale 10000 1 (q470 + q474) (q476 + q474) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) q475
     have q478 := HeckeWeil.Money.payRight _ _ _ q366 _ (@HeckeWeil.Money.payRight 10000 _ q369 q367 q344 (@HeckeWeil.Money.payLeft 10000 q431 q368 _ q344 (HeckeWeil.Money.payLeaf 0 10000 q344)))
     have q479 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q477 (HeckeWeil.Money.payRight _ _ _ q476 _ q478)
     have q486 := fun (q351 : q344 = q352 + q16) (q353 : q19 = q13 + q16) (q354 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q8) (q355 : HeckeWeil.Money.scale 10000 (Real.log
       (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q356 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) (q357 : Real.log (Real.exp
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (q358 : HeckeWeil.Money.scale 1
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (q359 : q352 = -q23) (q360 : q23 = HeckeWeil.Money.scale 21 q8) (q361 : q13 = -q7) (q362 : q7 = HeckeWeil.Money.scale 20 q8) => have q378 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q371 _ q375) q377
       (HeckeWeil.Money.weakenEq _ _ q362) :); have q385 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q381 (HeckeWeil.Money.payLeft _ _ _ q371 _ q384) (HeckeWeil.Money.flipEq _ _ q361) :); have q393 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q391
       (HeckeWeil.Money.payRight _ _ _ q390 _ q392) (HeckeWeil.Money.flipEq _ _ q360) :); have q394 := (HeckeWeil.Money.stepLL _ _ _ q378 (HeckeWeil.Money.stepLL _ _ _ q385 q393) :); have q399 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ q390 _ q395) q398 (HeckeWeil.Money.weakenEq _ _ q359) :); have q412 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q406 q411 (@HeckeWeil.Money.flipEq _ _ q358) :);
       have q416 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q410 q415 (@HeckeWeil.Money.flipEq _ _ q357) :); have q417 := (HeckeWeil.Money.stepLL _ _ _ q399 (HeckeWeil.Money.stepLL _ _ _ q412 q416) :);
       have q426 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q421 q422) (HeckeWeil.Money.payRight _ _ _ q425 _ q423) (@HeckeWeil.Money.flipEq q19 _ q353) :); have q437 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payRight _ _ _ q425 _ q430) q436 (@HeckeWeil.Money.weakenEq q344 _ q351) :); have q451 := (HeckeWeil.Money.stepLT _ _ _ q437 (HeckeWeil.Money.payLt _ _ _ _ _ _ q444 q450 q356) :); have q485 := (fun
       (q363 : q19 ≤ q345) => have q480 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q470 _ q468) q479 q363 :); have q481 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q463 q466 q354) q480 :);
       have q482 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q457 q462 q355) q481 :); have q483 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q426 q451) q482 :);
       have q484 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q394 q417) q483 :); (HeckeWeil.Money.crash _ q484 :) :); (HeckeWeil.Money.refuteLe _ _ q485 :)
     have q487 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q342 q195)
     have q488 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have q489 := HeckeWeil.Money.protectCut _ q486 q487 q196 (@HeckeWeil.Money.DB.logPosLe _ q3 (@Real.exp_pos _) q183) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower (@Real.log_exp _) q488 (Real.log_inv q22)
       (HeckeWeil.Money.DB.powLog q3 21) (Real.log_inv q6) (HeckeWeil.Money.DB.powLog q3 20)
     have q490 := HeckeWeil.Money.protectCut _ q350 q489 (HeckeWeil.Money.DB.mulPP _ _ q185 q195)
     let q494 := q280 + (q24 + (q284 + HeckeWeil.Money.scale 8192000000 q27))
     have q495 := HeckeWeil.Money.payLeaf 0 283882120355839999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1
     have q496 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929159720000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q495
     have q497 := HeckeWeil.Money.payLeft _ _ _ q494 _ (HeckeWeil.Money.payLeft _ _ _ q136 _ q496)
     let q498 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929159720000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q136 + q494 + q273
     have q499 := HeckeWeil.Money.payScale 40958320639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997292506372 6931 q498 (q143 + q494 + q273) 1 (HeckeWeil.Money.payLeft _ _ _ q273 _ q497)
     have q500 := HeckeWeil.Money.payLeaf 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929159720000 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925063720000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q501 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095832064000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q500
     have q502 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q501
     have q503 := HeckeWeil.Money.payLeft _ _ _ q494 _ (HeckeWeil.Money.payLeft _ _ _ q136 _ q502)
     let q504 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 819166412799999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999945854223440000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q136 + q494 + q273
     have q505 := HeckeWeil.Money.payScale 40958320639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997292506372 10000 q498 q504 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ q273 _ q503)
     have q506 := HeckeWeil.Money.payLt _ _ _ _ _ _ q499 q505 HeckeWeil.Money.LogConst.lower
     have q507 := HeckeWeil.Money.payLeaf 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925253930000 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972928969510000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q508 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095832064000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q507
     have q509 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ q508
     have q510 := HeckeWeil.Money.payLeft _ _ _ q494 _ (HeckeWeil.Money.payLeft _ _ _ q136 _ q509)
     let q511 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925253930000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q136 + q494 + q273
     have q512 := HeckeWeil.Money.payScale 40958320639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997292896951 10000 q511 q504 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
       (HeckeWeil.Money.payLeft _ _ _ q273 _ q510)
     have q513 := HeckeWeil.Money.payLeaf 0 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1
     have q514 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925253930000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q513
     have q515 := HeckeWeil.Money.payLeft _ _ _ q494 _ (HeckeWeil.Money.payLeft _ _ _ q136 _ q514)
     let q516 := HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925253930000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q136 + q494 + q273
     have q517 := HeckeWeil.Money.payScale 40958320639999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999997292896951 6932 q511 q516 1 (HeckeWeil.Money.payLeft _ _ _ q273 _ q515)
     have q518 := HeckeWeil.Money.payLt _ _ _ _ _ _ q512 q517 HeckeWeil.Money.LogConst.upper
     have q520 := HeckeWeil.Money.payLeaf 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925063720000 190210000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q521 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095832064000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q520
     have q522 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1) _ q521
     have q523 := HeckeWeil.Money.payLeft _ _ _ q494 _ (HeckeWeil.Money.payLeft _ _ _ q136 _ q522)
     let q524 := HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925063720000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q136 + q494
     let q525 := q524 + q273
     have q526 := HeckeWeil.Money.payScale 10000 19021 q525 q516 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q273 _ q523)
     have q527 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q122
     have q528 := HeckeWeil.Money.payRight _ _ _ q158 _ (HeckeWeil.Money.payRight _ _ _ q228 _ q527)
     have q529 := HeckeWeil.Money.payRight _ _ _ q524 _ (HeckeWeil.Money.payRight _ _ _ q272 _ q528)
     let q530 := q228 + (HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 40960000 (Real.log (HeckeWeil.Money.NormLemma.qp 3 0)))
     have q531 := HeckeWeil.Money.payScale 10000 4096 q525 (q524 + (q272 + (q158 + q530))) (Real.log (HeckeWeil.Money.NormLemma.qp 24 0)) q529
     have q532 := HeckeWeil.Money.LogConst.powBound 1 24 19021 4096 rfl
     have q533 := HeckeWeil.Money.payLeft _ _ _ q530 _ (@HeckeWeil.Money.payRight 4095832064000000 q49 q118 q157 _ (@HeckeWeil.Money.payRight 4095832064000000 _ _ _ _ (@HeckeWeil.Money.payLeaf 4095832064000000 4095832064000000 _)))
     have q534 := HeckeWeil.Money.payRight _ _ _ q524 _ (HeckeWeil.Money.payRight _ _ _ q272 _ q533)
     have q535 := HeckeWeil.Money.payLeaf 4096167936000000 4095832064000000 q8
     have q536 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q69 _ q535)
     have q537 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925063720000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q536
     let q538 := q272 + (q157 + q49 + q530)
     have q539 := HeckeWeil.Money.payLeft _ _ _ q538 _ (HeckeWeil.Money.payLeft _ _ _ q494 _ q537)
     have q540 := HeckeWeil.Money.payLe _ _ _ _ _ _ q534 q539 (@HeckeWeil.Money.DB.logPosLe _ q3 (@Real.exp_pos _) q183)
     have q541 := HeckeWeil.Money.payLeaf 4096000000000000 4096000000000000 q8
     have q542 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 122880000 (Real.log 1)) _ (HeckeWeil.Money.payRight _ _ _ q69 _ q541)
     have q543 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925063720000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q542
     have q544 := HeckeWeil.Money.payLeft _ _ _ q538 _ (HeckeWeil.Money.payLeft _ _ _ q494 _ q543)
     have q545 := HeckeWeil.Money.payRight _ _ _ q272 _ (@HeckeWeil.Money.payLeft 4096000000000000 _ q50 q530 q46 (@HeckeWeil.Money.payLeft 4096000000000000 q157 q47 q49 q46 (@HeckeWeil.Money.payLeaf 0 4096000000000000 q46)))
     let q546 := q69 + HeckeWeil.Money.scale 4096000000000000 q8
     have q547 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925063720000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + (HeckeWeil.Money.scale 122880000 (Real.log 1) + q546) + q494) _ q545
     have q548 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 8 : ℝ) :)
     have q549 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 7)
     have q550 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 7
     have q551 := HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
     have q552 := HeckeWeil.Money.NormLemma.tr _ _ _ q549 (HeckeWeil.Money.NormLemma.tr _ _ _ q550 q551)
     have q553 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 8) q552
     have q554 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q553) (HeckeWeil.Money.NormLemma.qp_inv 99999999 0)
     have q555 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q554
     have q556 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99999999)
     have q557 := HeckeWeil.Money.NormLemma.tr _ _ _ q548 (HeckeWeil.Money.NormLemma.tr _ _ _ q555 q556)
     have q558 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 8) q557
     have q559 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q45) q558
     have q560 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q559
     have q561 := HeckeWeil.Money.Translate.yes _ _ q560 (ParamV.y_small u)
     have q562 := HeckeWeil.Money.payLe _ _ _ _ _ _ q544 q547 (HeckeWeil.Money.DB.logPosLe _ _ q184 q561)
     have q563 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q526 q531 q532) (HeckeWeil.Money.stepLL _ _ _ q540 q562)
     have q564 := HeckeWeil.Money.payLeaf 81920000 40960000 (Real.log 1)
     have q565 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925063720000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q546 _ q564)
     let q566 := q272 + (q50 + q530)
     have q567 := HeckeWeil.Money.payLeft _ _ _ q566 _ (HeckeWeil.Money.payLeft _ _ _ q494 _ q565)
     let q568 := HeckeWeil.Money.scale 81920000 (Real.log 1) + q546
     have q569 := HeckeWeil.Money.payLeaf 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925063720000 81920000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q570 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095832064000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q569
     have q571 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1) _ q570
     have q572 := HeckeWeil.Money.payLeft _ _ _ q494 _ (HeckeWeil.Money.payLeft _ _ _ q568 _ q571)
     let q573 := HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925145640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q568
     let q574 := q573 + q494
     have q575 := HeckeWeil.Money.payScale 40960000 2
       (HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925063720000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q568 + q494 + q566) (q574 + q566) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q566 _ q572)
     have q576 := HeckeWeil.Money.payRight _ _ _ q272 _ (@HeckeWeil.Money.payRight 40960000 q530 _ q50 _ (@HeckeWeil.Money.payLeft 40960000 q228 _ _ _ (@HeckeWeil.Money.payLeft 40960000 _ _ _ _ q198)))
     have q577 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q575 (HeckeWeil.Money.payRight _ _ _ q574 _ q576)
     have q578 := HeckeWeil.Money.payLe _ _ _ _ _ _ q567 q577 (@HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ _ _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q208 2) HeckeWeil.Money.DB.onePos q219)
     have q579 := HeckeWeil.Money.payRight _ _ _ q272 _ (@HeckeWeil.Money.payRight 40960000 q54 _ q50 q52 (@HeckeWeil.Money.payLeft 40960000 q53 _ _ q52 (@HeckeWeil.Money.payRight 40960000 _ _ _ q52
       (HeckeWeil.Money.payLeaf 40960000 40960000 q52))))
     have q580 := HeckeWeil.Money.payRight _ _ _ q574 _ (@HeckeWeil.Money.payLeft 40960000 q272 _ q55 _ (@HeckeWeil.Money.payLeft 40960000 q260 q36 q271 _ (@HeckeWeil.Money.payLeft 40960000 _ q32 q35 _ q231)))
     have q581 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q574 _ q579) q580 (@HeckeWeil.Money.Bridge.cmpLe _ q51 q52 (HeckeWeil.Money.Bridge.right q51) _ q31 _ (HeckeWeil.Money.Bridge.right q31) q221 q255)
     have q582 := HeckeWeil.Money.payLeft _ _ _ (q36 + q271 + q55) _ (@HeckeWeil.Money.payRight 4096000000 _ q494 q573 q27 (@HeckeWeil.Money.payRight 4096000000 _ _ q280 q27 (@HeckeWeil.Money.payRight 4096000000 _ _ q24 q27
       (HeckeWeil.Money.payRight _ _ _ q284 _ q283))))
     have q583 := HeckeWeil.Money.payRight _ _ _ q36 _ (@HeckeWeil.Money.payRight 4096000000 _ _ q39 q43 (@HeckeWeil.Money.payRight 4096000000 _ q44 q42 q43 (@HeckeWeil.Money.payLeaf 0 4096000000 q43)))
     let q584 := q24 + (q284 + q28)
     have q585 := HeckeWeil.Money.payRight _ _ _ (q573 + (q280 + q584)) _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q583)
     have q591 := fun (q586 : 0 < q25) (q587 : 0 ≤ q22) => have q590 := (fun (q588 : q5 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q588 q587) q586 :); (HeckeWeil.Money.refuteLe _ _ q590 :)
     have q592 := HeckeWeil.Money.Translate.nn _ _ (HeckeWeil.Money.NormLemma.rr q3)
     have q593 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.oddSame q3 10) q592
     have q594 := HeckeWeil.Money.Translate.rdiv (Nat.cast 1) ((10 ^ 2 : ℝ) :)
     have q595 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 9) (HeckeWeil.Money.NormLemma.qp_nat 1)
     have q596 := HeckeWeil.Money.NormLemma.rpnat (HeckeWeil.Money.NormLemma.qp 9 0) 1
     have q597 := HeckeWeil.Money.NormLemma.tr _ _ _ q596 (HeckeWeil.Money.NormLemma.qp_pow 9 0 2 99 0 rfl)
     have q598 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q595 q597)
     have q599 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q598) (HeckeWeil.Money.NormLemma.qp_inv 99 0)
     have q600 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q599
     have q601 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 99)
     have q602 := HeckeWeil.Money.NormLemma.tr _ _ _ q594 (HeckeWeil.Money.NormLemma.tr _ _ _ q600 q601)
     have q603 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciT 1 2) q602
     have q604 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (@HeckeWeil.Money.NormLemma.tr _ _ q33 (@HeckeWeil.Money.NormLemma.co₂ _ q31 q31 _ _ (@HeckeWeil.Money.NormLemma.rr q31) (@HeckeWeil.Money.NormLemma.qp_nat 99))
       (@HeckeWeil.Money.NormLemma.ticomm q31 _)) q603
     have q605 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.ticomm s (ParamV.P u)) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q604)
     have q606 := HeckeWeil.Money.NormLemma.ticomm (ParamV.P u * s) q40
     have q607 := HeckeWeil.Money.Translate.rdiv q2 (@HPow.hPow ℝ ℝ ℝ _ (ParamV.L u) 0.01)
     have q608 := HeckeWeil.Money.NormLemma.tr _ (@HMul.hMul ℝ ℝ ℝ _ q2 (@Inv.inv ℝ _ (@HPow.hPow ℝ ℝ ℝ _ (q31 * 100) 0.01))) _ q607 (HeckeWeil.Money.NormLemma.tr _ _ _ q605 q606)
     have q609 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q608 (HeckeWeil.Money.NormLemma.rr (Nat.cast #e))
     have q610 := HeckeWeil.Money.NormLemma.tr _ _ _ q609 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass q40 _ _) (@HeckeWeil.Money.NormLemma.co₂ _ q40 q40 _ q15 (@HeckeWeil.Money.NormLemma.rr q40)
       (@HeckeWeil.Money.NormLemma.tiass _ s _)))
     have q611 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.rr q5) q610
     have q613 := HeckeWeil.Money.payLeft _ _ _ q584 _ (@HeckeWeil.Money.payRight 4096000000 q20 _ q14 q19 (@HeckeWeil.Money.payRight 4096000000 _ q202 q17 q19 (@HeckeWeil.Money.payLeaf 4096000000 4096000000 q19)))
     have q614 := HeckeWeil.Money.payLeft _ _ _ q56 _ (HeckeWeil.Money.payRight _ _ _ q573 _ q613)
     have q615 := HeckeWeil.Money.payLeaf 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972925145640000 4096000000 (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))
     have q616 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4095832064000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q615
     have q617 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1) _ q616
     let q618 := q21 + q584
     have q619 := HeckeWeil.Money.payLeft _ _ _ q618 _ (HeckeWeil.Money.payLeft _ _ _ q568 _ q617)
     let q620 := HeckeWeil.Money.scale 283923078676479999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999981234361664332 1 + (HeckeWeil.Money.scale 4095832064000000
       (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 409583206399999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999972929241640000
       (Real.log (HeckeWeil.Money.NormLemma.qp 1 0))) + q568
     have q621 := HeckeWeil.Money.payScale 4096000000 1 (q573 + q618 + q56) (q620 + q618 + q56) (Real.log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q56 _ q619)
     have q622 := HeckeWeil.Money.payRight _ _ _ q21 _ (@HeckeWeil.Money.payRight 4096000000 _ q29 q24 q26 (@HeckeWeil.Money.payLeft 4096000000 q284 _ q28 q26 (@HeckeWeil.Money.payLeaf 0 4096000000 q26)))
     have q623 := HeckeWeil.Money.payLeft _ _ _ q56 _ (HeckeWeil.Money.payRight _ _ _ q620 _ q622)
     have q628 := HeckeWeil.Money.payLeft _ _ _ q304 _ (HeckeWeil.Money.payLeaf 2 2 q292)
     have q629 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q293 + HeckeWeil.Money.scale 2 q18) _ q628
     have q630 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q293 + HeckeWeil.Money.scale 2 q18) _ (@HeckeWeil.Money.payRight 2 q304 _ q315 q25 (@HeckeWeil.Money.payLeaf 2 2 q25))
     let q632 := HeckeWeil.Money.scale 4 q25
     have q633 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q293) _ (HeckeWeil.Money.payLeaf 0 2 q18)
     have q634 := HeckeWeil.Money.payRight _ _ _ (q315 + q632) _ q633
     have q635 := HeckeWeil.Money.payRight _ _ _ (q315 + q632) _ (@HeckeWeil.Money.payLeft 2 _ _ q307 q293 (@HeckeWeil.Money.payLeaf 0 2 q293))
     let q637 := q297 + q632
     let q638 := HeckeWeil.Money.scale 2 q293
     let q639 := q638 + q307
     have q640 := HeckeWeil.Money.payScale 1 2 (q637 + q639) (q315 + q632 + q639) q292 (@HeckeWeil.Money.payLeft 2 _ _ _ q292 (@HeckeWeil.Money.payLeft 2 q297 q315 q632 q292 (HeckeWeil.Money.payLeaf 2 2 q292)))
     have q641 := HeckeWeil.Money.payRight _ _ _ q637 _ (@HeckeWeil.Money.payRight 1 q307 _ q638 q18 (HeckeWeil.Money.payLeaf 0 1 q18))
     let q642 := q638 + HeckeWeil.Money.scale 1 q18
     have q643 := HeckeWeil.Money.payScale 1 2 (q314 + q642) (q637 + q642) q25 (@HeckeWeil.Money.payLeft 2 q314 q637 _ q25 (@HeckeWeil.Money.payRight 2 q304 q632 q297 q25 (@HeckeWeil.Money.payLeaf 2 2 q25)))
     have q648 := fun (q624 : q293 = q293) (q625 : q18 < q293) (q626 : q297 < q18) => have q631 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ q314 q293 (@HeckeWeil.Money.payLeft 2 _ _ _ q293
       (@HeckeWeil.Money.payLeaf 0 2 q293))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q629 q630) (HeckeWeil.Money.weakenEq _ _ q624) :); have q636 := (HeckeWeil.Money.stepLT _ _ _ q631 (HeckeWeil.Money.payLt _ _ _ _ _ _ q634 q635 q625) :);
       have q647 := (fun (q627 : q304 < q18) => have q644 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q643 (@HeckeWeil.Money.payRight 1 q642 _ q314 q18 (@HeckeWeil.Money.payRight 1 _ _ q638 q18 (@HeckeWeil.Money.payLeaf 1 1 q18))) q627 :);
       have q645 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q640 q641 q626) q644 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q636 q645) :) :); (HeckeWeil.Money.refuteLt _ _ q647 :)
     have q656 := fun (q1 : (¬Nat.cast #e * (q2 / q4) + q4 * q5 ≤ Nat.cast #e * (q2 / q3 ^ 20) :)) => have q341 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q340 q1) :); have q491 := (HeckeWeil.Money.protectCut _ q322
       (HeckeWeil.Money.NormLemma.rr q293) q341 (HeckeWeil.Money.DB.mulPP _ _ q342 q195) q490 :); have q492 := (HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q491) :); have q493 := (HeckeWeil.Money.payLe _ _ _ _ _ _
       (HeckeWeil.Money.payLeft _ _ _ q273 _ q282) q289 q492 :); have q519 := (HeckeWeil.Money.stepLT _ _ _ q493 (HeckeWeil.Money.stepTT _ _ _ q506 q518) :); have q612 := (HeckeWeil.Money.DB.logPosLe _ _
       (HeckeWeil.Money.protectCut _ q591 q491 q593) (HeckeWeil.Money.Translate.yes _ _ q611 h) :); have q649 := (HeckeWeil.Money.protectCut _ q648 (HeckeWeil.Money.NormLemma.rr q293) q341 q490 :);
       have q650 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q18) _ q304 _ (@HeckeWeil.Money.Bridge.dyadic _ q25 q26 (@HeckeWeil.Money.Bridge.right q25) 1) (HeckeWeil.Money.DB.mulPP _ _ q185 q195) q649 :);
       have q651 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q614 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q621 q623) q650 :); have q652 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q582 q585 q612) q651 :);
       have q653 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q578 q581) q652 :); have q654 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q279 q519) (HeckeWeil.Money.stepLL _ _ _ q563 q653) :);
       (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q225 q654) :)
     exact Classical.byContradiction q656)

end Assembly
end OAI.NumberTheory.ShaFiniteness
