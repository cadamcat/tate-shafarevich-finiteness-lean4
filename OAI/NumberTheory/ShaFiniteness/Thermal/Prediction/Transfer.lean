-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Prediction.Signal
public import OAI.NumberTheory.ShaFiniteness.Thermal.Prediction.Cohere

/-!
## Transfer to endpoint regret

Use scale one to read endpoints (at cost O(θ) plus tangent loss), the
last scale to pay the charge for one-endpoint submodularity (which
involves a factor N). Coherence bridges the two.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame
open OAI.NumberTheory.HeckeWeil.AR Real Filter MeasureTheory
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}
  (r : Frame D) (n : ℕ) {c z : ℝ}

lemma premium_le (z) :
    (𝔼 i, r.premium (some i) z) ≤ r.call 1 z + 2 * θ p * M p := by
  unfold premium
  rw [← E_run, call, ← r.E_const (2 * θ p * M p), ← Read.add]
  refine r.E.mono fun w => max_le ?_ (add_nonneg (le_max_right ..)
    (mul_pos (mul_pos two_pos (θ_pos p)) (M_pos p)).le)
  refine le_trans ?_ (add_le_add_left (le_max_left (D.switch 1 w - z) 0) _)
  rw [Input.switch]
  have := θ_pos p
  linear_combination θ p * (D.X_bound w).2 + θ p * (D.R_bound w).1 -
    D.X w * ρ_add_θ p

lemma voices_lip (hc : 0 < c) (x y) :
    |r.voices n c x - r.voices n c y| ≤ M p * (r.ν none).d1 x y := by
  rw [voices, voices, ← Finset.expect_sub_distrib]
  refine (Finset.abs_expect_le _ _).trans ?_
  refine (avg_le fun i => r.P_lip n (some i) hc x y).trans_eq ?_
  simp only [← Finset.mul_expect, Val.d1_eq_sub, Finset.expect_sub_distrib, ν_avg]

lemma voices_cap (hc : 0 < c) (x) : |r.voices n c x| ≤ M p := by
  have h := r.voices_lip n hc x ⊥
  rw [voices_bot, sub_zero, Val.d1_of_ge _ bot_le, ν_bot, sub_zero] at h
  exact h.trans (mul_le_of_le_one_right (M_pos p).le (r.ν_root_le x))

lemma root_cap (hc : 0 < c) (x) : |r.P n none c x| ≤ M p :=
  (r.P_bound n none hc x).trans (mul_le_of_le_one_right (M_pos p).le (r.ν_root_le x))

lemma charge_le (hc : 0 < c) (hz : z ∈ strip p) (x) :
    r.h x ≤ c * (r.Q n c 1 z x + 3 * M p) := by
  rw [← div_le_iff₀' hc, Q, H, one_mul, one_mul]
  have h := (mul_le_mul_of_nonneg_right hz.1 (r.ν_nn none x)).trans'
    (mul_le_mul_of_nonpos_left (r.ν_root_le x) (neg_nonpos.mpr (mul_pos two_pos (M_pos p)).le))
  have := ρ_pos p
  have := θ_pos p
  linear_combination ρ p * (abs_le.mp (r.voices_cap n hc x)).2 +
    θ p * (abs_le.mp (r.root_cap n hc x)).2 + h + r.call_nn 1 z + M p * ρ_add_θ p

variable [Nonempty ι]

lemma transfer (hc : 0 < c) (hz : z ∈ strip p) (x y) :
    r.penalty n z y ≤
      r.Q n 1 1 z x + 4 * θ p * M p + 3 * M p * (r.ν none).d1 x y +
      (N ι / ρ p * c) * (r.Q n c 1 z y + 3 * M p) := by
  have err : z * (r.ν none y - r.ν none x) ≤ 2 * M p * (r.ν none).d1 x y := by
    apply (le_abs_self _).trans
    rw [abs_mul, abs_sub_comm]
    exact mul_le_mul (abs_le.mpr hz) ((r.ν none).abs_sub_le_d1 x y) (abs_nonneg _)
      (mul_pos two_pos (M_pos p)).le
  rw [penalty_eq, Q, H, div_one, one_mul, one_mul]
  have := N_pos ι
  have := ρ_pos p
  have := θ_pos p
  linear_combination err + r.h_nn x +
    (N ι / ρ p) * r.charge_le n hc hz y + r.premium_le z +
    (abs_le.mp (r.voices_lip n one_pos x y)).2 +
    θ p * (abs_le.mp (r.voices_cap n one_pos x)).1 +
    θ p * (abs_le.mp (r.root_cap n one_pos x)).2 +
    r.voices n 1 x * ρ_add_θ p

private def pad (p : Param) (c : ℝ) := (strip p).indicator (fun _ => c)

omit [FlagTheory] in
private lemma int_pad (p : Param) (c) : Integrable (pad p c) :=
  (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)

omit [FlagTheory] in
private lemma pad_eq (p : Param) (c) : (∫ z, pad p c z) = 4 * M p * c := by
  rw [pad, integral_indicator measurableSet_Icc, strip_const]

lemma transfer_track (hc : 0 < c) (X) {Y} (b : Boxed p Y) :
    (∫ z, r.penalty n z (Y z)) ≤
      r.loss n X 1 1 + 4*M p * (4 * θ p * M p) + 3 * M p * error (r.ν none) X Y +
      (N ι / ρ p * c) * (r.loss n Y c 1 + 4*M p * (3 * M p)) := by
  have x := (r.Q_sorts n one_pos one_pos).integrable X
  have y := (r.Q_sorts n hc one_pos).integrable Y
  have d := (int_error (r.ν none) X Y).const_mul (3*M p)
  unfold loss error
  rw [← pad_eq, ← pad_eq, ← integral_add x (int_pad ..), ← integral_add y (int_pad ..),
    ← integral_const_mul, ← integral_add (x.fun_add (int_pad ..)) d, ← integral_const_mul,
    ← integral_add ((x.fun_add (int_pad ..)).fun_add d) ((y.fun_add (int_pad ..)).const_mul _)]
  refine integral_mono (r.int_penalty n Y) (((x.fun_add (int_pad ..)).fun_add d).fun_add
    ((y.fun_add (int_pad ..)).const_mul _)) ?_
  intro z
  by_cases hz : z ∈ strip p
  · simpa [pad, hz] using r.transfer n hc hz (X z) (Y z)
  · simp only [penalty_out _ _ b hz, Q_out _ _ b hc hz, pad, Set.indicator_of_notMem hz,
      add_zero, mul_zero]
    exact add_nonneg (r.Q_nn n one_pos one_pos ..)
      (mul_nonneg (by have := M_pos p; positivity) ((r.ν none).d1_nonneg ..))

include r in
set_option maxHeartbeats 4000000 in
lemma tiny_scale : N ι * scale (steps p) ≤ 1 / p.P^100 := by
  have := p.P_pos
  rw [← log_le_log_iff (mul_pos (N_pos ι) (scale_pos _)) (by positivity),
    log_mul (N_pos ι).ne' (scale_pos _).ne', one_div, log_inv, log_pow,
    scale, log_pow, one_div, log_inv, mul_neg, ← sub_eq_add_neg, sub_le_comm, sub_neg_eq_add]
  refine (add_le_add_left r.logN _).trans ?_
  (set_option backward.isDefEq.respectTransparency false in
   let q2 := Param.P p ^ 105 + Nat.cast 100 * log (Param.P p)
   let q3 : ℝ := Nat.cast (Param.r p)
   let q4 := q3 ^ 100
   let q5 := log q4
   have q6 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985547561340370593673629900010618683699861705670000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1100000 q5)
   have q7 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999999999999999999999999999999999999999999999999999989981498756023870656197384843977510030226879980684 1) _ q6
   let q8 := q4 ^ 110
   let q9 := log q8
   let q10 := HeckeWeil.Money.scale 10000 q9
   let q11 := HeckeWeil.Money.scale 17014118346046923173168730371588410572800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17014118346046923173168730371588410572810000
     (log 1) + (q10 + HeckeWeil.Money.scale 17014118346046923173168730371588410572810000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q12 := -q8
   let q13 : ℝ := Int.cast ⌊q12⌋
   let q14 := -q13
   let q15 := max q14 0
   let q16 := log (HeckeWeil.Money.NormLemma.qp 1 0) * q15
   let q17 := log q16
   let q18 := HeckeWeil.Money.scale 10000 q17
   let q19 := log q15
   let q20 := HeckeWeil.Money.scale 10000 q19
   let q21 := q4 ^ 105
   let q22 := log q21
   let q23 := log q5
   let q24 := HeckeWeil.Money.scale 17014118346046923173168730371588410572800000 q23
   let q25 := Nat.cast p.t * log (HeckeWeil.Money.NormLemma.qp 1 0)
   let q26 := log q25
   let q27 := HeckeWeil.Money.scale 17014118346046923173168730371588410572800000 q26
   let q28 := q24 + q27
   let q29 := log (Nat.cast p.t)
   let q30 := HeckeWeil.Money.scale 17014118346046923173168730371588410572800000 q29
   let q31 := q30 + HeckeWeil.Money.scale 17014118346046923173168730371588410572800000 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q32 := q28 + q31
   let q33 := q18 + (q20 + HeckeWeil.Money.scale 10000 q22) + q32
   have q34 := HeckeWeil.Money.payLeft _ _ _ q33 _ (HeckeWeil.Money.payLeft _ _ _ q11 _ q7)
   let q35 := HeckeWeil.Money.scale 0 q5
   let q36 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999999999999999999999999999999999999999999999999999989981498756023870656197384843977510030226879980684 1 + (q35 + HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985547561340370593673629900010618683699861705670000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q37 := HeckeWeil.Money.scale 1100000 q5
   let q38 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999999999999999999999999999999999999999999999999999989981498756023870656197384843977510030226879980684 1 + (q37 + HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985547561340370593673629900010618683699861705670000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q11
   have q39 := HeckeWeil.Money.payScale 10000 110 (q36 + q11 + q33) (q38 + q33) q5 q34
   have q40 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572810000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 10000 10000 q9)
   have q41 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17014118346046923173168730371588410572810000 (log 1)) _ q40
   have q42 := HeckeWeil.Money.payLeft _ _ _ q33 _ (HeckeWeil.Money.payRight _ _ _ q36 _ q41)
   have q43 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q4 110)
   have q44 := HeckeWeil.Money.payRight _ _ _ q20 _ (HeckeWeil.Money.payLeaf 0 10000 q22)
   have q45 := HeckeWeil.Money.payLeft _ _ _ q32 _ (HeckeWeil.Money.payRight _ _ _ q18 _ q44)
   let q46 := HeckeWeil.Money.scale 20000 q9
   let q47 := q46 + HeckeWeil.Money.scale 17014118346046923173168730371588410572810000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q48 := HeckeWeil.Money.scale 17014118346046923173168730371588410572800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17014118346046923173168730371588410572810000 (log 1) + q47
   let q49 := q36 + q48
   have q50 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985547561340370593673629900010618683699861705670000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 1050000 q5)
   have q51 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999999999999999999999999999999999999999999999999999989981498756023870656197384843977510030226879980684 1) _ q50
   let q52 := HeckeWeil.Money.scale 0 q22
   let q53 := q20 + q52
   let q54 := q18 + q53
   let q55 := q54 + q32
   have q56 := HeckeWeil.Money.payLeft _ _ _ q55 _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q51)
   let q57 := HeckeWeil.Money.scale 1050000 q5
   let q58 := q57 + HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985547561340370593673629900010618683699861705670000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q59 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999999999999999999999999999999999999999999999999999989981498756023870656197384843977510030226879980684 1 + q58 + q48 + q55
   have q60 := HeckeWeil.Money.payScale 10000 105 (q49 + q55) q59 q5 q56
   have q61 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q4 105)
   have q62 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q49 _ q45) q60 q61
   have q63 := HeckeWeil.Money.payLeaf 1179248542564512245132324702054792736800767999999999999999999999999999999999999999999999999999999989981498756023870656197384843977510030226879980684 170141183460469231731687303715884105728000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q64 := HeckeWeil.Money.payLeft _ _ _ q48 _ (HeckeWeil.Money.payLeft _ _ _ q58 _ q63)
   let q65 := HeckeWeil.Money.scale 1179248542564512245132324702054792736800767999999999999999999999999999999999999999999999999999999989981498756023870656197384843977510030226879980684 1 + q58
   let q66 := q65 + q48
   let q67 := q66 + q55
   have q68 := HeckeWeil.Money.payScale 17014118346046923173168730371588410572800000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q67 q59 1 (HeckeWeil.Money.payLeft _ _ _ q55 _ q64)
   have q69 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572800000 17014118346046923173168730371588410572800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q70 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572810000 (log 1)) _ q69
   have q71 := HeckeWeil.Money.payRight _ _ _ q65 _ (HeckeWeil.Money.payLeft _ _ _ q47 _ q70)
   have q72 := HeckeWeil.Money.payScale 17014118346046923173168730371588410572800000 1 q67 (q65 + (HeckeWeil.Money.scale 34028236692093846346337460743176821145600000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17014118346046923173168730371588410572810000 (log 1) + q47) + q55)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q55 _ q71)
   have q73 := HeckeWeil.Money.payLe _ _ _ _ _ _ q68 q72 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q74 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q39 q42 q43) (HeckeWeil.Money.stepLL _ _ _ q62 q73)
   have q75 := HeckeWeil.Money.payRight _ _ _ q54 _ (@HeckeWeil.Money.payRight 17014118346046923173168730371588410572800000 q31 _ q28 _ (@HeckeWeil.Money.payRight 17014118346046923173168730371588410572800000 _ _ q30 _
     (@HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572800000 17014118346046923173168730371588410572800000 _)))
   have q76 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q55 _ q71) (HeckeWeil.Money.payRight _ _ _ q66 _ q75) (@HeckeWeil.Money.flipEq _ _ (@log_exp _))
   have q77 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572810000 17014118346046923173168730371588410572810000 (log 1)
   have q78 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q77
   have q79 := HeckeWeil.Money.payRight _ _ _ q65 _ (HeckeWeil.Money.payLeft _ _ _ q47 _ q78)
   let q80 := q28 + (q30 + HeckeWeil.Money.scale 34028236692093846346337460743176821145600000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   have q81 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 17014118346046923173168730371588410572810000 _) (HeckeWeil.Money.payLeft _ _ _ (q54 + q80) _ q79) (HeckeWeil.Money.flipEq _ _ log_one)
   have q82 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572800000 10000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q83 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34028236692093846346337460743176821145620000 (log 1)) _
     (HeckeWeil.Money.payRight _ _ _ q46 _ q82)
   let q84 := HeckeWeil.Money.scale 0 q19
   let q85 := q84 + q52
   have q86 := HeckeWeil.Money.payLeft _ _ _ (q18 + q85 + q80) _ (HeckeWeil.Money.payRight _ _ _ q65 _ q83)
   have q87 := HeckeWeil.Money.payLeft _ _ _ q52 _ (HeckeWeil.Money.payLeaf 0 10000 q19)
   have q88 := HeckeWeil.Money.payLeft _ _ _ q80 _ (HeckeWeil.Money.payRight _ _ _ q18 _ q87)
   have q89 := HeckeWeil.Money.payRight _ _ _ (q65 + (HeckeWeil.Money.scale 17014118346046923173168730371588410572800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34028236692093846346337460743176821145620000 (log 1) + q47)) _ q88
   have q90 := HeckeWeil.Money.payRight _ _ _ (q65 + (HeckeWeil.Money.scale 17014118346046923173168730371588410572800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34028236692093846346337460743176821145620000
     (log 1) + (q46 + HeckeWeil.Money.scale 17014118346046923173168730371588410572800000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))))) _ (@HeckeWeil.Money.payLeft 10000 _ _ q80 q17 (@HeckeWeil.Money.payLeft 10000 q18 _ q85 q17
     (@HeckeWeil.Money.payLeaf 10000 10000 q17)))
   have q99 := fun (q91 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q92 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
     have q94 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _
     (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q91 :); have q95 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _ (@HeckeWeil.Money.payRight 69310000 _ _ _ _
     (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q92 :); have q98 := (fun (q93 : log
     (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q96 := (HeckeWeil.Money.stepTL _ _ _ q95 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 10000 _))
     (@HeckeWeil.Money.payZero 10000 _) q93) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q94 q96) :) :); (HeckeWeil.Money.refuteLe _ _ q98 :)
   have q100 := HeckeWeil.Money.protectCut _ q99 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   let q107 := HeckeWeil.Money.scale 0 q12
   have q108 := HeckeWeil.Money.payLeft _ _ _ q107 _ (HeckeWeil.Money.payLeaf 0 1 q8)
   let q109 := HeckeWeil.Money.scale 1 q13
   let q110 := HeckeWeil.Money.scale 1 q14
   let q111 := HeckeWeil.Money.scale 1 q15
   let q112 := q110 + q111
   have q113 := HeckeWeil.Money.payLeft _ _ _ (q109 + q112) _ q108
   have q115 := HeckeWeil.Money.payLeft _ _ _ q112 _ (HeckeWeil.Money.payLeaf 1 1 q13)
   let q116 := HeckeWeil.Money.scale 0 q8
   let q117 := q116 + q107
   have q118 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q117 _ q115)
   have q119 := HeckeWeil.Money.payLeft _ _ _ q111 _ (HeckeWeil.Money.payLeaf 1 1 q14)
   have q120 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q13) _ q119
   let q122 := HeckeWeil.Money.scale 2 q14 + q111
   have q123 := HeckeWeil.Money.payLeft _ _ _ q122 _ (HeckeWeil.Money.payLeaf 1 1 q13)
   have q124 := HeckeWeil.Money.payRight _ _ _ q116 _ (HeckeWeil.Money.payLeaf 0 1 q12)
   have q125 := HeckeWeil.Money.payLeft _ _ _ (q109 + q122) _ q124
   have q128 := HeckeWeil.Money.payRight _ _ _ q110 _ (HeckeWeil.Money.payLeaf 1 1 q15)
   let q129 := HeckeWeil.Money.scale 1 q12
   let q130 := q116 + q129
   have q131 := HeckeWeil.Money.payRight _ _ _ q130 _ (HeckeWeil.Money.payRight _ _ _ q109 _ q128)
   have q136 := fun (q101 : q12 = q12) (q102 : q14 = q14) (q103 : q13 ≤ q12) (q104 : q14 ≤ q15) (q105 : 0 < q8) => have q114 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ _ q12 (@HeckeWeil.Money.payRight 1 _ _ _ q12
     (@HeckeWeil.Money.payLeaf 0 1 q12))) (HeckeWeil.Money.payNeg _ _ _ _ q113) (HeckeWeil.Money.weakenEq _ _ q101) :); have q121 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q118 (HeckeWeil.Money.payRight _ _ _ q117 _ q120)
     (HeckeWeil.Money.flipEq _ _ q102) :); have q126 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q117 _ q123) q125 q103 :); have q127 := (HeckeWeil.Money.stepLL _ _ _ q114
     (HeckeWeil.Money.stepLL _ _ _ q121 q126) :); have q132 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 1 _ _ _ q14 (@HeckeWeil.Money.payRight 1 q112 q122 q109 q14 q119)) q131 q104 :); have q135 := (fun
     (q106 : q15 ≤ 0) => have q133 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 0 _ _ _ _ q8 (@HeckeWeil.Money.payZero 1 _) (@HeckeWeil.Money.payLeft 1 q130 _ _ q8 (@HeckeWeil.Money.payLeft 1 q116 _ q129 q8
     (HeckeWeil.Money.payLeaf 0 1 q8))) q105) (@HeckeWeil.Money.payLe 1 _ _ _ q15 _ (@HeckeWeil.Money.payRight 1 _ _ _ q15 (HeckeWeil.Money.payRight _ _ _ q109 _ q128)) (@HeckeWeil.Money.payZero 1 _) q106) :);
     have q134 := (HeckeWeil.Money.stepLT _ _ _ q127 (HeckeWeil.Money.stepLT _ _ _ q132 q133) :); (HeckeWeil.Money.crash _ q134 :) :); (HeckeWeil.Money.refuteLe _ _ q135 :)
   have q137 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q138 := HeckeWeil.Money.NormLemma.tr _ _ _ q137 (HeckeWeil.Money.NormLemma.rpnat q3 99)
   have q139 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q138
   have q140 := HeckeWeil.Money.Translate.r_lt _ (Param.P p) _ _ (HeckeWeil.Money.NormLemma.rr 0) q139
   have q141 := HeckeWeil.Money.DB.evenPos _ 110 (HeckeWeil.Money.Translate.yes _ _ q140 this)
   have q142 := HeckeWeil.Money.protectCut _ q136 (HeckeWeil.Money.NormLemma.rr q12) (HeckeWeil.Money.NormLemma.rr q14) (HeckeWeil.Money.DB.floorA q12) (HeckeWeil.Money.DB.maxA q14 0) q141
   have q143 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q100 q142)
   have q144 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q86 q89) q90 (HeckeWeil.Money.flipEq _ _ q143)
   have q145 := HeckeWeil.Money.payLeaf 0 17014118346046923173168730371588410572800000 q29
   have q146 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 34028236692093846346337460743176821145600000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q145
   let q147 := HeckeWeil.Money.scale 20000 q17
   let q148 := q147 + q85
   have q149 := HeckeWeil.Money.payRight _ _ _ q148 _ (HeckeWeil.Money.payRight _ _ _ q28 _ q146)
   let q150 := HeckeWeil.Money.scale 17014118346046923173168730371588410572800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34028236692093846346337460743176821145620000
     (log 1) + (q46 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q151 := q65 + q150
   have q152 := HeckeWeil.Money.payLeaf 0 17014118346046923173168730371588410572800000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q153 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34028236692093846346337460743176821145620000 (log 1)) _
     (HeckeWeil.Money.payRight _ _ _ q46 _ q152)
   have q154 := HeckeWeil.Money.payLeft _ _ _ (q148 + q80) _ (HeckeWeil.Money.payRight _ _ _ q65 _ q153)
   have q155 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q151 _ q149) q154
   let q156 := HeckeWeil.Money.scale 0 q29
   let q157 := q156 + HeckeWeil.Money.scale 34028236692093846346337460743176821145600000 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q158 := HeckeWeil.Money.payLeft _ _ _ q157 _ (@HeckeWeil.Money.payRight 17014118346046923173168730371588410572800000 q27 _ q24 q26
     (@HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572800000 17014118346046923173168730371588410572800000 q26))
   have q159 := HeckeWeil.Money.payRight _ _ _ q151 _ (HeckeWeil.Money.payRight _ _ _ q148 _ q158)
   have q160 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q161 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q162 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q161
   have q163 := HeckeWeil.Money.NormLemma.tr _ _ _ q162 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q164 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q163
   have q165 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ q164) (HeckeWeil.Money.NormLemma.rr (Nat.cast p.t))
   have q166 := HeckeWeil.Money.Translate.yes _ _ q165 (Param.t_big p)
   have q167 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q166) q100
   have q168 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q167)
   have q169 := HeckeWeil.Money.stepLL _ _ _ q144 (HeckeWeil.Money.payLe _ _ _ _ _ _ q155 q159 q168)
   have q170 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q76 q81) q169
   let q171 := q24 + HeckeWeil.Money.scale 34028236692093846346337460743176821145600000 q26
   let q172 := q148 + (q171 + q157)
   have q173 := HeckeWeil.Money.payLeft _ _ _ q172 _ (@HeckeWeil.Money.payLeft 1179248542564512245132324702054792736800767999999999999999999999999999999999999999999999999999999989981481741905524609274211675247138441816307180684 _ q65 q150 _
     (@HeckeWeil.Money.payLeft 1179248542564512245132324702054792736800767999999999999999999999999999999999999999999999999999999989981481741905524609274211675247138441816307180684 _ _ q58 _
     (@HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572800000 1179248542564512245132324702054792736800767999999999999999999999999999999999999999999999999999999989981481741905524609274211675247138441816307180684 _)))
   let q174 := HeckeWeil.Money.scale 17014118346046923173168730371588410572800000 1 + q58 + q150 + q172
   have q175 := HeckeWeil.Money.payScale 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998554534950498560757361738807567037720648724164 6931 q174 (q151 + q172) 1 q173
   have q176 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985547561340370593673629900010618683699861705670000 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545349504985607573617388075670377206487241640000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q177 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572800000 1) _ (HeckeWeil.Money.payRight _ _ _ q57 _ q176)
   have q178 := HeckeWeil.Money.payLeft _ _ _ q172 _ (HeckeWeil.Money.payLeft _ _ _ q150 _ q177)
   let q179 := HeckeWeil.Money.scale 17014118346046923173168730371588410572800000 1 + (q57 + HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999971092910845356201247247288086289060906348947310000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q150 + q172
   have q180 := HeckeWeil.Money.payScale 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998554534950498560757361738807567037720648724164 10000 q174 q179 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q178
   have q181 := HeckeWeil.Money.payLt _ _ _ _ _ _ q175 q180 HeckeWeil.Money.LogConst.lower
   have q182 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545451589695683855156427088052606736950678440000 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985547459255660517392090860998236454169398268870000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q183 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572800000 1) _ (HeckeWeil.Money.payRight _ _ _ q57 _ q182)
   have q184 := HeckeWeil.Money.payLeft _ _ _ q172 _ (HeckeWeil.Money.payLeft _ _ _ q150 _ q183)
   let q185 := q57 + HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545451589695683855156427088052606736950678440000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q186 := HeckeWeil.Money.scale 17014118346046923173168730371588410572800000 1 + q185 + q150 + q172
   have q187 := HeckeWeil.Money.payScale 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998554745925566051739209086099823645416939826887 10000 q186 q179 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q184
   have q188 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572800000 1179418683747972714364056389358508620906495999999999999999999999999999999999999999999999999999999989981498756023870656197384843977510030226879980684 1
   have q189 := HeckeWeil.Money.payLeft _ _ _ q150 _ (HeckeWeil.Money.payLeft _ _ _ q185 _ q188)
   let q190 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999999999999999999999999999999999999999999999999999989981515770142216703120558012707881618637452780684 1 + q185 + q150
   have q191 := HeckeWeil.Money.payScale 170141183460469231731687303715884105727999999999999999999999999999999999999999999999999999999999998554745925566051739209086099823645416939826887 6932 q186 (q190 + q172) 1
     (HeckeWeil.Money.payLeft _ _ _ q172 _ q189)
   have q192 := HeckeWeil.Money.payLt _ _ _ _ _ _ q187 q191 HeckeWeil.Money.LogConst.upper
   have q193 := HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572800000 17014118346046923173168730371588410572800000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q194 := HeckeWeil.Money.payRight _ _ _ q171 _ (HeckeWeil.Money.payRight _ _ _ q156 _ q193)
   have q195 := HeckeWeil.Money.payRight _ _ _ q190 _ (HeckeWeil.Money.payRight _ _ _ q148 _ q194)
   have q196 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572800000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q145
   have q197 := HeckeWeil.Money.payRight _ _ _ q148 _ (HeckeWeil.Money.payRight _ _ _ q171 _ q196)
   have q198 := HeckeWeil.Money.payLe _ _ _ _ _ _ q195 (HeckeWeil.Money.payRight _ _ _ q190 _ q197) (@HeckeWeil.Money.DB.logPosLe _ _ (@exp_pos _) q166)
   have q199 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545349504985607573617388075670377206487241640000 102084710076281539039012382229530463436800000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q200 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999999999999999999999999999999999999999999999999999989981515770142216703120558012707881618637452780684 1) _
     (HeckeWeil.Money.payRight _ _ _ q57 _ q199)
   let q201 := q148 + q32
   have q202 := HeckeWeil.Money.payLeft _ _ _ q201 _ (HeckeWeil.Money.payLeft _ _ _ q150 _ q200)
   let q203 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999999999999999999999999999999999999999999999999999989981515770142216703120558012707881618637452780684 1 + (q57 + HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545349504985607573617388075670377206487241640000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q204 := q203 + q150
   have q205 := HeckeWeil.Money.payScale 17014118346046923173168730371588410572800000 6 (q204 + q201) (q190 + q201) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q202
   have q206 := HeckeWeil.Money.payLeft _ _ _ q31 _ (@HeckeWeil.Money.payRight 17014118346046923173168730371588410572800000 q27 _ q24 q26
     (@HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572800000 17014118346046923173168730371588410572800000 q26))
   have q207 := HeckeWeil.Money.payRight _ _ _ q190 _ (HeckeWeil.Money.payRight _ _ _ q148 _ q206)
   have q208 := HeckeWeil.Money.payRight _ _ _ q148 _ (@HeckeWeil.Money.payLeft 17014118346046923173168730371588410572800000 q28 _ q31 q23 (@HeckeWeil.Money.payLeft 17014118346046923173168730371588410572800000 q24 _ q27 q23
     (@HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572800000 17014118346046923173168730371588410572800000 q23)))
   let q210 := log q3
   let q211 := HeckeWeil.Money.scale 100 q210
   let q213 := log (HPow.hPow (β := ℝ) (HeckeWeil.Money.NormLemma.qp (nat_lit 1) (nat_lit 0)) (Nat.cast p.t))
   let q217 := HeckeWeil.Money.scale 64 q25
   let q218 := HeckeWeil.Money.scale 1 q5 + HeckeWeil.Money.scale 100 q25
   let q219 := HeckeWeil.Money.scale 0 q210
   let q220 := HeckeWeil.Money.scale 100 q213
   let q221 := q219 + q220
   let q222 := q211 + q220
   let q223 := q218 + q222
   have q224 := HeckeWeil.Money.payScale 1 100 (q218 + q221) q223 q210 (@HeckeWeil.Money.payRight 100 _ _ _ q210 (@HeckeWeil.Money.payLeft 100 _ q211 _ q210 (@HeckeWeil.Money.payLeaf 0 100 q210)))
   let q226 := HeckeWeil.Money.scale 2 q5
   have q227 := HeckeWeil.Money.payRight _ _ _ q226 _ (HeckeWeil.Money.payLeaf 0 100 q25)
   have q228 := HeckeWeil.Money.payRight _ _ _ q219 _ (HeckeWeil.Money.payLeaf 100 100 q213)
   let q229 := HeckeWeil.Money.scale 0 q25
   let q230 := q226 + q229
   have q232 := HeckeWeil.Money.payLeft _ _ _ q220 _ (HeckeWeil.Money.payLeaf 0 100 q210)
   have q234 := HeckeWeil.Money.payRight _ _ _ q226 _ (HeckeWeil.Money.payLeaf 0 36 q25)
   have q236 := HeckeWeil.Money.payScale 1 64 (HeckeWeil.Money.scale 1 q5 + HeckeWeil.Money.scale 36 q25 + q222) q223 q25 (@HeckeWeil.Money.payLeft 64 _ q218 q222 q25 (@HeckeWeil.Money.payRight 64 _ _ _ q25
     (@HeckeWeil.Money.payLeaf 36 64 q25)))
   have q241 := fun (q209 : q5 = q211) (q212 : q213 = q25) (q214 : q213 ≤ q210) (q215 : 0 < q25) => have q225 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q224 (@HeckeWeil.Money.payLeft 1 q218 _ q221 q5 (@HeckeWeil.Money.payLeft 1 _ _ _ q5
     (@HeckeWeil.Money.payLeaf 1 1 q5))) (HeckeWeil.Money.flipEq _ _ q209) :); have q231 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q221 _ q227) (HeckeWeil.Money.payRight _ _ _ q230 _ q228)
     (HeckeWeil.Money.flipEq _ _ q212) :); have q233 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q230 _ q228) (HeckeWeil.Money.payRight _ _ _ q230 _ q232) q214 :); have q235 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (HeckeWeil.Money.payZero 36 (q230 + q222)) (HeckeWeil.Money.payLeft _ _ _ q222 _ q234) q215 :); have q240 := (fun (q216 : q5 ≤ q217) => have q237 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 1 _ _ q222 q5
     (@HeckeWeil.Money.payLeft 1 _ q226 _ q5 (@HeckeWeil.Money.payLeaf 1 1 q5))) q236 q216 :); have q238 := (HeckeWeil.Money.stepLT _ _ _ q233 (HeckeWeil.Money.stepTL _ _ _ q235 q237) :); have q239 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q225 q231) q238 :); (HeckeWeil.Money.crash _ q239 :) :); (HeckeWeil.Money.refuteLe _ _ q240 :)
   have q242 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q243 := HeckeWeil.Money.DB.rpLog _ _ _ (HeckeWeil.Money.NormLemma.rr q25) q242
   have q244 := HeckeWeil.Money.DB.rpPos _ (Nat.cast p.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q245 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast p.t))
   have q246 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q245
   have q247 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q246
   have q248 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q247
   have q249 := HeckeWeil.Money.Translate.yes _ _ q248 (Param.r_eq p)
   have q250 := HeckeWeil.Money.DB.logPosLe _ _ q244 (HeckeWeil.Money.flipEq _ _ q249)
   have q251 := HeckeWeil.Money.protectCut _ q241 (HeckeWeil.Money.DB.powLog q3 100) q243 q250 q167
   have q252 := HeckeWeil.Money.Bridge.cmpLt _ q217 _ (@HeckeWeil.Money.Bridge.dyadic _ q25 q26 (@HeckeWeil.Money.Bridge.right q25) 6) _ _ _ (HeckeWeil.Money.Bridge.right q5) q167 q251
   have q253 := HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q205 q207) (HeckeWeil.Money.payRight _ _ _ q204 _ q208) q252
   have q254 := HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q181 q192) (HeckeWeil.Money.stepLT _ _ _ q198 q253)
   let q255 := HeckeWeil.Money.scale 34028236692093846346337460743176821145600000 q23 + q27 + q31
   have q256 := HeckeWeil.Money.payLeft _ _ _ (q148 + q255) _ (@HeckeWeil.Money.payRight 10000 _ q150 q203 q9 (@HeckeWeil.Money.payRight 10000 _ _ _ q9 (@HeckeWeil.Money.payLeft 10000 q10 q46 _ q9 (HeckeWeil.Money.payLeaf 10000 10000 q9))))
   have q267 := fun (q257 : q12 = q12) (q258 : q14 = q14) (q259 : q13 ≤ q12) (q260 : q14 ≤ q15) => have q262 := (HeckeWeil.Money.stepLL _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q12 q12 (@HeckeWeil.Money.payLeft 1 _ _ _ q12
     (@HeckeWeil.Money.payRight 1 q107 q129 _ q12 (HeckeWeil.Money.payLeaf 0 1 q12))) (HeckeWeil.Money.payNeg _ _ _ _ q113) (@HeckeWeil.Money.weakenEq q12 q12 q257)) (@HeckeWeil.Money.payLe 1 _ _ _ q14 q14 q118
     (HeckeWeil.Money.payRight _ _ _ q117 _ q120) (@HeckeWeil.Money.flipEq q14 q14 q258)) :); have q266 := (fun (q261 : q15 < q8) => have q263 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q14 q15
     (@HeckeWeil.Money.payRight 1 _ _ q130 q14 (@HeckeWeil.Money.payRight 1 q112 q122 q109 q14 q119)) q131 q260) (@HeckeWeil.Money.payLt 0 _ _ _ q15 q8 q131 (@HeckeWeil.Money.payLeft 1 q130 _ _ q8 (@HeckeWeil.Money.payLeft 1 q116 _ q129 q8
     (HeckeWeil.Money.payLeaf 0 1 q8))) q261) :); have q264 := (HeckeWeil.Money.stepLT _ _ _ (@HeckeWeil.Money.payLe 1 _ _ _ q13 q12 (HeckeWeil.Money.payRight _ _ _ q117 _ q123) q125 q259) q263 :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q262 q264) :) :); (HeckeWeil.Money.refuteLt _ _ q266 :)
   have q268 := HeckeWeil.Money.protectCut _ q267 (HeckeWeil.Money.NormLemma.rr q12) (HeckeWeil.Money.NormLemma.rr q14) (HeckeWeil.Money.DB.floorA q12) (HeckeWeil.Money.DB.maxA q14 0)
   have q269 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q8) _ _ _ (HeckeWeil.Money.Bridge.right q15) q141 q268
   have q270 := HeckeWeil.Money.payLe _ _ _ _ _ _ q256 (@HeckeWeil.Money.payRight 10000 _ _ _ q19 (@HeckeWeil.Money.payLeft 10000 q148 _ q255 q19 (@HeckeWeil.Money.payRight 10000 q85 q53 q147 q19 q87))) q269
   let q271 := q147 + q53
   have q272 := HeckeWeil.Money.payRight _ _ _ q271 _ (@HeckeWeil.Money.payLeft 17014118346046923173168730371588410572800000 q28 _ q31 q23 (@HeckeWeil.Money.payLeft 17014118346046923173168730371588410572800000 q24 _ q27 q23
     (@HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572800000 17014118346046923173168730371588410572800000 q23)))
   let q273 := q57 + HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985547527312133901579783553673157940523040560040000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q274 := q10 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q275 := HeckeWeil.Money.scale 17014118346046923173168730371588410572800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 34028236692093846346337460743176821145620000 (log 1) + q274
   let q276 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999999999999999999999999999999999999999999999999999989981498756023870656197384843977510030226879980684 1 + q273 + q275
   have q277 := HeckeWeil.Money.payLeaf 1179418683747972714364056389358508620906495999999999999999999999999999999999999999999999999999999989981498756023870656197384843977510030226879980684 17014118346046923173168730371588410572800000 1
   have q278 := HeckeWeil.Money.payLeft _ _ _ q275 _ (HeckeWeil.Money.payLeft _ _ _ q273 _ q277)
   let q279 := q271 + q255
   have q280 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q276 _ q272) (HeckeWeil.Money.payLeft _ _ _ q279 _ q278)
   have q281 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985545349504985607573617388075670377206487241640000 2177807148294006166165597487563316553318400000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q282 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999999999999999999999999999999999999999999999999999989981515770142216703120558012707881618637452780684 1) _
     (HeckeWeil.Money.payRight _ _ _ q57 _ q281)
   have q283 := HeckeWeil.Money.payLeft _ _ _ q279 _ (HeckeWeil.Money.payLeft _ _ _ q275 _ q282)
   let q284 := q203 + q275
   let q285 := q284 + q279
   have q286 := HeckeWeil.Money.payScale 17014118346046923173168730371588410572800000 128 q285
     (HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999999999999999999999999999999999999999999999999999989981515770142216703120558012707881618637452780684 1 + q273 + q275 + q279) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q283
   have q287 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q280 (HeckeWeil.Money.payNeg _ _ _ _ q286)
   let q288 := q271 + q32
   let q289 := q23 + 1 + -HeckeWeil.Money.scale 128 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q290 := HeckeWeil.Money.payScale 50000 340282366920938463463374607431768211456 (q276 + q288) q285 q289 q287
   have q291 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985547527312133901579783553673157940523040560040000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 1050000 50000 q5)
   have q292 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999999999999999999999999999999999999999999999999999989981498756023870656197384843977510030226879980684 1) _ q291
   have q293 := HeckeWeil.Money.payLeft _ _ _ q288 _ (HeckeWeil.Money.payLeft _ _ _ q275 _ q292)
   let q295 := HeckeWeil.Money.NormLemma.qp 99 0 * q5
   have q299 := fun (q294 : 0 < q295) => have q298 := (fun (q296 : q5 ≤ 0) => have q297 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 99 0 q5) q296 :); (HeckeWeil.Money.absurdLe _ _ q297 q294 :) :);
     (HeckeWeil.Money.refuteLe _ _ q298 :)
   let q302 := HeckeWeil.Money.scale 1 q295
   let q303 := HeckeWeil.Money.scale 100 q5
   let q308 := HeckeWeil.Money.scale 10000 q213
   have q309 := HeckeWeil.Money.payLeft _ _ _ q308 _ (HeckeWeil.Money.payLeaf 0 10000 q210)
   let q310 := HeckeWeil.Money.scale 10000 q25
   let q311 := q303 + q302
   have q312 := HeckeWeil.Money.payRight _ _ _ q311 _ (HeckeWeil.Money.payRight _ _ _ q310 _ q309)
   let q313 := q310 + (q219 + q308)
   let q314 := q311 + q313
   let q315 := HeckeWeil.Money.scale 10000 q210 + q308
   let q316 := q310 + q315
   let q317 := q311 + q316
   have q318 := HeckeWeil.Money.payScale 100 100 q314 q317 q210 q312
   have q320 := HeckeWeil.Money.payScale 1 100 q314 (HeckeWeil.Money.scale 200 q5 + q302 + q313) q5 (@HeckeWeil.Money.payLeft 100 q311 _ q313 q5 (@HeckeWeil.Money.payLeft 100 q303 _ q302 q5 (@HeckeWeil.Money.payLeaf 100 100 q5)))
   let q321 := HeckeWeil.Money.scale 2 q295
   let q322 := q303 + q321
   have q323 := HeckeWeil.Money.payScale 1 1 q314 (q322 + q313) q295 (@HeckeWeil.Money.payLeft 1 q311 _ q313 q295 (@HeckeWeil.Money.payRight 1 q302 _ q303 q295 (@HeckeWeil.Money.payLeaf 1 1 q295)))
   have q325 := HeckeWeil.Money.payRight _ _ _ q219 _ (HeckeWeil.Money.payLeaf 10000 10000 q213)
   have q326 := HeckeWeil.Money.payRight _ _ _ q322 _ (HeckeWeil.Money.payRight _ _ _ q229 _ q325)
   have q329 := HeckeWeil.Money.payZero 10000 (q322 + (q229 + q315))
   have q330 := HeckeWeil.Money.payLeft _ _ _ q315 _ (HeckeWeil.Money.payLeaf 0 10000 q25)
   have q331 := HeckeWeil.Money.payRight 10000 (q229 + q315) q316 q322 q25 q330
   have q332 := HeckeWeil.Money.payRight _ _ _ q303 _ (HeckeWeil.Money.payLeaf 1 1 q295)
   have q338 := fun (q300 : q5 = q211) (q301 : q302 = q303) (q304 : q213 = q25) (q305 : q213 ≤ q210) (q306 : 0 < q25) => have q319 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q318 (@HeckeWeil.Money.payLeft 100 q311 _ q313 q5
     (@HeckeWeil.Money.payLeft 100 q303 _ q302 q5 (@HeckeWeil.Money.payLeaf 100 100 q5))) (HeckeWeil.Money.flipEq _ _ q300) :); have q324 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q320 q323 (HeckeWeil.Money.flipEq _ _ q301) :);
     have q327 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ q313 q322 q25 (@HeckeWeil.Money.payLeft 10000 q229 q310 _ q25 (@HeckeWeil.Money.payLeaf 0 10000 q25))) q326 (HeckeWeil.Money.flipEq _ _ q304) :);
     have q328 := (HeckeWeil.Money.stepLL _ _ _ q319 (HeckeWeil.Money.stepLL _ _ _ q324 q327) :); have q337 := (fun (q307 : q295 ≤ 0) => have q333 := (HeckeWeil.Money.payLe 1 (q322 + q316) q317 q317 q295 0
     (HeckeWeil.Money.payLeft _ _ _ q316 _ q332) (HeckeWeil.Money.payZero 1 q317) q307 :); have q334 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q329 q331 q306) q333 :); have q335 := (HeckeWeil.Money.stepLT _ _ _
     (@HeckeWeil.Money.payLe 10000 _ _ _ q213 q210 q326 (@HeckeWeil.Money.payRight 10000 _ _ q322 q210 (@HeckeWeil.Money.payRight 10000 _ q315 q229 q210 q309)) q305) q334 :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q328 q335) :) :); (HeckeWeil.Money.refuteLe _ _ q337 :)
   have q339 := HeckeWeil.Money.protectCut _ q338 (HeckeWeil.Money.DB.powLog q3 100) (HeckeWeil.Money.DB.mulScale 99 0 q5) q243 q250 q167
   have q340 := HeckeWeil.Money.Bridge.tangent _ _ _ (HeckeWeil.Money.Bridge.right q5) 128 (HeckeWeil.Money.protectCut _ q299 q339)
   have q341 := HeckeWeil.Money.stepLL _ _ _ q270 (HeckeWeil.Money.payLe _ _ _ _ _ _ q290 q293 q340)
   have q342 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985547527312133901579783553673157940523040560040000 34028236692093846346337460743176821145620000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q343 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999999999999999999999999999999999999999999999999999989981498756023870656197384843977510030226879980684 1) _
     (HeckeWeil.Money.payRight _ _ _ q37 _ q342)
   let q344 := HeckeWeil.Money.scale 17014118346046923173168730371588410572800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17014118346046923173168730371588410572810000 (log 1) + q274
   have q345 := HeckeWeil.Money.payLeft _ _ _ q288 _ (HeckeWeil.Money.payLeft _ _ _ q344 _ q343)
   let q346 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999999999999999999999999999999999999999999999999999989981498756023870656197384843977510030226879980684 1 + (q37 + HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985547527312133901579783553673157940523040560040000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q347 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999999999999999999999999999999999999999999999999999989981498756023870656197384843977510030226879980684 1 + (q37 + HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985547561340370593673629900010618683699861705660000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q348 := HeckeWeil.Money.payScale 17014118346046923173168730371588410572810000 2 (q346 + q344 + q288) (q347 + q344 + q288) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q345
   have q349 := HeckeWeil.Money.payLeaf 0 17014118346046923173168730371588410572810000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q350 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 17014118346046923173168730371588410572800000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 17014118346046923173168730371588410572810000 (log 1)) _
     (HeckeWeil.Money.payRight _ _ _ q10 _ q349)
   have q351 := HeckeWeil.Money.payLeft _ _ _ q288 _ (HeckeWeil.Money.payRight _ _ _ q347 _ q350)
   have q352 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q358 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 44320000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 30715692 2500 1)
   have q362 := fun (q353 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q354 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
     have q356 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4432 6931 _ _ _ (@HeckeWeil.Money.payLeft 30718192 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30718192 _))) (@HeckeWeil.Money.payScale 4432 10000 _ _ _
     (@HeckeWeil.Money.payRight 44320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44320000 44320000 _))) q353 :); have q357 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4431 10000 _ _ _
     (@HeckeWeil.Money.payRight 44310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 44330000 44310000 _))) (@HeckeWeil.Money.payScale 4431 6932 _ _ _ (@HeckeWeil.Money.payLeft 30715692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 30715692 _))) q354 :);
     have q361 := (fun (q355 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q359 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 2500 4 _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
     (@HeckeWeil.Money.payLeaf 44320000 10000 _))) q358 q355 :); have q360 := (HeckeWeil.Money.stepTT _ _ _ q356 (HeckeWeil.Money.stepTT _ _ _ q357 q359) :); (HeckeWeil.Money.crash _ q360 :) :); (HeckeWeil.Money.refuteLt _ _ q361 :)
   have q363 := HeckeWeil.Money.protectCut _ q362 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q364 := HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q352 2) HeckeWeil.Money.DB.onePos q363
   have q365 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 17014118346046923173168730371588410572810000 _ _ q288 _ (@HeckeWeil.Money.payRight 17014118346046923173168730371588410572810000 _ q275 _ _
     (@HeckeWeil.Money.payLeft 17014118346046923173168730371588410572810000 _ _ q274 _ q78))) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q348 q351) q364
   have q366 := HeckeWeil.Money.payLeft _ _ _ q53 _ (HeckeWeil.Money.payLeaf 10000 10000 q17)
   let q367 := q347 + q11
   have q368 := HeckeWeil.Money.payRight _ _ _ q367 _ (HeckeWeil.Money.payLeft _ _ _ q32 _ q366)
   have q369 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999985547561340370593673629900010618683699861705660000 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q370 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906495999999999999999999999999999999999999999999999999999999989981498756023870656197384843977510030226879980684 1) _
     (HeckeWeil.Money.payRight _ _ _ q37 _ q369)
   have q371 := HeckeWeil.Money.payLeft _ _ _ q55 _ (HeckeWeil.Money.payLeft _ _ _ q11 _ q370)
   have q372 := HeckeWeil.Money.payScale 10000 1 (q367 + q55) (q38 + q55) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q371
   have q373 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q372 (HeckeWeil.Money.payRight _ _ _ q38 _ q45)
   let q375 := q21 + q295
   let q379 := HeckeWeil.Money.scale 2 q21
   let q380 := HeckeWeil.Money.scale 0 q375
   let q381 := q380 + HeckeWeil.Money.scale 2 q16
   have q382 := HeckeWeil.Money.payLeft _ _ _ q381 _ (@HeckeWeil.Money.payLeft 2 q379 _ q321 q21 (@HeckeWeil.Money.payLeaf 2 2 q21))
   let q383 := HeckeWeil.Money.scale 4 q21
   have q384 := HeckeWeil.Money.payRight _ _ _ q383 _ (HeckeWeil.Money.payLeaf 2 2 q295)
   have q385 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q382 (HeckeWeil.Money.payLeft _ _ _ q381 _ q384)
   have q387 := HeckeWeil.Money.payRight _ _ _ q380 _ (HeckeWeil.Money.payLeaf 0 2 q16)
   let q388 := q383 + HeckeWeil.Money.scale 4 q295
   let q389 := HeckeWeil.Money.scale 0 q16
   have q390 := HeckeWeil.Money.payLeft _ _ _ q389 _ (HeckeWeil.Money.payLeaf 0 2 q375)
   let q392 := q383 + q321
   let q393 := HeckeWeil.Money.scale 2 q375
   let q394 := q393 + q389
   have q395 := HeckeWeil.Money.payScale 1 2 (q392 + q394) (q388 + q394) q295 (@HeckeWeil.Money.payLeft 2 _ q388 _ q295 q384)
   have q396 := HeckeWeil.Money.payRight _ _ _ q392 _ (@HeckeWeil.Money.payRight 1 q389 _ q393 q16 (@HeckeWeil.Money.payLeaf 0 1 q16))
   let q397 := q393 + HeckeWeil.Money.scale 1 q16
   have q398 := HeckeWeil.Money.payScale 1 2 (q379 + q321 + q397) (q392 + q397) q21 (@HeckeWeil.Money.payLeft 2 _ q392 _ q21 (@HeckeWeil.Money.payLeft 2 q379 q383 q321 q21 (@HeckeWeil.Money.payLeaf 2 2 q21)))
   have q403 := fun (q374 : q375 = q375) (q376 : q16 < q375) (q377 : q321 < q16) => have q386 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q375 (@HeckeWeil.Money.payLeft 2 _ _ _ q375
     (@HeckeWeil.Money.payLeaf 0 2 q375))) q385 (HeckeWeil.Money.weakenEq _ _ q374) :); have q391 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q388 _ q387) (HeckeWeil.Money.payRight _ _ _ q388 _ q390) q376 :);
     have q402 := (fun (q378 : q379 < q16) => have q399 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q398 (@HeckeWeil.Money.payRight 1 q397 _ _ q16 (@HeckeWeil.Money.payRight 1 _ _ q393 q16 (@HeckeWeil.Money.payLeaf 1 1 q16))) q378 :);
     have q400 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q395 q396 q377) q399 :); have q401 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q386 q391) q400 :); (HeckeWeil.Money.crash _ q401 :) :);
     (HeckeWeil.Money.refuteLt _ _ q402 :)
   have q404 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X p ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 105)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 105) (@HeckeWeil.Money.NormLemma.tr _ _ q21
     (@HeckeWeil.Money.NormLemma.co₂ _ _ q4 _ _ q139 (@HeckeWeil.Money.NormLemma.qp_nat 104)) (@HeckeWeil.Money.NormLemma.rpnat q4 104))
   have q405 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 99) (HeckeWeil.Money.NormLemma.co log _ _ q139)
   have q406 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q404 q405
   have q407 := HeckeWeil.Money.Translate.nceil (Param.P p ^ 110)
   have q408 := HeckeWeil.Money.Translate.zceil (Param.P p ^ 110)
   have q409 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X p ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 110)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 110) (@HeckeWeil.Money.NormLemma.tr _ _ q8
     (@HeckeWeil.Money.NormLemma.co₂ _ _ q4 _ _ q139 (@HeckeWeil.Money.NormLemma.qp_nat 109)) (@HeckeWeil.Money.NormLemma.rpnat q4 109))
   have q410 := HeckeWeil.Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q409)
   have q411 := HeckeWeil.Money.NormLemma.tr _ _ _ q408 (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q410)
   have q412 := HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q411 (HeckeWeil.Money.NormLemma.rr 0)
   have q413 := HeckeWeil.Money.NormLemma.co log _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q414 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q407 q412) q413
   have q415 := HeckeWeil.Money.NormLemma.ticomm q15 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q416 := HeckeWeil.Money.Translate.r_le q2 (Nat.cast (steps p) * log 2) _ _ q406 (HeckeWeil.Money.NormLemma.tr _ _ _ q414 q415)
   let q419 := log q295
   let q420 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q419
   have q425 := fun (q418 : q420 < q17) (q421 : 0 < q16) => have q424 := (fun (q422 : q16 ≤ q321) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q16 q17 (HeckeWeil.Money.Bridge.right q16) _ q321 q420
     (@HeckeWeil.Money.Bridge.dyadic _ q295 q419 (@HeckeWeil.Money.Bridge.right q295) 1) q421 q422) q418 :); (HeckeWeil.Money.refuteLe _ _ q424 :)
   have q444 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 53139888214948658618386924678936964423561664102399999999999999999999999999999999999999999999999999548606407951411516285629371530250691921907456109023004 1) _
     (HeckeWeil.Money.payLeaf 0 2252800000 q5)
   have q445 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348830923751737468559068774878435412780976442309390000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q444
   let q446 := HeckeWeil.Money.scale 20480000 q9
   let q447 := HeckeWeil.Money.scale 766588116199490170490290315622287426768076800000 (log 1) + q446
   let q448 := HeckeWeil.Money.scale 20480000 q17
   let q449 := HeckeWeil.Money.scale 766588116199490170490290315622287426768076800000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q448
   let q450 := q447 + q449
   let q451 := HeckeWeil.Money.scale 20480000 q19
   let q452 := HeckeWeil.Money.scale 766588116199490170490290315622287426768076800000 q23
   let q453 := q451 + q452
   let q454 := HeckeWeil.Money.scale 20480000 q419
   let q455 := q453 + (q454 + HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 99 0)))
   let q456 := HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000 q26
   let q457 := q456 + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000 q29
   let q458 := q455 + (q457 + (HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 3 0)))))
   have q459 := HeckeWeil.Money.payLeft _ _ _ q458 _ (HeckeWeil.Money.payLeft _ _ _ q450 _ q445)
   let q460 := HeckeWeil.Money.scale 53139888214948658618386924678936964423561664102399999999999999999999999999999999999999999999999999548606407951411516285629371530250691921907456109023004 1 + q35
   let q461 := q460 + (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348830923751737468559068774878435412780976442309390000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   let q462 := HeckeWeil.Money.scale 53139888214948658618386924678936964423561664102399999999999999999999999999999999999999999999999999548606407951411516285629371530250691921907456109023004 1 + HeckeWeil.Money.scale 2252800000 q5
   let q463 := q462 + (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348830923751737468559068774878435412780976442309390000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q450 + q458
   have q464 := HeckeWeil.Money.payScale 20480000 110 (q461 + q450 + q458) q463 q5 q459
   have q465 := HeckeWeil.Money.payRight _ _ _ q461 _ (@HeckeWeil.Money.payLeft 20480000 q447 _ q449 q9 (@HeckeWeil.Money.payRight 20480000 q446 _ _ q9 (@HeckeWeil.Money.payLeaf 20480000 20480000 q9)))
   have q467 := HeckeWeil.Money.payLeaf 53132222333786663716682021775780741549293983539199999999999999999999999999999999999999999999999999548606407951411516285629371530250691921907456109023004 7665881161994901704902903156222874267680563200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q468 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348830923751737468559068774878435412780976442309390000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q35 _ q467)
   let q469 := HeckeWeil.Money.scale 40960000 q9
   let q470 := HeckeWeil.Money.scale 766588116199490170490290315622287426768076800000 (log 1) + q469 + q449
   have q471 := HeckeWeil.Money.payLeft _ _ _ q458 _ (HeckeWeil.Money.payLeft _ _ _ q470 _ q468)
   let q472 := HeckeWeil.Money.scale 53132222333786663716682021775780741549293983539199999999999999999999999999999999999999999999999999548606407951411516285629371530250691921907456109023004 1 + q35
   let q473 := q472 + (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348830923751737468559068774878435412780976442309390000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   let q474 := q473 + q470
   let q475 := q474 + q458
   have q476 := HeckeWeil.Money.payScale 766588116199490170490290315622287426768056320000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q475 (q461 + q470 + q458) 1 q471
   have q477 := HeckeWeil.Money.payLeaf 766588116199490170490290315622287426768056320000 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q478 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348830923751737468559068774878435412780976442309390000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q477
   have q479 := HeckeWeil.Money.payLeft _ _ _ q470 _ (HeckeWeil.Money.payRight _ _ _ q472 _ q478)
   have q480 := HeckeWeil.Money.payScale 766588116199490170490290315622287426768056320000 1 q475
     (q472 + (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348830923751737468559068774878435412780976442309390000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 1533176232398980340980580631244574853536112640000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q470 + q458)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q458 _ q479)
   have q482 := HeckeWeil.Money.payLeaf 766588116199490170490290315622287426768056320000 766588116199490170490290315622287426768056320000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q483 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q482
   have q484 := HeckeWeil.Money.payRight _ _ _ q455 _ (HeckeWeil.Money.payRight _ _ _ q457 _ q483)
   have q486 := HeckeWeil.Money.payLeaf 766588116199490170490290315622287426768076800000 766588116199490170490290315622287426768056320000 (log 1)
   have q487 := HeckeWeil.Money.payLeft _ _ _ q449 _ (HeckeWeil.Money.payLeft _ _ _ q469 _ q486)
   let q488 := q457 + (HeckeWeil.Money.scale 1533176232398980340980580631244574853536112640000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 20480000 (log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q489 := HeckeWeil.Money.payLeft _ _ _ (q455 + q488) _ (HeckeWeil.Money.payRight _ _ _ q473 _ q487)
   have q492 := HeckeWeil.Money.payLeaf 0 20480000 (log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q493 := HeckeWeil.Money.payRight _ _ _ q453 _ (HeckeWeil.Money.payRight _ _ _ q454 _ q492)
   let q494 := HeckeWeil.Money.scale 1533176232398980340980580631244574853536133120000 (log 1) + q469 + q449
   let q495 := q473 + q494
   have q496 := HeckeWeil.Money.payRight _ _ _ q495 _ (HeckeWeil.Money.payLeft _ _ _ q488 _ q493)
   have q497 := HeckeWeil.Money.payLeaf 20480000 20480000 (log (HeckeWeil.Money.NormLemma.qp 24 0))
   have q498 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 3 0))) _ q497
   have q499 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1533176232398980340980580631244574853536112640000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q498
   let q500 := q454 + HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 99 0))
   let q501 := q453 + q500
   have q502 := HeckeWeil.Money.payRight _ _ _ q501 _ (HeckeWeil.Money.payRight _ _ _ q457 _ q499)
   let q503 := q457 + (HeckeWeil.Money.scale 1533176232398980340980580631244574853536112640000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q504 := q501 + q503
   let q505 := q495 + q504
   have q506 := HeckeWeil.Money.payScale 20480000 1 (q495 + (q501 + q488)) q505 (log (HeckeWeil.Money.NormLemma.qp 24 0)) (HeckeWeil.Money.payRight _ _ _ q495 _ q502)
   have q507 := HeckeWeil.Money.payLeaf 20480000 20480000 (log (HeckeWeil.Money.NormLemma.qp 3 0))
   have q508 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 (log (HeckeWeil.Money.NormLemma.qp 24 0))) _ q507
   have q509 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1533176232398980340980580631244574853536112640000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q508
   have q510 := HeckeWeil.Money.payRight _ _ _ q501 _ (HeckeWeil.Money.payRight _ _ _ q457 _ q509)
   have q511 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q506 (HeckeWeil.Money.payRight _ _ _ q495 _ q510)
   have q513 := HeckeWeil.Money.payLeaf 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348830923751737468559068774878435412780976442309390000 40960000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q514 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q513
   have q515 := HeckeWeil.Money.payLeft _ _ _ q494 _ (HeckeWeil.Money.payRight _ _ _ q472 _ q514)
   let q516 := q472 + (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348830923751737468559068774878435412780976442350350000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q517 := HeckeWeil.Money.payScale 20480000 2 q505 (q516 + q494 + q504) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q504 _ q515)
   have q518 := HeckeWeil.Money.payLeaf 1533176232398980340980580631244574853536133120000 20480000 (log 1)
   have q519 := HeckeWeil.Money.payLeft _ _ _ q449 _ (HeckeWeil.Money.payLeft _ _ _ q469 _ q518)
   have q520 := HeckeWeil.Money.payLeft _ _ _ q504 _ (HeckeWeil.Money.payRight _ _ _ q516 _ q519)
   have q522 := HeckeWeil.Money.payLeaf 766588116199490170490290315622287426768056320000 20480000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q523 := HeckeWeil.Money.scale 1533176232398980340980580631244574853536153600000 (log 1) + q469
   have q524 := HeckeWeil.Money.payRight _ _ _ q523 _ (HeckeWeil.Money.payLeft _ _ _ q448 _ q522)
   let q525 := q84 + q452
   let q526 := q525 + q500
   let q527 := q526 + q503
   have q528 := HeckeWeil.Money.payLeft _ _ _ q527 _ (HeckeWeil.Money.payRight _ _ _ q516 _ q524)
   have q529 := HeckeWeil.Money.payLeft _ _ _ q452 _ (HeckeWeil.Money.payLeaf 0 20480000 q19)
   have q530 := HeckeWeil.Money.payLeft _ _ _ q503 _ (HeckeWeil.Money.payLeft _ _ _ q500 _ q529)
   have q531 := HeckeWeil.Money.payRight _ _ _ (q516 + (q523 + q449)) _ q530
   have q532 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payLeaf 20480000 20480000 q17)
   have q533 := HeckeWeil.Money.payRight _ _ _ q516 _ (HeckeWeil.Money.payRight _ _ _ q523 _ q532)
   have q535 := HeckeWeil.Money.payLeaf 0 766588116199490170490290315622287426768056320000 q29
   have q536 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1533176232398980340980580631244574853536112640000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q456 _ q535)
   let q537 := HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 40960000 q17
   let q538 := q523 + q537
   let q539 := q516 + q538
   have q540 := HeckeWeil.Money.payRight _ _ _ q539 _ (HeckeWeil.Money.payRight _ _ _ q526 _ q536)
   have q541 := HeckeWeil.Money.payRight _ _ _ q516 _ (@HeckeWeil.Money.payRight 766588116199490170490290315622287426768056320000 q537 _ q523 _ (@HeckeWeil.Money.payLeft 766588116199490170490290315622287426768056320000 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 766588116199490170490290315622287426768056320000 _)))
   have q542 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q540 (HeckeWeil.Money.payLeft _ _ _ q527 _ q541)
   have q543 := HeckeWeil.Money.payLeaf 766588116199490170490290315622287426768056320000 766588116199490170490290315622287426768056320000 q26
   have q544 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1533176232398980340980580631244574853536112640000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q156 _ q543)
   have q545 := HeckeWeil.Money.payRight _ _ _ q539 _ (HeckeWeil.Money.payRight _ _ _ q526 _ q544)
   have q547 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 99 0))) _ (HeckeWeil.Money.payLeaf 0 20480000 q419)
   let q548 := HeckeWeil.Money.scale 1533176232398980340980580631244574853536112640000 q26
   let q549 := q548 + q156 + (HeckeWeil.Money.scale 1533176232398980340980580631244574853536112640000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 3 0))))
   have q550 := HeckeWeil.Money.payLeft _ _ _ q549 _ (HeckeWeil.Money.payRight _ _ _ q525 _ q547)
   let q551 := HeckeWeil.Money.scale 0 q419
   have q552 := HeckeWeil.Money.payRight _ _ _ q525 _ (HeckeWeil.Money.payRight _ _ _ q551 _ q492)
   have q553 := HeckeWeil.Money.payRight _ _ _ q539 _ (HeckeWeil.Money.payLeft _ _ _ q549 _ q552)
   let q554 := q551 + HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 99 0))
   have q555 := HeckeWeil.Money.payLeft _ _ _ q554 _ (@HeckeWeil.Money.payRight 20480000 q452 _ q84 q23 (@HeckeWeil.Money.payLeaf 766588116199490170490290315622287426768076800000 20480000 q23))
   have q556 := HeckeWeil.Money.payRight _ _ _ q539 _ (HeckeWeil.Money.payLeft _ _ _ q549 _ q555)
   have q560 := HeckeWeil.Money.payLeaf 766588116199490170490290315622287426768076800000 53132222333786663716682021775780741549293983539199999999999999999999999999999999999999999999999999548605641363295316795458881239935069634480688032223004 1
   have q561 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348830923751737468559068774878435412780976442350350000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q35 _ q560)
   let q562 := q84 + HeckeWeil.Money.scale 766588116199490170490290315622287426768097280000 q23 + q554
   let q563 := q562 + q549
   have q564 := HeckeWeil.Money.payLeft _ _ _ q563 _ (HeckeWeil.Money.payLeft _ _ _ q538 _ q561)
   let q565 := HeckeWeil.Money.scale 766588116199490170490290315622287426768076800000 1 + q35
   let q566 := q565 + (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348830923751737468559068774878435412780976442350350000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q538 + q563
   have q567 := HeckeWeil.Money.payScale 7665881161994901704902903156222874267680563199999999999999999999999999999999999999999999999999999934873126729663153483690503713740451541549659216884 6931 q566 (q539 + q563) 1 q564
   have q568 := HeckeWeil.Money.payLeaf 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348830923751737468559068774878435412780976442350350000 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348731267296631534836905037137404515415496592168840000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q569 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q568
   have q570 := HeckeWeil.Money.payLeft _ _ _ q538 _ (HeckeWeil.Money.payRight _ _ _ q565 _ q569)
   let q571 := q565 + (HeckeWeil.Money.scale 153317623239898034098058063124457485353611263999999999999999999999999999999999999999999999999999998697562191048369003395973812015839928196473034519190000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q538 + q563
   have q572 := HeckeWeil.Money.payScale 7665881161994901704902903156222874267680563199999999999999999999999999999999999999999999999999999934873126729663153483690503713740451541549659216884 10000 q566 q571 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q563 _ q570)
   have q573 := HeckeWeil.Money.payLeaf 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348735866825328731777927978879298249140057200547720000 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348826324223040271618045833136541679056415833971470000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q574 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q573
   have q575 := HeckeWeil.Money.payLeft _ _ _ q538 _ (HeckeWeil.Money.payRight _ _ _ q565 _ q574)
   let q576 := q565 + (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348735866825328731777927978879298249140057200547720000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q538 + q563
   have q577 := HeckeWeil.Money.payScale 7665881161994901704902903156222874267680563199999999999999999999999999999999999999999999999999999934882632422304027161804583313654167905641583397147 10000 q576 q571 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q563 _ q575)
   have q578 := HeckeWeil.Money.payLeaf 766588116199490170490290315622287426768076800000 53139888214948658618386924678936964423561664102399999999999999999999999999999999999999999999999999548606407951411516285629371530250691921907456109023004 1
   have q579 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348735866825328731777927978879298249140057200547720000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q35 _ q578)
   have q580 := HeckeWeil.Money.payLeft _ _ _ q563 _ (HeckeWeil.Money.payLeft _ _ _ q538 _ q579)
   let q581 := HeckeWeil.Money.scale 53139888214948658618386924678936964423561664102399999999999999999999999999999999999999999999999999548607174539527715775799861820566314209334224185823004 1 + q35
   let q582 := q581 + (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348735866825328731777927978879298249140057200547720000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q538
   have q583 := HeckeWeil.Money.payScale 7665881161994901704902903156222874267680563199999999999999999999999999999999999999999999999999999934882632422304027161804583313654167905641583397147 6932 q576 (q582 + q563) 1 q580
   have q585 := HeckeWeil.Money.payRight _ _ _ q582 _ (@HeckeWeil.Money.payRight 766588116199490170490290315622287426768056320000 _ q549 q562 _ (@HeckeWeil.Money.payRight 766588116199490170490290315622287426768056320000 _ _ _ _
     (@HeckeWeil.Money.payLeft 766588116199490170490290315622287426768056320000 _ _ _ _ q482)))
   have q586 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 3 0)))) _ (HeckeWeil.Money.payRight _ _ _ q548 _ q535)
   have q587 := HeckeWeil.Money.payRight _ _ _ q582 _ (HeckeWeil.Money.payRight _ _ _ q562 _ q586)
   have q588 := HeckeWeil.Money.payLeaf 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348731267296631534836905037137404515415496592209800000 4599528697196941022941741893733724560608337920000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q589 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q588
   have q590 := HeckeWeil.Money.payLeft _ _ _ q538 _ (HeckeWeil.Money.payRight _ _ _ q581 _ q589)
   let q591 := q457 + (HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + (HeckeWeil.Money.scale 40960000 (log
     (HeckeWeil.Money.NormLemma.qp 24 0)) + HeckeWeil.Money.scale 20480000 (log (HeckeWeil.Money.NormLemma.qp 3 0))))
   let q592 := q562 + q591
   let q593 := q581 + (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348731267296631534836905037137404515415496592209800000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   let q594 := q593 + q538
   have q595 := HeckeWeil.Money.payScale 766588116199490170490290315622287426768056320000 6 (q594 + q592) (q582 + q592) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q592 _ q590)
   have q596 := HeckeWeil.Money.payRight _ _ _ q582 _ (@HeckeWeil.Money.payRight 766588116199490170490290315622287426768056320000 q591 _ q562 q26 (@HeckeWeil.Money.payLeft 766588116199490170490290315622287426768056320000 q457 _ _ q26
     (@HeckeWeil.Money.payLeft 766588116199490170490290315622287426768056320000 q456 q548 _ q26 q543)))
   have q597 := HeckeWeil.Money.payLeft _ _ _ q591 _ (@HeckeWeil.Money.payLeft 766588116199490170490290315622287426768056320000 _ _ q554 q23 (@HeckeWeil.Money.payRight 766588116199490170490290315622287426768056320000 _ _ q84 q23
     (@HeckeWeil.Money.payLeaf 766588116199490170490290315622287426768097280000 766588116199490170490290315622287426768056320000 q23)))
   have q600 := HeckeWeil.Money.payRight _ _ _ q593 _ (@HeckeWeil.Money.payLeft 20480000 _ q523 q537 q9 (@HeckeWeil.Money.payRight 20480000 q446 q469 _ q9 (@HeckeWeil.Money.payLeaf 20480000 20480000 q9)))
   let q601 := HeckeWeil.Money.scale 1533176232398980340980580631244574853536153600000 q23
   have q602 := HeckeWeil.Money.payLeft _ _ _ (q84 + q601 + q554 + q591) _ q600
   let q603 := HeckeWeil.Money.scale 1533176232398980340980580631244574853536153600000 (log 1) + q446 + q537
   let q604 := q593 + q603
   have q605 := HeckeWeil.Money.payRight _ _ _ q604 _ (@HeckeWeil.Money.payLeft 20480000 _ _ q591 q19 (@HeckeWeil.Money.payLeft 20480000 _ _ q554 q19 (@HeckeWeil.Money.payLeft 20480000 q84 q451 q601 q19
     (HeckeWeil.Money.payLeaf 0 20480000 q19))))
   have q606 := HeckeWeil.Money.payLeft _ _ _ q591 _ (@HeckeWeil.Money.payLeft 766588116199490170490290315622287426768076800000 q453 _ q554 q23 (@HeckeWeil.Money.payRight 766588116199490170490290315622287426768076800000 q452 q601 q451 q23
     (@HeckeWeil.Money.payLeaf 766588116199490170490290315622287426768076800000 766588116199490170490290315622287426768076800000 q23)))
   let q607 := q460 + (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348829390575505069578727794297804168206122906040200000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q603
   have q608 := HeckeWeil.Money.payLeaf 53139888214948658618386924678936964423561664102399999999999999999999999999999999999999999999999999548606407951411516285629371530250691921907456109023004 766588116199490170490290315622287426768076800000 1
   have q609 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348829390575505069578727794297804168206122906040200000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q35 _ q608)
   let q610 := q451 + q601 + q554 + q591
   have q611 := HeckeWeil.Money.payLeft _ _ _ q610 _ (HeckeWeil.Money.payLeft _ _ _ q603 _ q609)
   have q612 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q607 _ q606) q611
   have q613 := HeckeWeil.Money.payLeaf 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348731267296631534836905037137404515415496592209800000 98123278873534741822757160399652790626313830400000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q614 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q613
   have q615 := HeckeWeil.Money.payLeft _ _ _ q603 _ (HeckeWeil.Money.payRight _ _ _ q581 _ q614)
   let q616 := q604 + q610
   have q617 := HeckeWeil.Money.payScale 766588116199490170490290315622287426768076800000 128 q616
     (q581 + (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348829390575505069578727794297804168206122906040200000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q603 + q610) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q610 _ q615)
   have q618 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q612 (HeckeWeil.Money.payNeg _ _ _ _ q617)
   let q619 := q453 + q554 + q591
   have q620 := HeckeWeil.Money.payScale 2252800000 340282366920938463463374607431768211456 (q607 + q619) q616 q289 q618
   let q623 := q462 + (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348829390575505069578727794297804168206122906040200000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q624 := HeckeWeil.Money.payRight _ _ _ q623 _ (@HeckeWeil.Money.payLeft 766588116199490170490290315622287426768076800000 q447 _ q537 _ (@HeckeWeil.Money.payLeft 766588116199490170490290315622287426768076800000 _ _ q446 _
     (@HeckeWeil.Money.payLeaf 766588116199490170490290315622287426768076800000 766588116199490170490290315622287426768076800000 _)))
   have q625 := HeckeWeil.Money.payLeaf 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348829390575505069578727794297804168206122906040200000 1533176232398980340980580631244574853536153600000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q626 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q625
   let q627 := q447 + q537
   have q628 := HeckeWeil.Money.payLeft _ _ _ q627 _ (HeckeWeil.Money.payRight _ _ _ q462 _ q626)
   let q629 := q462 + (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348830923751737468559068774878435412780976442193800000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q630 := HeckeWeil.Money.payScale 766588116199490170490290315622287426768076800000 2 (q623 + q627 + q619) (q629 + q627 + q619) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q619 _ q628)
   have q631 := HeckeWeil.Money.payRight _ _ _ q629 _ (@HeckeWeil.Money.payRight 766588116199490170490290315622287426768076800000 q537 _ q447 _ (@HeckeWeil.Money.payLeft 766588116199490170490290315622287426768076800000 _ _ _ _
     (@HeckeWeil.Money.payLeaf 0 766588116199490170490290315622287426768076800000 _)))
   have q632 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q630 (HeckeWeil.Money.payLeft _ _ _ q619 _ q631)
   have q634 := HeckeWeil.Money.payLeft _ _ _ q619 _ (@HeckeWeil.Money.payRight 20480000 q450 _ q629 q17 (@HeckeWeil.Money.payRight 20480000 q449 _ q447 q17 (@HeckeWeil.Money.payRight 20480000 q448 _ _ q17
     (HeckeWeil.Money.payLeaf 20480000 20480000 q17))))
   have q635 := HeckeWeil.Money.payLeaf 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348830923751737468559068774878435412780976442193800000 20480000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q636 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q635
   have q637 := HeckeWeil.Money.payLeft _ _ _ q450 _ (HeckeWeil.Money.payRight _ _ _ q462 _ q636)
   let q638 := q462 + (HeckeWeil.Money.scale 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348830923751737468559068774878435412780976442214280000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q450
   have q639 := HeckeWeil.Money.payScale 20480000 1 (q629 + q450 + q619) (q638 + q619) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q619 _ q637)
   have q640 := HeckeWeil.Money.payRight _ _ _ q638 _ (@HeckeWeil.Money.payLeft 20480000 _ q455 q591 q419 (@HeckeWeil.Money.payRight 20480000 q554 _ q453 q419 (@HeckeWeil.Money.payLeft 20480000 q551 q454 _ q419
     (HeckeWeil.Money.payLeaf 0 20480000 q419))))
   have q642 := HeckeWeil.Money.payRight _ _ _ q638 _ (@HeckeWeil.Money.payRight 20480000 _ q591 q455 _ (@HeckeWeil.Money.payRight 20480000 _ _ q457 _ (@HeckeWeil.Money.payRight 20480000 _ _ _ _ q498)))
   let q643 := q638 + q458
   have q644 := HeckeWeil.Money.payScale 5000 4096 q643 (q638 + (q455 + q591)) (log (HeckeWeil.Money.NormLemma.qp 24 0)) q642
   have q645 := HeckeWeil.Money.payLeaf 76658811619949017049029031562228742676805631999999999999999999999999999999999999999999999999999999348830923751737468559068774878435412780976442214280000 95110000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q646 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 766588116199490170490290315622287426768056320000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q645
   have q647 := HeckeWeil.Money.payLeft _ _ _ q450 _ (HeckeWeil.Money.payRight _ _ _ q462 _ q646)
   have q648 := HeckeWeil.Money.payScale 5000 19022 q643 q463 (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q458 _ q647)
   have q654 := fun (q426 : log 1 ≤ HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q427 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q289 ≤ q5)
     (q428 : q9 ≤ q19) (q429 : HeckeWeil.Money.scale 6 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q26 < q23) (q430 : q419 = log (HeckeWeil.Money.NormLemma.qp 99 0) + q23) (q431 : q26 = q29 + log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q432 : q17 = log (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q19) (q433 : log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q29)
     (q434 : HeckeWeil.Money.scale 4096 (log (HeckeWeil.Money.NormLemma.qp 24 0)) ≤ HeckeWeil.Money.scale 19022 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q435 : log (HeckeWeil.Money.NormLemma.qp 3 0) = HeckeWeil.Money.scale 2 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q436 : log (HeckeWeil.Money.NormLemma.qp 99 0) = HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 24 0)) + log (HeckeWeil.Money.NormLemma.qp 3 0))
     (q437 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q438 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
     (q439 : log 1 = 0) (q440 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q441 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q442 : q9 = HeckeWeil.Money.scale 110 q5) => have q466 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q464 (HeckeWeil.Money.payLeft _ _ _ q458 _ q465) (HeckeWeil.Money.flipEq _ _ q442) :);
     have q481 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q476 q480 (@HeckeWeil.Money.flipEq _ _ q441) :); have q485 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q458 _ q479) (HeckeWeil.Money.payRight _ _ _ q474 _ q484)
     (@HeckeWeil.Money.flipEq _ _ q440) :); have q490 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 766588116199490170490290315622287426768056320000 _) q489 (HeckeWeil.Money.flipEq _ _ q439) :);
     have q491 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q466 q481) (HeckeWeil.Money.stepLL _ _ _ q485 q490) :); have q512 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q496 q511 (@HeckeWeil.Money.weakenEq _ _ q436) :);
     have q521 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q495 _ q510) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q517 q520) (@HeckeWeil.Money.weakenEq _ _ q435) :); have q534 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q528 q531) (HeckeWeil.Money.payLeft _ _ _ q527 _ q533) (@HeckeWeil.Money.flipEq q17 _ q432) :); have q546 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q542 q545 (@HeckeWeil.Money.flipEq q26 _ q431) :);
     have q557 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q539 _ q550) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q553 q556) (@HeckeWeil.Money.weakenEq q419 _ q430) :); have q558 := (HeckeWeil.Money.stepLL _ _ _ q534
     (HeckeWeil.Money.stepLL _ _ _ q546 q557) :); have q559 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q512 q521) q558 :); have q584 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q567 q572 q438)
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q577 q583 q437) :); have q598 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q595 q596) (HeckeWeil.Money.payRight _ _ _ q594 _ q597) q429 :);
     have q599 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q585 q587 q433) q598 :); have q621 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q620 (@HeckeWeil.Money.payLeft 2252800000 q607 _ q619 q5
     (@HeckeWeil.Money.payLeft 2252800000 _ _ q603 q5 (@HeckeWeil.Money.payLeft 2252800000 q460 q462 _ q5 q444))) q427 :); have q622 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q602 q605 q428) q621 :);
     have q633 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q619 _ q624) q632 q426 :); have q653 := (fun (q443 : q17 ≤ q420) => have q641 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q634
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q639 q640) q443 :); have q649 := (HeckeWeil.Money.stepLL _ _ _ q641 (HeckeWeil.Money.payLe _ _ _ _ _ _ q644 q648 q434) :); have q650 := (HeckeWeil.Money.stepLL _ _ _ q622
     (HeckeWeil.Money.stepLL _ _ _ q633 q649) :); have q651 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTT _ _ _ q584 q599) q650 :); have q652 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q491 q559) q651 :);
     (HeckeWeil.Money.crash _ q652 :) :); (HeckeWeil.Money.refuteLe _ _ q653 :)
   have q655 := HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
   have q656 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q657 := HeckeWeil.Money.protectCut _ q654 q364 q340 q269 q252 (HeckeWeil.Money.DB.mulLogP _ _ q339) (HeckeWeil.Money.DB.mulLogP _ _ q167) q143 (@HeckeWeil.Money.DB.logPosLe _ _ (@exp_pos _) q166) q655
     (HeckeWeil.Money.LogConst.splitLog 3 1 2 0 rfl) (HeckeWeil.Money.LogConst.splitLog 99 24 1 3 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower log_one (@log_exp _) q656 (HeckeWeil.Money.DB.powLog q4 110)
   have q658 := HeckeWeil.Money.protectCut _ q425 q657 (HeckeWeil.Money.DB.mulPP _ _ q100 q142)
   have q664 := fun (q1 : ¬q2 ≤ Nat.cast (steps p) * log 2) => have q417 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q416 q1) :); have q659 := (HeckeWeil.Money.protectCut _ q403
     (HeckeWeil.Money.NormLemma.rr q375) q417 q658 :); have q660 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q16) _ q379 _ (@HeckeWeil.Money.Bridge.dyadic _ q21 q22 (@HeckeWeil.Money.Bridge.right q21) 1)
     (HeckeWeil.Money.DB.mulPP _ _ q100 q142) q659 :); have q661 := (HeckeWeil.Money.stepLL _ _ _ q365 (HeckeWeil.Money.payLe _ _ _ _ _ _ q368 q373 q660) :); have q662 := (HeckeWeil.Money.stepTL _ _ _ q254
     (HeckeWeil.Money.stepLL _ _ _ q341 q661) :); have q663 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q74 q170) q662 :); (HeckeWeil.Money.crash _ q663 :)
   exact Classical.byContradiction q664)

set_option maxHeartbeats 4000000 in
lemma penalty_small :
    (∫ z, r.penalty n z (r.predictor n z)) ≤ 1/p.P^70 := by
  have h := r.model_loss n (Nat.zero_le _)
  rw [scale_zero] at h
  have := ρ_pos p
  have := N_pos ι
  have := M_pos p
  have := scale_pos (steps p)
  have := p.P_pos
  apply (r.transfer_track n (scale_pos (steps p)) (r.model n 0) (r.model_box n _)).trans
  rw [div_mul_eq_mul_div]
  apply (add_le_add (add_le_add (add_le_add_left h _)
    (mul_le_mul_of_nonneg_left (r.cohere n) (by positivity)))
    ((mul_le_mul_of_nonneg_left (add_le_add_left (r.model_loss n le_rfl) _) (by positivity)).trans
      (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right r.tiny_scale (ρ_pos p).le) (by positivity)))).trans
  (set_option backward.isDefEq.respectTransparency false in
   rename_i qi1 _ qi2 _
   let q2 := Param.P p ^ 800
   have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 2)
   have q4 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 1)
   let q5 := 1 / q2 + 4 * M p * (4 * θ p * M p) + 3 * M p * (1 / Param.P p ^ 76) + 1 / Param.P p ^ 100 / ρ p * (1 / q2 + 4 * M p * (3 * M p))
   let q6 : ℝ := Nat.cast (Param.r p)
   let q7 := log q6
   let q8 := q6 ^ 100
   let q9 := q8 ^ 70
   let q10 := log q9
   let q11 := HeckeWeil.Money.scale 1 q10
   have q12 := HeckeWeil.Money.payLeft _ _ _ q11 _ (HeckeWeil.Money.payLeaf 0 247800 q7)
   let q13 := log q8
   let q14 := HeckeWeil.Money.scale 2708 q13
   let q15 : ℝ := Nat.cast p.t
   let q16 := log (HeckeWeil.Money.NormLemma.qp 1 0) * q15
   let q17 := HeckeWeil.Money.scale 247800 q16
   let q18 := q17 + HeckeWeil.Money.scale 5 (log 1)
   let q19 := HeckeWeil.Money.scale 12 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q18
   have q20 := HeckeWeil.Money.payRight _ _ _ q19 _ (HeckeWeil.Money.payRight _ _ _ q14 _ q12)
   let q21 := q9⁻¹
   let q22 := log q21
   let q23 := HeckeWeil.Money.scale 3 q22
   let q24 := q8 ^ 800
   let q25 := log q24
   let q26 := HeckeWeil.Money.scale 3 q25
   let q27 := q24⁻¹
   let q28 := log q27
   let q29 := HeckeWeil.Money.scale 3 q28
   let q30 := q26 + q29
   let q31 := q8 ^ 80
   let q32 := log q31
   let q33 := HeckeWeil.Money.scale 2 q32
   let q34 := q31⁻¹
   let q35 := log q34
   let q36 := HeckeWeil.Money.scale 2 q35
   let q37 := q8 ^ 2
   let q38 := log q37
   let q39 := HeckeWeil.Money.scale 4 q38
   let q40 := q36 + q39
   let q41 := q33 + q40
   let q42 := q23 + q30 + q41
   let q43 := q37 * q37
   let q44 := log q43
   let q45 := HeckeWeil.Money.scale 2 q44
   let q46 := q34 * q43
   let q47 := log q46
   let q48 := HeckeWeil.Money.scale 2 q47
   let q49 := HeckeWeil.Money.NormLemma.qp 15 0 * q46
   let q50 := log q49
   let q51 := HeckeWeil.Money.scale 2 q50
   let q52 := q48 + q51
   let q53 := q45 + q52
   let q54 := log (ρ p)⁻¹
   let q55 := HeckeWeil.Money.scale 3 q54
   let q56 := log (ρ p)
   let q57 := HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + (q55 + HeckeWeil.Money.scale 3 q56)
   let q58 := q8 ^ 100
   let q59 := log q58
   let q60 := HeckeWeil.Money.scale 3 q59
   let q61 := q58⁻¹
   let q62 := log q61
   let q63 := HeckeWeil.Money.scale 3 q62
   let q64 := (ρ p)⁻¹ * q61
   let q65 := log q64
   let q66 := HeckeWeil.Money.scale 3 q65
   let q67 := q63 + q66
   let q68 := q60 + q67
   let q69 := HeckeWeil.Money.NormLemma.qp 11 0 * q43
   let q70 := q27 + q69
   let q71 := q70 * q64
   let q72 := log q71
   let q73 := log q70
   let q74 := HeckeWeil.Money.scale 3 q72 + HeckeWeil.Money.scale 3 q73
   let q75 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q15)
   let q76 := HeckeWeil.Money.scale 247800 q75
   let q77 := q76 + HeckeWeil.Money.scale 3 (log (HeckeWeil.Money.NormLemma.qp 0 1))
   let q78 := q74 + q77
   let q79 := q68 + q78
   let q80 := q53 + q57 + q79
   have q81 := HeckeWeil.Money.payLeft _ _ _ q80 _ (HeckeWeil.Money.payLeft _ _ _ q42 _ q20)
   let q82 := HeckeWeil.Money.scale 0 q7
   let q83 := q82 + q11
   let q84 := q14 + q83
   let q85 := q19 + q84
   let q86 := q14 + (HeckeWeil.Money.scale 247800 q7 + q11)
   let q87 := q19 + q86
   have q88 := HeckeWeil.Money.payScale 2478 100 (q85 + q42 + q80) (q87 + q42 + q80) q7 q81
   have q89 := HeckeWeil.Money.payLeft _ _ _ q42 _ (@HeckeWeil.Money.payRight 2478 q84 _ q19 q13 (@HeckeWeil.Money.payLeft 2478 q14 _ q83 q13 (@HeckeWeil.Money.payLeaf 2708 2478 q13)))
   have q90 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q6 100)
   have q91 := HeckeWeil.Money.payLe _ _ _ _ _ _ q88 (HeckeWeil.Money.payLeft _ _ _ q80 _ q89) q90
   have q92 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5186 q13) _ (@HeckeWeil.Money.payRight 1 _ q11 q82 q10 (@HeckeWeil.Money.payLeaf 0 1 q10))
   have q93 := HeckeWeil.Money.payLeft _ _ _ q42 _ (HeckeWeil.Money.payRight _ _ _ q19 _ q92)
   let q94 := HeckeWeil.Money.scale 0 q10
   let q95 := q82 + q94
   have q96 := HeckeWeil.Money.payLeft _ _ _ q95 _ (HeckeWeil.Money.payLeaf 5186 70 q13)
   have q97 := HeckeWeil.Money.payLeft _ _ _ q42 _ (HeckeWeil.Money.payRight _ _ _ q19 _ q96)
   let q98 := HeckeWeil.Money.scale 5256 q13
   have q99 := HeckeWeil.Money.payScale 1 70 (q19 + (HeckeWeil.Money.scale 5186 q13 + q95) + q42 + q80) (q19 + (q98 + q95) + q42 + q80) q13 (HeckeWeil.Money.payLeft _ _ _ q80 _ q97)
   have q100 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q8 70)
   have q101 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q80 _ q93) q99 q100
   have q102 := HeckeWeil.Money.payRight _ _ _ q82 _ (HeckeWeil.Money.payLeaf 0 1 q10)
   have q103 := HeckeWeil.Money.payRight _ _ _ q19 _ (HeckeWeil.Money.payRight _ _ _ q98 _ q102)
   have q104 := HeckeWeil.Money.payLeft _ _ _ q80 _ (HeckeWeil.Money.payLeft _ _ _ q42 _ q103)
   let q105 := q19 + (q98 + q83)
   have q106 := HeckeWeil.Money.payRight _ _ _ q105 _ (@HeckeWeil.Money.payLeft 1 _ _ q41 q22 (@HeckeWeil.Money.payLeft 1 q23 _ q30 q22 (@HeckeWeil.Money.payLeaf 3 1 q22)))
   have q107 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q104) (HeckeWeil.Money.payLeft _ _ _ q80 _ q106) (@HeckeWeil.Money.flipEq q22 _ (@log_inv q9))
   have q108 := HeckeWeil.Money.stepLL _ _ _ q91 (HeckeWeil.Money.stepLL _ _ _ q101 q107)
   let q109 := HeckeWeil.Money.scale 4 q22
   let q110 := q109 + q30 + q41
   have q111 := HeckeWeil.Money.payLeft _ _ _ q110 _ (@HeckeWeil.Money.payRight 2400 _ _ q19 q13 (@HeckeWeil.Money.payLeft 2400 _ q98 q83 q13 (@HeckeWeil.Money.payLeaf 2856 2400 q13)))
   let q112 := q19 + (HeckeWeil.Money.scale 2856 q13 + q83)
   have q113 := HeckeWeil.Money.payScale 3 800 (q112 + q110 + q80) (q105 + q110 + q80) q13 (HeckeWeil.Money.payLeft _ _ _ q80 _ q111)
   have q114 := HeckeWeil.Money.payLeft _ _ _ q41 _ (@HeckeWeil.Money.payRight 3 q30 _ q109 q25 (@HeckeWeil.Money.payLeft 3 q26 _ q29 q25 (@HeckeWeil.Money.payLeaf 3 3 q25)))
   have q115 := HeckeWeil.Money.payLeft _ _ _ q80 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q114)
   have q116 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q8 800)
   let q117 := HeckeWeil.Money.scale 6 q25
   have q118 := HeckeWeil.Money.payRight _ _ _ q117 _ (HeckeWeil.Money.payLeaf 0 3 q28)
   have q119 := HeckeWeil.Money.payLeft _ _ _ q41 _ (HeckeWeil.Money.payRight _ _ _ q109 _ q118)
   have q120 := HeckeWeil.Money.payLeft _ _ _ q80 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q119)
   let q121 := HeckeWeil.Money.scale 0 q28
   have q122 := HeckeWeil.Money.payLeft _ _ _ q121 _ (HeckeWeil.Money.payLeaf 3 3 q25)
   have q123 := HeckeWeil.Money.payLeft _ _ _ q41 _ (HeckeWeil.Money.payRight _ _ _ q109 _ q122)
   have q124 := HeckeWeil.Money.payLeft _ _ _ q80 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q123)
   have q125 := HeckeWeil.Money.payLe _ _ _ _ _ _ q120 (HeckeWeil.Money.payNeg _ _ _ _ q124) (@HeckeWeil.Money.weakenEq q28 _ (@log_inv q24))
   let q126 := q26 + q121
   let q127 := q109 + q126
   have q128 := HeckeWeil.Money.payRight _ _ _ q127 _ (@HeckeWeil.Money.payLeft 2 _ q33 q40 q32 (@HeckeWeil.Money.payLeaf 0 2 q32))
   have q129 := HeckeWeil.Money.payLeft _ _ _ q80 _ (HeckeWeil.Money.payRight _ _ _ q112 _ q128)
   let q130 := HeckeWeil.Money.scale 0 q32
   let q131 := q127 + (q130 + q40)
   have q132 := HeckeWeil.Money.payLeft _ _ _ q131 _ (@HeckeWeil.Money.payRight 160 _ _ q19 q13 (@HeckeWeil.Money.payLeft 160 _ _ q83 q13 (@HeckeWeil.Money.payLeaf 2856 160 q13)))
   let q133 := q19 + (HeckeWeil.Money.scale 3016 q13 + q83)
   have q134 := HeckeWeil.Money.payScale 2 80 (q112 + q131 + q80) (q133 + q131 + q80) q13 (HeckeWeil.Money.payLeft _ _ _ q80 _ q132)
   have q135 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q8 80)
   have q136 := HeckeWeil.Money.stepLL _ _ _ q125 (HeckeWeil.Money.payLe _ _ _ _ _ _ q129 q134 q135)
   have q137 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q113 q115 q116) q136
   have q138 := HeckeWeil.Money.payRight _ _ _ q127 _ (@HeckeWeil.Money.payRight 2 q40 _ q33 q35 (@HeckeWeil.Money.payLeft 2 q36 _ q39 q35 (@HeckeWeil.Money.payLeaf 2 2 q35)))
   have q139 := HeckeWeil.Money.payLeft _ _ _ q80 _ (HeckeWeil.Money.payRight _ _ _ q133 _ q138)
   have q140 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 2 _ _ q32 (@HeckeWeil.Money.payLeft 2 _ _ q80 q32 (@HeckeWeil.Money.payRight 2 q131 _ q133 q32 q128))) q139 (@HeckeWeil.Money.flipEq q35 _ (@log_inv q31))
   let q141 := HeckeWeil.Money.scale 4 q35
   let q142 := q127 + (q33 + (q141 + q39))
   have q143 := HeckeWeil.Money.payLeft _ _ _ q142 _ (@HeckeWeil.Money.payRight 8 _ _ q19 q13 (@HeckeWeil.Money.payLeft 8 _ _ q83 q13 (@HeckeWeil.Money.payLeaf 3008 8 q13)))
   let q144 := q19 + (HeckeWeil.Money.scale 3008 q13 + q83)
   have q145 := HeckeWeil.Money.payScale 4 2 (q144 + q142 + q80) (q133 + q142 + q80) q13 (HeckeWeil.Money.payLeft _ _ _ q80 _ q143)
   have q146 := HeckeWeil.Money.payRight _ _ _ q127 _ (@HeckeWeil.Money.payRight 4 _ _ q33 q38 (@HeckeWeil.Money.payRight 4 q39 _ q141 q38 (@HeckeWeil.Money.payLeaf 4 4 q38)))
   have q147 := HeckeWeil.Money.payLeft _ _ _ q80 _ (HeckeWeil.Money.payRight _ _ _ q144 _ q146)
   have q148 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q8 2)
   have q149 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3 q56) _ (HeckeWeil.Money.payLeaf 0 3 q54)
   have q150 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 15 0))) _ q149
   have q151 := HeckeWeil.Money.payLeft _ _ _ q79 _ (HeckeWeil.Money.payRight _ _ _ q53 _ q150)
   let q152 := q127 + (q33 + (q141 + HeckeWeil.Money.scale 8 q38))
   let q153 := q144 + q152
   let q154 := HeckeWeil.Money.scale 0 q54
   have q155 := HeckeWeil.Money.payRight _ _ _ q154 _ (HeckeWeil.Money.payLeaf 0 3 q56)
   have q156 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 15 0))) _ q155
   have q157 := HeckeWeil.Money.payLeft _ _ _ q79 _ (HeckeWeil.Money.payRight _ _ _ q53 _ q156)
   have q158 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q153 _ q157)
   have q159 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q153 _ q151) q158 (HeckeWeil.Money.weakenEq _ _ (log_inv (ρ p)))
   have q160 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q145 q147 q148) q159
   have q161 := HeckeWeil.Money.payLeft _ _ _ q152 _ (@HeckeWeil.Money.payRight 300 q84 _ q19 q13 (@HeckeWeil.Money.payLeft 300 q14 _ q83 q13 (@HeckeWeil.Money.payLeaf 2708 300 q13)))
   let q162 := HeckeWeil.Money.scale 0 q56
   let q163 := q154 + q162
   let q164 := q53 + (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q163)
   let q165 := q164 + q79
   let q166 := q85 + q152
   have q167 := HeckeWeil.Money.payScale 3 100 (q166 + q165) (q153 + q165) q13 (HeckeWeil.Money.payLeft _ _ _ q165 _ q161)
   have q168 := HeckeWeil.Money.payRight _ _ _ q164 _ (@HeckeWeil.Money.payLeft 3 q68 _ q78 q59 (@HeckeWeil.Money.payLeft 3 q60 _ q67 q59 (@HeckeWeil.Money.payLeaf 3 3 q59)))
   have q169 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q8 100)
   have q170 := HeckeWeil.Money.payLe _ _ _ _ _ _ q167 (HeckeWeil.Money.payRight _ _ _ q166 _ q168) q169
   let q171 := HeckeWeil.Money.scale 6 q59
   have q172 := HeckeWeil.Money.payRight _ _ _ q171 _ (@HeckeWeil.Money.payLeft 3 _ q63 q66 q62 (@HeckeWeil.Money.payLeaf 0 3 q62))
   have q173 := HeckeWeil.Money.payRight _ _ _ q164 _ (HeckeWeil.Money.payLeft _ _ _ q78 _ q172)
   let q174 := HeckeWeil.Money.scale 0 q62
   let q175 := q174 + q66
   have q176 := HeckeWeil.Money.payLeft _ _ _ q175 _ (HeckeWeil.Money.payLeaf 3 3 q59)
   have q177 := HeckeWeil.Money.payRight _ _ _ q164 _ (HeckeWeil.Money.payLeft _ _ _ q78 _ q176)
   have q178 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q166 _ q177)
   have q179 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q166 _ q173) q178 (@HeckeWeil.Money.weakenEq q62 _ (@log_inv q58))
   have q180 := HeckeWeil.Money.payRight _ _ _ q17 _ (HeckeWeil.Money.payLeaf 5 5 (log 1))
   have q181 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 12 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q180
   have q182 := HeckeWeil.Money.payLeft _ _ _ q152 _ (HeckeWeil.Money.payLeft _ _ _ q84 _ q181)
   let q183 := q60 + q175
   let q184 := q164 + (q183 + q78)
   have q185 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 5 _) (HeckeWeil.Money.payLeft _ _ _ q184 _ q182) (HeckeWeil.Money.flipEq _ _ log_one)
   have q186 := HeckeWeil.Money.payRight _ _ _ q17 _ (HeckeWeil.Money.payLeaf 7 3 (log 1))
   have q187 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 15 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q186
   have q188 := HeckeWeil.Money.payLeft _ _ _ q152 _ (HeckeWeil.Money.payLeft _ _ _ q84 _ q187)
   have q189 := HeckeWeil.Money.payLeaf 12 3 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q190 := HeckeWeil.Money.payLeft _ _ _ (q17 + HeckeWeil.Money.scale 10 (log 1)) _ q189
   have q191 := HeckeWeil.Money.payLeft _ _ _ q152 _ (HeckeWeil.Money.payLeft _ _ _ q84 _ q190)
   have q192 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q184 _ q191)
   have q193 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q184 _ q188) q192
   have q194 := HeckeWeil.Money.payRight _ _ _ q183 _ (@HeckeWeil.Money.payRight 3 q77 _ q74 _ (@HeckeWeil.Money.payRight 3 _ _ q76 _ (@HeckeWeil.Money.payLeaf 3 3 _)))
   have q195 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 15 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q17 + HeckeWeil.Money.scale 7 (log 1)) + q84 + q152) _ (HeckeWeil.Money.payRight _ _ _ q164 _ q194)
   have q196 := HeckeWeil.Money.payLe _ _ _ _ _ _ q193 q195 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.ratLog 0 1))
   have q197 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q170 q179) (HeckeWeil.Money.stepLL _ _ _ q185 q196)
   have q198 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q140 q160) q197
   have q199 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q108 q137) q198
   have q200 := HeckeWeil.Money.payLeaf 7 8 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q201 := HeckeWeil.Money.payLeft _ _ _ q84 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q200)
   let q202 := q183 + (q74 + (q76 + HeckeWeil.Money.scale 6 (log (HeckeWeil.Money.NormLemma.qp 0 1))))
   let q203 := q164 + q202
   have q204 := HeckeWeil.Money.payLeft _ _ _ q203 _ (HeckeWeil.Money.payLeft _ _ _ q152 _ q201)
   let q205 := HeckeWeil.Money.scale 7 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q18
   let q206 := q205 + q84 + q152
   have q207 := HeckeWeil.Money.payScale 2 4 (q206 + q203) (HeckeWeil.Money.scale 15 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q18 + q84 + q152 + q203) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q204
   have q208 := HeckeWeil.Money.payRight _ _ _ q17 _ (HeckeWeil.Money.payLeaf 5 2 (log 1))
   have q209 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 15 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q208
   have q210 := HeckeWeil.Money.payLeft _ _ _ q152 _ (HeckeWeil.Money.payLeft _ _ _ q84 _ q209)
   have q211 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q207 (HeckeWeil.Money.payLeft _ _ _ q203 _ q210)
   have q212 := HeckeWeil.Money.payLeaf 2 2 (log (HeckeWeil.Money.NormLemma.qp 15 0))
   have q213 := HeckeWeil.Money.payRight _ _ _ q53 _ (HeckeWeil.Money.payLeft _ _ _ q163 _ q212)
   have q214 := HeckeWeil.Money.payRight _ _ _ q206 _ (HeckeWeil.Money.payLeft _ _ _ q202 _ q213)
   have q215 := HeckeWeil.Money.payLe _ _ _ _ _ _ q211 q214 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.LogConst.splitLog 15 1 4 0 rfl))
   have q216 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5 (log 1)) _ (HeckeWeil.Money.payLeaf 0 247800 q16)
   have q217 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 7 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q216
   have q218 := HeckeWeil.Money.payLeft _ _ _ q152 _ (HeckeWeil.Money.payLeft _ _ _ q84 _ q217)
   let q219 := HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q163
   let q220 := q53 + q219
   have q221 := HeckeWeil.Money.payLeft _ _ _ (q220 + q202) _ q218
   have q222 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6 (log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payLeaf 247800 247800 q75)
   have q223 := HeckeWeil.Money.payRight _ _ _ q183 _ (HeckeWeil.Money.payRight _ _ _ q74 _ q222)
   let q224 := HeckeWeil.Money.scale 0 q16
   let q225 := q224 + HeckeWeil.Money.scale 5 (log 1)
   let q226 := HeckeWeil.Money.scale 7 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q225
   let q227 := q226 + q84
   have q228 := HeckeWeil.Money.payRight _ _ _ (q227 + q152) _ (HeckeWeil.Money.payRight _ _ _ q220 _ q223)
   have q229 := HeckeWeil.Money.NormLemma.ticomm q15 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q230 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q231 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q229 q230)
   have q232 := HeckeWeil.Money.payRight _ _ _ q127 _ (@HeckeWeil.Money.payRight 2 _ _ q33 q38 (@HeckeWeil.Money.payRight 2 q39 _ q141 q38 (@HeckeWeil.Money.payLeaf 4 2 q38)))
   let q233 := HeckeWeil.Money.scale 495600 q75
   let q234 := q233 + HeckeWeil.Money.scale 6 (log (HeckeWeil.Money.NormLemma.qp 0 1))
   let q235 := q74 + q234
   let q236 := q183 + q235
   let q237 := q220 + q236
   have q238 := HeckeWeil.Money.payLeft _ _ _ q237 _ (HeckeWeil.Money.payRight _ _ _ q227 _ q232)
   have q239 := HeckeWeil.Money.payRight _ _ _ q127 _ (@HeckeWeil.Money.payRight 2 _ _ q33 q38 (@HeckeWeil.Money.payRight 2 _ _ q141 q38 (@HeckeWeil.Money.payLeaf 6 2 q38)))
   have q240 := HeckeWeil.Money.payLeft _ _ _ q237 _ (HeckeWeil.Money.payRight _ _ _ q227 _ q239)
   have q241 := HeckeWeil.Money.payLeft _ _ _ q236 _ (@HeckeWeil.Money.payLeft 2 q53 _ q219 q44 (@HeckeWeil.Money.payLeft 2 q45 _ q52 q44 (@HeckeWeil.Money.payLeaf 2 2 q44)))
   have q242 := HeckeWeil.Money.payRight _ _ _ (q227 + q142) _ q241
   have q243 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q244 := HeckeWeil.Money.NormLemma.tr _ _ _ q243 (HeckeWeil.Money.NormLemma.rpnat q6 99)
   have q245 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q6 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q244
   have q246 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q245 (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q247 := HeckeWeil.Money.NormLemma.tr _ _ _ q246 (HeckeWeil.Money.NormLemma.rpnat q8 1)
   let q248 := Param.X p ^ 100
   have q249 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q248 (Nat.cast (OfNat.ofNat (nat_lit 2)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 2) q247
   have q250 := HeckeWeil.Money.Translate.r_lt _ (M p) _ _ (HeckeWeil.Money.NormLemma.rr 0) q249
   have q251 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.Translate.yes _ _ q250 qi2) (HeckeWeil.Money.Translate.yes _ _ q250 qi2)
   have q252 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q251)
   have q253 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q238 q240) q242 q252
   have q254 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q221 q228 q231) q253
   have q255 := HeckeWeil.Money.payLeft _ _ _ q219 _ (@HeckeWeil.Money.payRight 2 q52 _ q45 q47 (@HeckeWeil.Money.payLeft 2 q48 _ q51 q47 (@HeckeWeil.Money.payLeaf 2 2 q47)))
   let q256 := q127 + q41
   let q257 := q227 + q256
   have q258 := HeckeWeil.Money.payRight _ _ _ q257 _ (HeckeWeil.Money.payLeft _ _ _ q236 _ q255)
   have q259 := HeckeWeil.Money.Translate.r_lt _ (Param.P p) _ _ (HeckeWeil.Money.NormLemma.rr 0) q245
   have q260 := HeckeWeil.Money.DB.evenPos _ 80 (HeckeWeil.Money.Translate.yes _ _ q259 this)
   have q261 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q31) q260
   have q262 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q261 q251)
   have q263 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payPlus 2 _ _ _ q35 q44 (@HeckeWeil.Money.payLeft 2 _ _ q237 q35 (@HeckeWeil.Money.payRight 2 _ q142 q227 q35 q138)) q242) q258 (HeckeWeil.Money.flipEq _ _ q262)
   have q264 := HeckeWeil.Money.payLeft _ _ _ q235 _ (@HeckeWeil.Money.payRight 3 _ q175 q60 q65 (@HeckeWeil.Money.payRight 3 _ q66 q174 q65 (@HeckeWeil.Money.payLeaf 0 3 q65)))
   let q265 := HeckeWeil.Money.scale 4 q47 + q51
   let q266 := q45 + q265
   have q267 := HeckeWeil.Money.payRight _ _ _ (q266 + q219) _ q264
   let q268 := HeckeWeil.Money.scale 0 q65
   let q269 := q174 + q268
   have q270 := HeckeWeil.Money.payLeft _ _ _ (q60 + q269 + q235) _ (@HeckeWeil.Money.payRight 3 q219 _ q266 q54 (@HeckeWeil.Money.payRight 3 q163 _ _ q54 (@HeckeWeil.Money.payLeft 3 q154 q55 q162 q54 (HeckeWeil.Money.payLeaf 0 3 q54))))
   have q271 := HeckeWeil.Money.payLeft _ _ _ q235 _ (@HeckeWeil.Money.payRight 3 q269 _ q60 q62 (@HeckeWeil.Money.payLeft 3 q174 q63 q268 q62 (@HeckeWeil.Money.payLeaf 0 3 q62)))
   let q272 := q55 + q162
   let q273 := HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q272
   have q274 := HeckeWeil.Money.payRight _ _ _ (q266 + q273) _ q271
   have q275 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q257 _ q270) (HeckeWeil.Money.payRight _ _ _ q257 _ q274)
   have q276 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame (ρ p)) qi1
   have q277 := HeckeWeil.Money.DB.evenPos _ 100 (HeckeWeil.Money.Translate.yes _ _ q259 this)
   have q278 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q58) q277
   have q279 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q276 q278)
   have q280 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q257 _ q267) q275 (HeckeWeil.Money.weakenEq _ _ q279)
   let q281 := q63 + q268
   let q282 := q60 + q281
   let q283 := q282 + q235
   have q284 := HeckeWeil.Money.payLeft _ _ _ q283 _ (@HeckeWeil.Money.payRight 2 _ q273 q53 _ (@HeckeWeil.Money.payLeft 2 _ _ q272 _ q212))
   have q285 := HeckeWeil.Money.payRight _ _ _ q45 _ (@HeckeWeil.Money.payLeft 2 q48 _ q51 q47 (@HeckeWeil.Money.payLeaf 2 2 q47))
   have q286 := HeckeWeil.Money.payLeft _ _ _ q283 _ (HeckeWeil.Money.payLeft _ _ _ q273 _ q285)
   have q287 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q257 _ q284) (HeckeWeil.Money.payRight _ _ _ q257 _ q286)
   let q288 := HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q272
   have q289 := HeckeWeil.Money.payLeft _ _ _ q288 _ (@HeckeWeil.Money.payRight 2 q52 _ q45 q50 (@HeckeWeil.Money.payRight 2 q51 _ q48 q50 (@HeckeWeil.Money.payLeaf 2 2 q50)))
   have q290 := HeckeWeil.Money.payRight _ _ _ q257 _ (HeckeWeil.Money.payLeft _ _ _ q283 _ q289)
   have q291 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 15 0 q46) (HeckeWeil.Money.DB.mulPP _ _ q261 q251)
   have q292 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q291)
   have q293 := HeckeWeil.Money.stepLL _ _ _ q280 (HeckeWeil.Money.payLe _ _ _ _ _ _ q287 q290 q292)
   have q294 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q215 q254) (HeckeWeil.Money.stepLL _ _ _ q263 q293)
   have q295 := HeckeWeil.Money.payRight _ _ _ q282 _ (@HeckeWeil.Money.payLeft 3 _ q74 q234 q72 (@HeckeWeil.Money.payLeft 3 _ _ _ q72 (@HeckeWeil.Money.payLeaf 0 3 q72)))
   let q296 := q48 + HeckeWeil.Money.scale 4 q50
   let q297 := q45 + q296
   let q298 := q297 + q288
   have q299 := HeckeWeil.Money.payRight _ _ _ q257 _ (HeckeWeil.Money.payRight _ _ _ q298 _ q295)
   let q300 := HeckeWeil.Money.scale 0 q72
   have q301 := HeckeWeil.Money.payRight _ _ _ q300 _ (HeckeWeil.Money.payLeaf 3 3 q73)
   have q302 := HeckeWeil.Money.payRight _ _ _ q282 _ (HeckeWeil.Money.payLeft _ _ _ q234 _ q301)
   have q303 := HeckeWeil.Money.payRight _ _ _ q257 _ (HeckeWeil.Money.payRight _ _ _ q298 _ q302)
   have q304 := HeckeWeil.Money.payRight _ _ _ q63 _ (HeckeWeil.Money.payLeaf 0 3 q65)
   let q305 := q300 + HeckeWeil.Money.scale 6 q73
   have q306 := HeckeWeil.Money.payLeft _ _ _ (q305 + q234) _ (HeckeWeil.Money.payRight _ _ _ q60 _ q304)
   have q307 := HeckeWeil.Money.payRight _ _ _ q257 _ (HeckeWeil.Money.payRight _ _ _ q298 _ q306)
   have q308 := HeckeWeil.Money.DB.evenPos _ 800 (HeckeWeil.Money.Translate.yes _ _ q259 this)
   have q309 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q24) q308
   have q310 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.scaleSame 11 0 q43) (HeckeWeil.Money.DB.square q37)
   have q311 := HeckeWeil.Money.DB.mulPP _ _ (HeckeWeil.Money.DB.addPN _ _ q309 q310) (HeckeWeil.Money.DB.mulPP _ _ q276 q278)
   have q312 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q311)
   have q313 := HeckeWeil.Money.payLe _ _ _ _ _ _ q299 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q303 q307) q312
   have q314 := HeckeWeil.Money.payRight _ _ _ q68 _ (@HeckeWeil.Money.payRight 3 _ q234 q305 _ (@HeckeWeil.Money.payRight 3 _ _ q233 _ (@HeckeWeil.Money.payLeaf 3 3 _)))
   have q315 := HeckeWeil.Money.payRight _ _ _ q257 _ (HeckeWeil.Money.payRight _ _ _ q298 _ q314)
   have q316 := HeckeWeil.Money.payRight _ _ _ q55 _ (HeckeWeil.Money.payLeaf 0 3 q56)
   have q317 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 15 0))) _ q316
   have q318 := HeckeWeil.Money.payLeft _ _ _ (q68 + (q305 + (q233 + HeckeWeil.Money.scale 3 (log (HeckeWeil.Money.NormLemma.qp 0 1))))) _ (HeckeWeil.Money.payRight _ _ _ q297 _ q317)
   have q319 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q320 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q321 := HeckeWeil.Money.NormLemma.tr _ _ _ q320 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
   have q322 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q321
   have q323 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 1)
   have q324 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q322 q323)
   have q325 := HeckeWeil.Money.Translate.r_lt _ _ _ _ q324 (HeckeWeil.Money.NormLemma.rr (ρ p))
   have q326 := HeckeWeil.Money.Translate.yes _ _ q325 (ρ_half p)
   have q327 := HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.NormLemma.qp_pos 0 1) q326
   have q328 := HeckeWeil.Money.payLt _ _ _ _ _ _ q315 (HeckeWeil.Money.payRight _ _ _ q257 _ q318) q327
   let q329 := q297 + q57
   have q330 := HeckeWeil.Money.payRight _ _ _ q329 _ (@HeckeWeil.Money.payRight 247800 _ _ q68 q75 (@HeckeWeil.Money.payRight 247800 q77 _ q305 q75 (@HeckeWeil.Money.payLeft 247800 q76 q233 _ q75
     (HeckeWeil.Money.payLeaf 247800 247800 q75))))
   have q331 := HeckeWeil.Money.DB.rpPos _ q15 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q332 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q15)
   have q333 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q332
   have q334 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q333
   have q335 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q6) q334
   have q336 := HeckeWeil.Money.Translate.yes _ _ q335 (Param.r_eq p)
   have q337 := HeckeWeil.Money.DB.logPosLe _ _ q331 (HeckeWeil.Money.flipEq _ _ q336)
   have q338 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q257 _ q330) (@HeckeWeil.Money.payLeft 247800 q257 _ _ q7 (@HeckeWeil.Money.payLeft 247800 q227 _ q256 q7 (@HeckeWeil.Money.payRight 247800 q84 q86 q226 q7
     (HeckeWeil.Money.payRight _ _ _ q14 _ q12)))) q337
   have q339 := HeckeWeil.Money.stepLT _ _ _ q313 (HeckeWeil.Money.stepTL _ _ _ q328 q338)
   let q345 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 13862 (ρ p)
   let q346 := q345 + (HeckeWeil.Money.scale 13862 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q347 := HeckeWeil.Money.scale 13862 1 + HeckeWeil.Money.scale 13862 (ρ p)
   let q348 := q347 + (HeckeWeil.Money.scale 13862 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q349 := HeckeWeil.Money.payScale 6931 1 q346 q348 1 (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 6931 6931 _)))
   have q350 := HeckeWeil.Money.payScale 6931 2 q346 (q345 + (HeckeWeil.Money.scale 27724 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))) (HeckeWeil.Money.NormLemma.qp 0 1)
     (@HeckeWeil.Money.payRight 13862 _ _ q345 _ (@HeckeWeil.Money.payLeft 13862 _ _ _ _ (@HeckeWeil.Money.payLeaf 13862 13862 _)))
   have q352 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeaf 0 13862 (ρ p))
   have q353 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27724 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q352
   have q354 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (ρ p)) _ (HeckeWeil.Money.payLeaf 6931 13862 1)
   have q355 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27724 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q354
   have q357 := HeckeWeil.Money.payLeaf 13862 13862 (HeckeWeil.Money.NormLemma.qp 0 1)
   have q358 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q357
   have q359 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20793 1 + HeckeWeil.Money.scale 0 (ρ p)) _ q358
   have q360 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20793 1) _ (HeckeWeil.Money.payLeaf 0 13862 (ρ p))
   have q361 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13862 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q360
   have q362 := HeckeWeil.Money.payScale 1 6931 q348 (HeckeWeil.Money.scale 20793 1 + HeckeWeil.Money.scale 13862 (ρ p) + (HeckeWeil.Money.scale 13862 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) 1 (@HeckeWeil.Money.payLeft 6931 q347 _ _ _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 13862 6931 _)))
   have q363 := HeckeWeil.Money.payScale 1 10000 q348 (q347 + (HeckeWeil.Money.scale 13862 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 20000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))) (log (HeckeWeil.Money.NormLemma.qp 1 0))
     (@HeckeWeil.Money.payRight 10000 _ _ q347 _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 10000 _)))
   have q369 := fun (q340 : HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1) = HeckeWeil.Money.scale 1 1) (q341 : ρ p < 1) (q342 : HeckeWeil.Money.NormLemma.qp 0 1 < ρ p)
     (q343 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) => have q351 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q349 q350 (HeckeWeil.Money.flipEq _ _ q340) :);
     have q356 := (HeckeWeil.Money.stepLT _ _ _ q351 (HeckeWeil.Money.payLt _ _ _ _ _ _ q353 q355 q341) :); have q368 := (fun (q344 : log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q364 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ q347 _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 10000 _))) (HeckeWeil.Money.payZero 10000 q348) q344 :); have q365 := (HeckeWeil.Money.stepTL _ _ _
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q362 q363 q343) q364 :); have q366 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q359 q361 q342) q365 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q356 q366) :) :);
     (HeckeWeil.Money.refuteLe _ _ q368 :)
   have q370 := HeckeWeil.Money.protectCut _ q369 (HeckeWeil.Money.DB.qVal 0 1) (ρ_lt_one p) q326 HeckeWeil.Money.LogConst.lower
   have q371 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q372 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q373 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q372
   have q374 := HeckeWeil.Money.NormLemma.tr _ _ _ q373 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q375 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q374
   have q376 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ q375) (HeckeWeil.Money.NormLemma.rr q15)
   have q377 := HeckeWeil.Money.Translate.yes _ _ q376 (Param.t_big p)
   have q378 := HeckeWeil.Money.DB.mulPP _ _ q370 (HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q377)
   let q379 := q329 + (q68 + (q305 + q77))
   have q380 := HeckeWeil.Money.payZero 247800 (q226 + q86 + q256 + q379)
   have q381 := HeckeWeil.Money.payLeft _ _ _ q379 _ (@HeckeWeil.Money.payLeft 247800 _ _ q256 q16 (@HeckeWeil.Money.payLeft 247800 q226 q205 q86 q16 q217))
   let q382 := q205 + q86
   have q383 := HeckeWeil.Money.payRight _ _ _ q382 _ (@HeckeWeil.Money.payLeft 3 _ q127 q41 q22 (@HeckeWeil.Money.payLeft 3 _ q109 q126 q22 (@HeckeWeil.Money.payLeaf 1 3 q22)))
   let q384 := HeckeWeil.Money.scale 1 q22
   let q385 := q384 + q126 + q41
   have q386 := HeckeWeil.Money.payLeft _ _ _ q385 _ (@HeckeWeil.Money.payLeft 6 q205 _ q86 _ (@HeckeWeil.Money.payLeft 6 _ _ q18 _ (@HeckeWeil.Money.payLeaf 7 6 _)))
   let q387 := HeckeWeil.Money.scale 13 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q18 + q86 + q385
   have q388 := HeckeWeil.Money.payScale 3 2 (q382 + q385 + q379) (q387 + q379) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q379 _ q386)
   have q389 := HeckeWeil.Money.payRight _ _ _ q68 _ (@HeckeWeil.Money.payLeft 3 q305 _ q77 q72 (@HeckeWeil.Money.payLeft 3 q300 _ _ q72 (@HeckeWeil.Money.payLeaf 0 3 q72)))
   have q390 := HeckeWeil.Money.payRight _ _ _ q387 _ (HeckeWeil.Money.payRight _ _ _ q329 _ q389)
   have q391 := HeckeWeil.Money.DB.evenPos _ 70 (HeckeWeil.Money.Translate.yes _ _ q259 this)
   have q392 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q9) q391
   let q394 := HeckeWeil.Money.scale 4 q27
   let q396 := HeckeWeil.Money.scale 4 q49
   let q398 := q8 ^ 76
   let q399 := q398⁻¹
   let q400 := q399 * q37
   let q401 := HeckeWeil.Money.NormLemma.qp 2 0 * q400
   let q402 := HeckeWeil.Money.scale 4 q401
   let q404 := q27 + q49
   let q405 := q404 + q401
   let q406 := q405 + q71
   let q411 := HeckeWeil.Money.scale 4 q71
   let q412 := q394 + q396
   have q413 := HeckeWeil.Money.payRight _ _ _ q412 _ (@HeckeWeil.Money.payLeft 4 _ _ q402 q404 (@HeckeWeil.Money.payLeaf 0 4 q404))
   let q414 := HeckeWeil.Money.scale 4 q405
   let q415 := q414 + q411
   let q416 := HeckeWeil.Money.scale 4 q406
   let q417 := HeckeWeil.Money.scale 4 q21
   let q418 := q416 + q417
   let q419 := q415 + q418
   let q420 := HeckeWeil.Money.scale 0 q404 + q402
   have q421 := HeckeWeil.Money.payLeft _ _ _ q420 _ (@HeckeWeil.Money.payLeft 4 q394 _ q396 q27 (@HeckeWeil.Money.payLeaf 4 4 q27))
   let q422 := HeckeWeil.Money.scale 8 q27
   have q423 := HeckeWeil.Money.payRight _ _ _ q422 _ (HeckeWeil.Money.payLeaf 4 4 q49)
   have q424 := HeckeWeil.Money.payLeft _ _ _ q419 _ (HeckeWeil.Money.payLeft _ _ _ q420 _ q423)
   have q425 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q419 _ q421) q424
   let q427 := q422 + HeckeWeil.Money.scale 8 q49
   have q428 := HeckeWeil.Money.payRight _ _ _ (q427 + q420) _ (@HeckeWeil.Money.payLeft 4 _ q415 q418 q405 (@HeckeWeil.Money.payLeft 4 _ q414 q411 q405 (@HeckeWeil.Money.payLeaf 0 4 q405)))
   let q429 := HeckeWeil.Money.scale 0 q405 + q411
   let q430 := q429 + q418
   have q431 := HeckeWeil.Money.payLeft _ _ _ q430 _ (@HeckeWeil.Money.payRight 4 q420 _ q427 q404 (@HeckeWeil.Money.payLeft 4 _ _ q402 q404 (@HeckeWeil.Money.payLeaf 0 4 q404)))
   let q432 := HeckeWeil.Money.scale 4 q404
   have q433 := HeckeWeil.Money.payRight _ _ _ q432 _ (HeckeWeil.Money.payLeaf 4 4 q401)
   have q434 := HeckeWeil.Money.payLeft _ _ _ q430 _ (HeckeWeil.Money.payRight _ _ _ q427 _ q433)
   have q436 := HeckeWeil.Money.payLeft _ _ _ q417 _ (HeckeWeil.Money.payLeaf 0 4 q406)
   let q437 := q427 + (q432 + HeckeWeil.Money.scale 8 q401)
   have q438 := HeckeWeil.Money.payRight _ _ _ q437 _ (HeckeWeil.Money.payRight _ _ _ q429 _ q436)
   let q439 := HeckeWeil.Money.scale 0 q406
   let q440 := q439 + q417
   have q441 := HeckeWeil.Money.payLeft _ _ _ q440 _ (@HeckeWeil.Money.payLeft 4 _ q414 q411 q405 (@HeckeWeil.Money.payLeaf 0 4 q405))
   have q442 := HeckeWeil.Money.payLeft _ _ _ q440 _ (@HeckeWeil.Money.payRight 4 q411 _ q414 q71 (@HeckeWeil.Money.payLeaf 4 4 q71))
   have q443 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q437 _ q441) (HeckeWeil.Money.payRight _ _ _ q437 _ q442)
   have q445 := HeckeWeil.Money.payRight _ _ _ q439 _ (HeckeWeil.Money.payLeaf 0 4 q21)
   let q446 := q414 + HeckeWeil.Money.scale 8 q71
   have q447 := HeckeWeil.Money.payRight _ _ _ q437 _ (HeckeWeil.Money.payRight _ _ _ q446 _ q445)
   let q450 := q432 + q402
   let q451 := q427 + q450
   have q452 := HeckeWeil.Money.payRight _ _ _ q451 _ (@HeckeWeil.Money.payRight 1 _ _ q446 q21 (@HeckeWeil.Money.payRight 1 _ _ q416 q21 (@HeckeWeil.Money.payLeaf 0 1 q21)))
   let q454 := q422 + q396 + q450
   have q455 := HeckeWeil.Money.payRight _ _ _ q454 _ (@HeckeWeil.Money.payRight 1 _ _ q446 q21 (@HeckeWeil.Money.payRight 1 _ _ q416 q21 (@HeckeWeil.Money.payLeaf 1 1 q21)))
   let q457 := q416 + HeckeWeil.Money.scale 2 q21
   have q458 := HeckeWeil.Money.payLeft _ _ _ q457 _ (@HeckeWeil.Money.payRight 4 q411 _ q414 q71 (@HeckeWeil.Money.payLeaf 4 4 q71))
   have q459 := HeckeWeil.Money.payScale 1 4 (q454 + (q415 + q457)) (q454 + (q446 + q457)) q71 (HeckeWeil.Money.payRight _ _ _ q454 _ q458)
   have q460 := HeckeWeil.Money.payRight _ _ _ q454 _ (@HeckeWeil.Money.payRight 1 q457 _ q415 q21 (@HeckeWeil.Money.payRight 1 _ _ q416 q21 (@HeckeWeil.Money.payLeaf 2 1 q21)))
   let q461 := q415 + (q416 + HeckeWeil.Money.scale 3 q21)
   have q462 := HeckeWeil.Money.payLeft _ _ _ q461 _ (@HeckeWeil.Money.payLeft 4 q412 _ q450 q27 (@HeckeWeil.Money.payLeft 4 q394 q422 q396 q27 (@HeckeWeil.Money.payLeaf 4 4 q27)))
   let q463 := q412 + q450
   have q464 := HeckeWeil.Money.payScale 1 4 (q463 + q461) (q454 + q461) q27 q462
   have q465 := HeckeWeil.Money.payRight _ _ _ q463 _ (@HeckeWeil.Money.payRight 1 _ q418 q415 q21 (@HeckeWeil.Money.payRight 1 _ q417 q416 q21 (@HeckeWeil.Money.payLeaf 3 1 q21)))
   have q470 := fun (q393 : q394 < q21) (q395 : q396 ≤ q21) (q397 : q402 < q21) (q403 : q21 < q406) (q407 : q406 = q406) (q408 : q405 = q405) (q409 : q404 = q404) => have q426 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q419 _ q413) q425 (HeckeWeil.Money.weakenEq _ _ q409) :); have q435 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q428 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q431 q434) (HeckeWeil.Money.weakenEq _ _ q408) :);
     have q444 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q438 q443 (HeckeWeil.Money.weakenEq _ _ q407) :); have q448 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q447 (@HeckeWeil.Money.payRight 4 _ _ q437 q406
     (@HeckeWeil.Money.payRight 4 _ _ q446 q406 (@HeckeWeil.Money.payLeft 4 q439 q416 _ q406 (HeckeWeil.Money.payLeaf 0 4 q406)))) q403 :); have q449 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q426 q435)
     (HeckeWeil.Money.stepLT _ _ _ q444 q448) :); have q453 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 4 _ _ q401 (@HeckeWeil.Money.payLeft 4 _ q437 _ q401 (HeckeWeil.Money.payRight _ _ _ q427 _ q433))) q452 q397 :);
     have q456 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 4 _ _ q49 (@HeckeWeil.Money.payLeft 4 _ q451 _ q49 (@HeckeWeil.Money.payLeft 4 _ q427 q450 q49 q423))) q455 q395 :); have q469 := (fun (q410 : q411 < q21) =>
     have q466 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q459 q460 q410) (HeckeWeil.Money.payLt _ _ _ _ _ _ q464 q465 q393) :); have q467 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.stepTL _ _ _ q453 q456) q466 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q449 q467) :) :); (HeckeWeil.Money.refuteLt _ _ q469 :)
   let q472 := HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q28
   have q477 := fun (q471 : q472 < q22) (q473 : 0 < q21) => have q476 := (fun (q474 : q21 ≤ q394) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q21 q22 (HeckeWeil.Money.Bridge.right q21) _ q394 q472
     (@HeckeWeil.Money.Bridge.dyadic _ q27 q28 (@HeckeWeil.Money.Bridge.right q27) 2) q473 q474) q471 :); (HeckeWeil.Money.refuteLe _ _ q476 :)
   let q479 := HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q50
   let q482 := log (HeckeWeil.Money.NormLemma.qp 15 0) + q47
   let q484 := q35 + q44
   let q486 := q38 + q38
   let q492 := HeckeWeil.Money.scale 2 q13
   let q494 := -q32
   let q496 := HeckeWeil.Money.scale 80 q13
   let q500 := -q10
   let q502 := HeckeWeil.Money.scale 70 q13
   let q504 := HeckeWeil.Money.scale 100 q7
   let q506 := HeckeWeil.Money.scale 2 q10
   have q507 := HeckeWeil.Money.payLeft _ _ _ q506 _ (HeckeWeil.Money.payLeaf 0 218400 q7)
   let q508 := q23 + q26
   let q509 := HeckeWeil.Money.scale 218400 q16
   let q510 := HeckeWeil.Money.scale 6 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q509
   let q511 := HeckeWeil.Money.scale 1 (log 1) + HeckeWeil.Money.scale 2404 q13
   let q512 := q510 + q511
   have q513 := HeckeWeil.Money.payRight _ _ _ q512 _ (HeckeWeil.Money.payLeft _ _ _ q508 _ q507)
   let q514 := HeckeWeil.Money.scale 1 q32
   let q515 := HeckeWeil.Money.scale 2 q38
   let q516 := HeckeWeil.Money.scale 1 q35 + q515
   let q517 := q29 + q514 + q516
   let q518 := HeckeWeil.Money.scale 1 q44
   let q519 := HeckeWeil.Money.scale 1 q47
   let q520 := q518 + q519
   let q521 := HeckeWeil.Money.scale 1 q50
   let q522 := HeckeWeil.Money.scale 218400 q75
   let q523 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q522
   let q524 := q520 + (q521 + q523)
   let q525 := q517 + q524
   let q526 := q82 + q506
   let q527 := q526 + q508
   let q528 := HeckeWeil.Money.scale 218400 q7 + q506
   have q529 := HeckeWeil.Money.payScale 2184 100 (q512 + q527 + q525) (q512 + (q528 + q508) + q525) q7 (HeckeWeil.Money.payLeft _ _ _ q525 _ q513)
   have q530 := HeckeWeil.Money.payLeft _ _ _ q527 _ (@HeckeWeil.Money.payRight 2184 q511 _ q510 q13 (@HeckeWeil.Money.payRight 2184 _ _ _ q13 (@HeckeWeil.Money.payLeaf 2404 2184 q13)))
   have q532 := HeckeWeil.Money.payRight _ _ _ q82 _ (HeckeWeil.Money.payLeaf 0 2 q10)
   let q533 := q510 + (HeckeWeil.Money.scale 1 (log 1) + HeckeWeil.Money.scale 4588 q13)
   have q534 := HeckeWeil.Money.payRight _ _ _ q533 _ (HeckeWeil.Money.payLeft _ _ _ q508 _ q532)
   have q535 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (log 1)) _ (HeckeWeil.Money.payLeaf 4588 140 q13)
   let q536 := q95 + q508
   have q537 := HeckeWeil.Money.payLeft _ _ _ q536 _ (HeckeWeil.Money.payRight _ _ _ q510 _ q535)
   let q538 := q510 + (HeckeWeil.Money.scale 1 (log 1) + HeckeWeil.Money.scale 4728 q13)
   have q539 := HeckeWeil.Money.payScale 2 70 (q533 + q536 + q525) (q538 + q536 + q525) q13 (HeckeWeil.Money.payLeft _ _ _ q525 _ q537)
   have q541 := HeckeWeil.Money.payRight _ _ _ q538 _ (@HeckeWeil.Money.payRight 2 q508 _ q526 q22 (@HeckeWeil.Money.payLeft 2 q23 _ q26 q22 (@HeckeWeil.Money.payLeaf 3 2 q22)))
   have q543 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (log 1)) _ (HeckeWeil.Money.payLeaf 2328 2400 q13)
   let q544 := HeckeWeil.Money.scale 5 q22
   let q545 := q544 + q26
   let q546 := q526 + q545
   have q547 := HeckeWeil.Money.payLeft _ _ _ q546 _ (HeckeWeil.Money.payRight _ _ _ q510 _ q543)
   let q548 := q510 + (HeckeWeil.Money.scale 1 (log 1) + HeckeWeil.Money.scale 2328 q13)
   let q549 := q548 + q546
   have q550 := HeckeWeil.Money.payScale 3 800 (q549 + q525) (q538 + q546 + q525) q13 (HeckeWeil.Money.payLeft _ _ _ q525 _ q547)
   have q551 := HeckeWeil.Money.payLeft _ _ _ q525 _ (@HeckeWeil.Money.payRight 3 q546 _ q548 q25 (@HeckeWeil.Money.payRight 3 q545 _ q526 q25 (@HeckeWeil.Money.payRight 3 q26 q117 q544 q25 (HeckeWeil.Money.payLeaf 3 3 q25))))
   have q554 := HeckeWeil.Money.payRight _ _ _ (q548 + (q526 + (q544 + q117))) _ (@HeckeWeil.Money.payLeft 3 _ q517 q524 q28 (@HeckeWeil.Money.payLeft 3 _ _ q516 q28 (@HeckeWeil.Money.payLeft 3 q121 q29 q514 q28
     (HeckeWeil.Money.payLeaf 0 3 q28))))
   let q555 := q121 + q514
   let q556 := q555 + q516
   have q557 := HeckeWeil.Money.payLeft _ _ _ (q556 + q524) _ (@HeckeWeil.Money.payRight 3 q546 _ q548 q25 (@HeckeWeil.Money.payRight 3 q545 _ q526 q25 (@HeckeWeil.Money.payRight 3 q26 q117 q544 q25 (HeckeWeil.Money.payLeaf 3 3 q25))))
   have q559 := HeckeWeil.Money.payLeft _ _ _ q524 _ (@HeckeWeil.Money.payLeft 1 _ q555 q516 q32 (@HeckeWeil.Money.payRight 1 q130 q514 q121 q32 (@HeckeWeil.Money.payLeaf 0 1 q32)))
   have q560 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 (log 1)) _ (HeckeWeil.Money.payLeaf 2328 80 q13)
   have q561 := HeckeWeil.Money.payLeft _ _ _ q546 _ (HeckeWeil.Money.payRight _ _ _ q510 _ q560)
   let q562 := q121 + q130 + q516 + q524
   let q563 := q510 + (HeckeWeil.Money.scale 1 (log 1) + HeckeWeil.Money.scale 2408 q13) + q546
   have q564 := HeckeWeil.Money.payScale 1 80 (q549 + q562) (q563 + q562) q13 (HeckeWeil.Money.payLeft _ _ _ q562 _ q561)
   have q566 := HeckeWeil.Money.payLeft _ _ _ q524 _ (@HeckeWeil.Money.payRight 1 q516 _ q555 q35 (@HeckeWeil.Money.payLeft 1 _ q36 q515 q35 (@HeckeWeil.Money.payLeaf 1 1 q35)))
   have q568 := HeckeWeil.Money.payLeft _ _ _ q546 _ (@HeckeWeil.Money.payRight 4 q511 _ q510 q13 (@HeckeWeil.Money.payRight 4 _ _ _ q13 (@HeckeWeil.Money.payLeaf 2404 4 q13)))
   let q569 := q555 + (q36 + q515)
   let q570 := q569 + q524
   let q571 := q512 + q546
   have q572 := HeckeWeil.Money.payScale 2 2 (q571 + q570) (q563 + q570) q13 (HeckeWeil.Money.payLeft _ _ _ q570 _ q568)
   have q573 := HeckeWeil.Money.payLeft _ _ _ q524 _ (@HeckeWeil.Money.payRight 2 _ q40 q555 q38 (@HeckeWeil.Money.payRight 2 q515 q39 q36 q38 (@HeckeWeil.Money.payLeaf 2 2 q38)))
   have q575 := HeckeWeil.Money.payLeft _ _ _ q546 _ (@HeckeWeil.Money.payRight 1 q511 _ q510 _ (@HeckeWeil.Money.payLeft 1 _ _ _ _ (@HeckeWeil.Money.payLeaf 1 1 _)))
   let q576 := q555 + q40
   let q577 := q576 + q524
   have q581 := HeckeWeil.Money.payLeft _ _ _ q546 _ (@HeckeWeil.Money.payLeft 4 _ q510 q511 _ (@HeckeWeil.Money.payLeft 4 _ _ q509 _ (@HeckeWeil.Money.payLeaf 2 4 _)))
   let q582 := HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q509 + q511
   let q583 := q582 + q546
   have q584 := HeckeWeil.Money.payScale 1 4 (q583 + q577) (q571 + q577) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q577 _ q581)
   have q585 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q584 (HeckeWeil.Money.payLeft _ _ _ q577 _ q575)
   have q586 := HeckeWeil.Money.payRight _ _ _ q520 _ (@HeckeWeil.Money.payRight 1 q523 _ q521 _ (@HeckeWeil.Money.payLeft 1 _ _ q522 _ (@HeckeWeil.Money.payLeaf 1 1 _)))
   have q587 := HeckeWeil.Money.payRight _ _ _ q583 _ (HeckeWeil.Money.payRight _ _ _ q576 _ q586)
   have q589 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 218400 q16)
   have q590 := HeckeWeil.Money.payLeft _ _ _ q546 _ (HeckeWeil.Money.payLeft _ _ _ q511 _ q589)
   have q591 := HeckeWeil.Money.payLeft _ _ _ (q576 + (q520 + (q521 + (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q522)))) _ q590
   have q592 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 15 0))) _ (HeckeWeil.Money.payLeaf 218400 218400 q75)
   have q593 := HeckeWeil.Money.payRight _ _ _ q520 _ (HeckeWeil.Money.payRight _ _ _ q521 _ q592)
   let q594 := HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q224 + q511
   let q595 := q594 + q546
   have q596 := HeckeWeil.Money.payRight _ _ _ q595 _ (HeckeWeil.Money.payRight _ _ _ q576 _ q593)
   let q598 := HeckeWeil.Money.scale 436800 q75
   let q599 := HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q598
   let q600 := q521 + q599
   let q601 := q520 + q600
   have q602 := HeckeWeil.Money.payLeft _ _ _ q601 _ (@HeckeWeil.Money.payRight 1 _ _ q555 q38 (@HeckeWeil.Money.payRight 1 q515 _ q36 q38 (@HeckeWeil.Money.payLeaf 2 1 q38)))
   have q603 := HeckeWeil.Money.payLeft _ _ _ q601 _ (@HeckeWeil.Money.payRight 1 _ q40 q555 q38 (@HeckeWeil.Money.payRight 1 _ q39 q36 q38 (@HeckeWeil.Money.payLeaf 3 1 q38)))
   have q604 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q595 _ q602) (HeckeWeil.Money.payRight _ _ _ q595 _ q603)
   have q605 := HeckeWeil.Money.payLeft _ _ _ q519 _ (HeckeWeil.Money.payLeaf 1 1 q44)
   have q606 := HeckeWeil.Money.payLeft 1 q520 (q45 + q519) q600 q44 q605
   have q607 := HeckeWeil.Money.payRight _ _ _ q595 _ (HeckeWeil.Money.payRight _ _ _ q569 _ q606)
   have q609 := HeckeWeil.Money.payLeft _ _ _ q601 _ (@HeckeWeil.Money.payRight 1 q516 _ q555 q35 (@HeckeWeil.Money.payLeft 1 _ q36 q515 q35 (@HeckeWeil.Money.payLeaf 1 1 q35)))
   have q610 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q595 _ q609) q607
   have q611 := HeckeWeil.Money.payRight _ _ _ q518 _ (HeckeWeil.Money.payLeaf 1 1 q47)
   have q612 := HeckeWeil.Money.payLeft 1 q520 (q518 + q48) q600 q47 q611
   have q613 := HeckeWeil.Money.payRight _ _ _ q595 _ (HeckeWeil.Money.payRight _ _ _ q556 _ q612)
   have q616 := HeckeWeil.Money.payLeaf 1 1 (log (HeckeWeil.Money.NormLemma.qp 15 0))
   let q617 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q598
   have q618 := HeckeWeil.Money.payRight 1 q617 q599 q521 (log (HeckeWeil.Money.NormLemma.qp 15 0)) (HeckeWeil.Money.payLeft _ _ _ q598 _ q616)
   have q619 := HeckeWeil.Money.payRight _ _ _ q556 _ (HeckeWeil.Money.payRight _ _ _ q520 _ q618)
   have q620 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q595 _ q619) q613
   have q621 := HeckeWeil.Money.payLeft _ _ _ q617 _ (HeckeWeil.Money.payLeaf 1 1 q50)
   have q622 := HeckeWeil.Money.payRight 1 (q521 + q617) (q51 + q617) q520 q50 q621
   have q623 := HeckeWeil.Money.payRight _ _ _ q595 _ (HeckeWeil.Money.payRight _ _ _ q556 _ q622)
   have q625 := HeckeWeil.Money.payRight _ _ _ q556 _ (@HeckeWeil.Money.payRight 218400 _ _ q520 q75 (@HeckeWeil.Money.payRight 218400 q523 q617 q51 q75 (@HeckeWeil.Money.payRight 218400 q522 q598 _ q75
     (HeckeWeil.Money.payLeaf 218400 218400 q75))))
   have q627 := HeckeWeil.Money.payRight _ _ _ q582 _ (@HeckeWeil.Money.payRight 3 _ q545 q528 q22 (@HeckeWeil.Money.payLeft 3 _ q544 q26 q22 (@HeckeWeil.Money.payLeaf 2 3 q22)))
   let q628 := q520 + (q51 + q523)
   let q629 := q556 + q628
   have q630 := HeckeWeil.Money.payLeaf 2 6 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q631 := HeckeWeil.Money.payLeft _ _ _ q511 _ (HeckeWeil.Money.payLeft _ _ _ q509 _ q630)
   let q632 := q528 + (HeckeWeil.Money.scale 2 q22 + q26)
   have q633 := HeckeWeil.Money.payLeft _ _ _ q629 _ (HeckeWeil.Money.payLeft _ _ _ q632 _ q631)
   let q634 := HeckeWeil.Money.scale 8 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q509 + q511 + q632
   have q635 := HeckeWeil.Money.payScale 3 2 (q582 + q632 + q629) (q634 + q629) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q633
   have q636 := HeckeWeil.Money.payLeft _ _ _ q628 _ (@HeckeWeil.Money.payLeft 3 q555 _ q516 q28 (@HeckeWeil.Money.payLeft 3 q121 q29 q514 q28 (HeckeWeil.Money.payLeaf 0 3 q28)))
   have q637 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q635 (HeckeWeil.Money.payRight _ _ _ q634 _ q636)
   have q639 := HeckeWeil.Money.payLeft _ _ _ q632 _ (@HeckeWeil.Money.payLeft 2 q510 _ q511 _ (@HeckeWeil.Money.payLeft 2 _ _ q509 _ (@HeckeWeil.Money.payLeaf 6 2 _)))
   have q640 := HeckeWeil.Money.payScale 1 2 (q512 + q632 + q525) (q634 + q525) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q525 _ q639)
   have q641 := HeckeWeil.Money.payRight _ _ _ q517 _ (@HeckeWeil.Money.payRight 1 _ _ q520 q50 (@HeckeWeil.Money.payLeft 1 q521 q51 q523 q50 (HeckeWeil.Money.payLeaf 1 1 q50)))
   have q642 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q640 (HeckeWeil.Money.payRight _ _ _ q634 _ q641)
   have q643 := HeckeWeil.Money.payRight _ _ _ q512 _ (@HeckeWeil.Money.payRight 1 _ q508 q528 q22 (@HeckeWeil.Money.payLeft 1 _ q23 q26 q22 (@HeckeWeil.Money.payLeaf 2 1 q22)))
   have q649 := fun (q478 : q479 ≤ q22) (q480 : 0 < q16) (q481 : q50 = q482) (q483 : q47 = q484) (q485 : q44 = q486) (q487 : q75 ≤ q7) (q488 : q75 = q16) (q489 : log (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q490 : log 1 = 0) (q491 : q38 = q492) (q493 : q35 = q494) (q495 : q32 = q496) (q497 : q28 = -q25) (q498 : q25 = HeckeWeil.Money.scale 800 q13) (q499 : q22 = q500) (q501 : q10 = q502)
     (q503 : q13 = q504) => have q531 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q529 (HeckeWeil.Money.payLeft _ _ _ q525 _ q530) (HeckeWeil.Money.flipEq _ _ q503) :); have q540 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q525 _ q534) q539 (HeckeWeil.Money.weakenEq _ _ q501) :); have q542 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 2 _ _ q10 (@HeckeWeil.Money.payLeft 2 _ _ q525 q10
     (@HeckeWeil.Money.payRight 2 q536 q527 q538 q10 (HeckeWeil.Money.payLeft _ _ _ q508 _ q532)))) (HeckeWeil.Money.payLeft _ _ _ q525 _ q541) (HeckeWeil.Money.flipEq _ _ q499) :); have q552 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q550 q551
     (HeckeWeil.Money.flipEq _ _ q498) :); have q553 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q531 q540) (HeckeWeil.Money.stepLL _ _ _ q542 q552) :); have q558 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q554
     (HeckeWeil.Money.payNeg _ _ _ _ q557) (@HeckeWeil.Money.weakenEq q28 _ q497) :); have q565 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q549 _ q559) q564 (HeckeWeil.Money.weakenEq _ _ q495) :);
     have q567 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 1 _ _ q32 (@HeckeWeil.Money.payRight 1 q562 _ q563 q32 q559)) (HeckeWeil.Money.payRight _ _ _ q563 _ q566) (HeckeWeil.Money.flipEq _ _ q493) :);
     have q574 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q572 (HeckeWeil.Money.payRight _ _ _ q571 _ q573) (HeckeWeil.Money.flipEq _ _ q491) :); have q578 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1 _)
     (HeckeWeil.Money.payLeft _ _ _ q577 _ q575) (HeckeWeil.Money.flipEq _ _ q490) :); have q579 := (HeckeWeil.Money.stepLL _ _ _ q567 (HeckeWeil.Money.stepLL _ _ _ q574 q578) :); have q580 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q558 q565) q579 :); have q588 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q585 q587 (@HeckeWeil.Money.flipEq _ _ q489) :); have q597 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q591 q596
     (HeckeWeil.Money.flipEq _ _ q488) :); have q608 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q604 q607 (HeckeWeil.Money.flipEq _ _ q485) :); have q614 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q610 q613 (HeckeWeil.Money.flipEq _ _ q483) :);
     have q615 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q588 q597) (HeckeWeil.Money.stepLL _ _ _ q608 q614) :); have q624 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q620 q623 (HeckeWeil.Money.flipEq _ _ q481) :);
     have q626 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q595 _ q625) (@HeckeWeil.Money.payLeft 218400 q595 _ _ q7 (@HeckeWeil.Money.payRight 218400 q546 _ q594 q7
     (@HeckeWeil.Money.payLeft 218400 q526 q528 q545 q7 q507))) q487 :); have q644 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q642 (HeckeWeil.Money.payLeft _ _ _ q525 _ q643) q478 :); have q648 := (fun (q505 : q22 ≤ q472) =>
     have q638 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q629 _ q627) q637 q505 :); have q645 := (HeckeWeil.Money.stepTL _ _ _ (@HeckeWeil.Money.payLt 218399 _ _ _ _ q16 (@HeckeWeil.Money.payZero 218400 _)
     (@HeckeWeil.Money.payLeft 218400 _ _ _ q16 (@HeckeWeil.Money.payLeft 218400 q594 q582 _ q16 (HeckeWeil.Money.payLeft _ _ _ q511 _ q589))) q480) (HeckeWeil.Money.stepLL _ _ _ q638 q644) :); have q646 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q624 q626) q645 :); have q647 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q553 q580) (HeckeWeil.Money.stepLT _ _ _ q615 q646) :); (HeckeWeil.Money.crash _ q647 :) :);
     (HeckeWeil.Money.refuteLe _ _ q648 :)
   let q652 := log q16
   let q653 := q652 + 1 + -HeckeWeil.Money.scale 128 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q654 := HeckeWeil.Money.scale 340282366920938463463374607431768211456 q653
   let q656 := log q15
   let q657 := log (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q656
   have q679 := HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 q7
   let q680 := HeckeWeil.Money.scale 113427455640312821154458202477256070485333333333333333333333333333333333333333333333333333333333332322513219649121596333263616137018135596236800 q13
   let q681 := HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q10
   let q682 := HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q32
   let q683 := HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q22 + q682
   let q684 := q681 + q683
   have q685 := HeckeWeil.Money.payLeft _ _ _ q684 _ (HeckeWeil.Money.payRight _ _ _ q680 _ q679)
   let q686 := HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 q16
   let q687 := q686 + HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 (log 1)
   let q688 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q687
   let q689 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q688
   let q690 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q38
   let q691 := HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q35 + q690
   let q692 := HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q44
   let q693 := HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q47
   let q694 := HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q50
   let q695 := q693 + q694
   let q696 := q692 + q695
   let q697 := q691 + q696
   let q698 := HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 q75
   let q699 := q698 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q700 := HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q699
   let q701 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q652
   let q702 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q656
   let q703 := q702 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q704 := q701 + q703
   let q705 := q700 + q704
   let q706 := q697 + q705
   have q707 := HeckeWeil.Money.payLeft _ _ _ q706 _ (HeckeWeil.Money.payRight _ _ _ q689 _ q685)
   let q708 := q680 + q82
   let q709 := q680 + HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 q7
   let q710 := q709 + q684
   let q711 := q689 + q710
   have q712 := HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 100 (q689 + (q708 + q684) + q706) (q711 + q706) q7 q707
   have q713 := HeckeWeil.Money.payRight _ _ _ q689 _ (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q708 _ q684 q13
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q680 _ q82 q13
     (@HeckeWeil.Money.payLeaf 113427455640312821154458202477256070485333333333333333333333333333333333333333333333333333333333332322513219649121596333263616137018135596236800 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q13)))
   have q715 := HeckeWeil.Money.payLeaf 0 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q10
   let q716 := HeckeWeil.Money.scale 121934514813336282741042567663050275771733333333333333333333333333333333333333333333333333333333332246701711122805716058258387347294495765954560 q13 + q82
   have q717 := HeckeWeil.Money.payRight _ _ _ q716 _ (HeckeWeil.Money.payLeft _ _ _ q683 _ q715)
   have q718 := HeckeWeil.Money.payLeft _ _ _ q706 _ (HeckeWeil.Money.payRight _ _ _ q689 _ q717)
   let q719 := q94 + q683
   have q720 := HeckeWeil.Money.payLeft _ _ _ q719 _ (@HeckeWeil.Money.payLeft 99249023685273718510150927167599061674666666666666666666666666666666666666666666666666666666666665782199067192981396791605664119890868646707200 _ _ q82 q13
     (@HeckeWeil.Money.payLeaf 121934514813336282741042567663050275771733333333333333333333333333333333333333333333333333333333332246701711122805716058258387347294495765954560 99249023685273718510150927167599061674666666666666666666666666666666666666666666666666666666666665782199067192981396791605664119890868646707200 q13))
   have q721 := HeckeWeil.Money.payLeft _ _ _ q706 _ (HeckeWeil.Money.payRight _ _ _ q689 _ q720)
   let q722 := HeckeWeil.Money.scale 221183538498610001251193494830649337446399999999999999999999999999999999999999999999999999999999998028900778315787112849864051467185364412661760 q13 + q82
   have q723 := HeckeWeil.Money.payScale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 70 (q689 + (q716 + q719) + q706)
     (q689 + (q722 + q719) + q706) q13 q721
   have q725 := HeckeWeil.Money.payNeg _ _ _ _ (@HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 _ _ q706 q10
     (@HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 _ _ q689 q10
     (@HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q719 q684 q722 q10 (HeckeWeil.Money.payLeft _ _ _ q683 _ q715))))
   have q726 := HeckeWeil.Money.payRight _ _ _ q722 _ (@HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q683 _ q681 q22
     (@HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 _ _ q682 q22
     (@HeckeWeil.Money.payLeaf 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q22)))
   have q727 := HeckeWeil.Money.payLeft _ _ _ q706 _ (HeckeWeil.Money.payRight _ _ _ q689 _ q726)
   let q729 := HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q22
   let q730 := q681 + (q729 + q682)
   have q731 := HeckeWeil.Money.payLeft _ _ _ q730 _ (@HeckeWeil.Money.payLeft 113427455640312821154458202477256070485333333333333333333333333333333333333333333333333333333333332322513219649121596333263616137018135596236800 _ _ q82 q13
     (@HeckeWeil.Money.payLeaf 107756082858297180096735292353393266961066666666666666666666666666666666666666666666666666666666665706387558666665516516600435330167228816424960 113427455640312821154458202477256070485333333333333333333333333333333333333333333333333333333333332322513219649121596333263616137018135596236800 q13))
   have q732 := HeckeWeil.Money.payLeft _ _ _ q706 _ (HeckeWeil.Money.payRight _ _ _ q689 _ q731)
   let q733 := HeckeWeil.Money.scale 107756082858297180096735292353393266961066666666666666666666666666666666666666666666666666666666665706387558666665516516600435330167228816424960 q13 + q82
   let q734 := q689 + (q733 + q730)
   have q735 := HeckeWeil.Money.payScale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 80 (q734 + q706) (q689 + (q722 + q730) + q706) q13 q732
   have q736 := HeckeWeil.Money.payRight _ _ _ q733 _ (@HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 _ _ q681 q32
     (@HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q682 _ q729 q32
     (@HeckeWeil.Money.payLeaf 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q32)))
   have q737 := HeckeWeil.Money.payLeft _ _ _ q706 _ (HeckeWeil.Money.payRight _ _ _ q689 _ q736)
   have q739 := HeckeWeil.Money.payLeft _ _ _ q705 _ (@HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 _ q691 q696 q35
     (@HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 _ _ q690 q35
     (@HeckeWeil.Money.payLeaf 0 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q35)))
   have q740 := HeckeWeil.Money.payRight _ _ _
     (q689 + (q733 + (q681 + (q729 + HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q32)))) _ q739
   have q744 := HeckeWeil.Money.payLeaf 0 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 q38
   let q745 := HeckeWeil.Money.scale 0 q35
   have q746 := HeckeWeil.Money.payLeft _ _ _ q696 _ (HeckeWeil.Money.payRight _ _ _ q745 _ q744)
   have q747 := HeckeWeil.Money.payRight _ _ _ q734 _ (HeckeWeil.Money.payLeft _ _ _ q705 _ q746)
   have q748 := HeckeWeil.Money.payLeft _ _ _ q730 _ (@HeckeWeil.Money.payLeft 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 _ q680 q82 q13
     (@HeckeWeil.Money.payLeaf 107756082858297180096735292353393266961066666666666666666666666666666666666666666666666666666666665706387558666665516516600435330167228816424960 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 q13))
   let q749 := HeckeWeil.Money.scale 0 q38
   let q750 := q745 + q749
   let q751 := q750 + q696
   let q752 := q751 + q705
   have q753 := HeckeWeil.Money.payLeft _ _ _ q752 _ (HeckeWeil.Money.payRight _ _ _ q689 _ q748)
   let q754 := q708 + q730
   let q755 := q689 + q754 + q752
   have q756 := HeckeWeil.Money.payScale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920 2 (q734 + q752) q755 q13 q753
   have q758 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q759 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q758
   have q760 := HeckeWeil.Money.payLeft _ _ _ q754 _ (HeckeWeil.Money.payLeft _ _ _ q688 _ q759)
   let q761 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q688 + q754
   let q762 := q761 + q752
   have q763 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q762 q755 1
     (HeckeWeil.Money.payLeft _ _ _ q752 _ q760)
   have q764 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q765 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q764
   have q766 := HeckeWeil.Money.payLeft _ _ _ q754 _ (HeckeWeil.Money.payLeft _ _ _ q688 _ q765)
   have q767 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q762 (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q688 + q754 + q752)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q752 _ q766)
   have q769 := HeckeWeil.Money.payRight _ _ _ q700 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q703 _ q701 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q702 _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q770 := HeckeWeil.Money.payRight _ _ _ q761 _ (HeckeWeil.Money.payRight _ _ _ q751 _ q769)
   have q773 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666653441705903740033596983767007033472384499712 (log 1)
   have q774 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q686 _ q773)
   have q775 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q774
   let q776 := q701 + (q702 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   have q777 := HeckeWeil.Money.payLeft _ _ _ (q751 + (q700 + q776)) _ (HeckeWeil.Money.payLeft _ _ _ q754 _ q775)
   have q779 := HeckeWeil.Money.payRight _ _ _ q751 _ (@HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 _ q700 q776 _
     (@HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 _ _ q699 _
     (@HeckeWeil.Money.payLeaf 0 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 _)))
   let q780 := q686 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)
   let q781 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q780) + q754
   have q782 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q783 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q780 _ q782)
   let q784 := q751 + (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q699 + q776)
   have q785 := HeckeWeil.Money.payLeft _ _ _ q784 _ (HeckeWeil.Money.payLeft _ _ _ q754 _ q783)
   have q786 := HeckeWeil.Money.payScale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 4 (q781 + q784)
     (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666616976366899758425975321617325430327308451840
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q780) + q754 + q784) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q785
   have q787 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 (log 1)
   have q788 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666616976366899758425975321617325430327308451840 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q686 _ q787)
   have q789 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q788
   have q790 := HeckeWeil.Money.payLeft _ _ _ q784 _ (HeckeWeil.Money.payLeft _ _ _ q754 _ q789)
   have q792 := HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 q16
   have q793 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 (log 1)) _ q792
   have q794 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666616976366899758425975321617325430327308451840 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q793
   have q795 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q794
   have q796 := HeckeWeil.Money.payLeft _ _ _ q784 _ (HeckeWeil.Money.payLeft _ _ _ q754 _ q795)
   have q797 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 q75
   have q798 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q797
   have q799 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 15 0))) _ q798
   have q800 := HeckeWeil.Money.payRight _ _ _ q751 _ (HeckeWeil.Money.payLeft _ _ _ q776 _ q799)
   let q801 := q224 + HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 (log 1)
   let q802 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 14178431955039102644307275309657008810666666666666666666666666666666666666666666666666666666666666616976366899758425975321617325430327308451840
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q801) + q754
   have q806 := HeckeWeil.Money.payLeaf 0 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q44
   have q807 := HeckeWeil.Money.payRight _ _ _ q750 _ (HeckeWeil.Money.payLeft _ _ _ q695 _ q806)
   let q808 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q75
   let q809 := q808 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q810 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q809 + q776
   have q811 := HeckeWeil.Money.payRight _ _ _ q802 _ (HeckeWeil.Money.payLeft _ _ _ q810 _ q807)
   let q812 := HeckeWeil.Money.scale 0 q44
   let q813 := q812 + q695
   have q814 := HeckeWeil.Money.payLeft _ _ _ q813 _ (@HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q749 _ q745 q38
     (@HeckeWeil.Money.payLeaf 0 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q38))
   have q815 := HeckeWeil.Money.payRight _ _ _ q802 _ (HeckeWeil.Money.payLeft _ _ _ q810 _ q814)
   have q816 := HeckeWeil.Money.payLeft _ _ _ q813 _ (@HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 _ q690 q745 q38
     (@HeckeWeil.Money.payLeaf 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q38))
   have q817 := HeckeWeil.Money.payRight _ _ _ q802 _ (HeckeWeil.Money.payLeft _ _ _ q810 _ q816)
   have q819 := HeckeWeil.Money.payLeaf 0 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q47
   have q820 := HeckeWeil.Money.payRight _ _ _ q812 _ (HeckeWeil.Money.payLeft _ _ _ q694 _ q819)
   have q821 := HeckeWeil.Money.payRight _ _ _ (q745 + q690) _ q820
   have q822 := HeckeWeil.Money.payRight _ _ _ q802 _ (HeckeWeil.Money.payLeft _ _ _ q810 _ q821)
   let q823 := HeckeWeil.Money.scale 0 q47
   let q824 := q823 + q694
   let q825 := q812 + q824
   have q826 := HeckeWeil.Money.payLeft _ _ _ q825 _ (@HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q745 _ q690 q35
     (@HeckeWeil.Money.payLeaf 0 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q35))
   have q827 := HeckeWeil.Money.payRight _ _ _ q802 _ (HeckeWeil.Money.payLeft _ _ _ q810 _ q826)
   have q828 := HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q825 (q692 + q824) q691 q44
     (HeckeWeil.Money.payLeft _ _ _ q824 _ q806)
   have q829 := HeckeWeil.Money.payRight _ _ _ q802 _ (HeckeWeil.Money.payLeft _ _ _ q810 _ q828)
   have q831 := HeckeWeil.Money.payRight _ _ _ q691 _ (@HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 _ q824 q692 q50
     (@HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 _ q694 q823 q50
     (@HeckeWeil.Money.payLeaf 0 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q50)))
   have q832 := HeckeWeil.Money.payRight _ _ _ q802 _ (HeckeWeil.Money.payLeft _ _ _ q810 _ q831)
   have q833 := HeckeWeil.Money.payLeaf 0 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 (log (HeckeWeil.Money.NormLemma.qp 15 0))
   have q834 := HeckeWeil.Money.payLeft _ _ _ q776 _ (HeckeWeil.Money.payLeft _ _ _ q809 _ q833)
   let q835 := HeckeWeil.Money.scale 0 q50
   let q836 := q823 + q835
   have q837 := HeckeWeil.Money.payRight _ _ _ (q691 + (q692 + q836)) _ q834
   let q838 := HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q809
   have q839 := HeckeWeil.Money.payLeft _ _ _ (q838 + q776) _
     (@HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 _ _ q691 q47
     (@HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q836 _ q692 q47
     (@HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q823 q693 q835 q47 q819)))
   have q840 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q802 _ q837) (HeckeWeil.Money.payRight _ _ _ q802 _ q839)
   have q842 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q843 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 (log
     (HeckeWeil.Money.NormLemma.qp 15 0))) _ (HeckeWeil.Money.payRight _ _ _ q808 _ q842)
   let q844 := HeckeWeil.Money.scale 0 q656
   let q845 := q844 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q846 := HeckeWeil.Money.payLeft _ _ _ (q701 + q845) _ q843
   let q847 := q691 + (q692 + (q693 + q835))
   have q848 := HeckeWeil.Money.payRight _ _ _ q802 _ (HeckeWeil.Money.payRight _ _ _ q847 _ q846)
   have q849 := HeckeWeil.Money.payRight _ _ _ q838 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q845 _ q701 q656 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q844 q702 _ q656
     (@HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q656)))
   have q850 := HeckeWeil.Money.payRight _ _ _ q802 _ (HeckeWeil.Money.payRight _ _ _ q847 _ q849)
   let q851 := HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 (log
     (HeckeWeil.Money.NormLemma.qp 15 0)) + (q808 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))))
   have q852 := HeckeWeil.Money.payRight _ _ _ q851 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q701 _ q845 q652
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q652))
   have q853 := HeckeWeil.Money.payRight _ _ _ q802 _ (HeckeWeil.Money.payRight _ _ _ q847 _ q852)
   have q855 := HeckeWeil.Money.payLeaf 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q856 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q801 _ q855)
   let q857 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q652
   let q858 := q847 + (q851 + (q857 + q845))
   have q859 := HeckeWeil.Money.payLeft _ _ _ q858 _ (HeckeWeil.Money.payLeft _ _ _ q754 _ q856)
   let q860 := HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q801
   let q861 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q860 + q754 + q858
   have q862 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q861 (q802 + q858) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q859
   have q863 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
   have q864 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q863
   have q865 := HeckeWeil.Money.payLeft _ _ _ q754 _ (HeckeWeil.Money.payLeft _ _ _ q860 _ q864)
   let q866 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q860
   let q867 := q866 + q754
   have q868 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q861 (q867 + q858) 1
     (HeckeWeil.Money.payLeft _ _ _ q858 _ q865)
   have q871 := HeckeWeil.Money.payRight _ _ _ q851 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q845 q857 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q844 _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q872 := HeckeWeil.Money.payRight _ _ _ q867 _ (HeckeWeil.Money.payRight _ _ _ q847 _ q871)
   have q873 := HeckeWeil.Money.payRight _ _ _ q851 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q703 q857 q656 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q844 q702 _ q656
     (@HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q656)))
   have q874 := HeckeWeil.Money.payRight _ _ _ q867 _ (HeckeWeil.Money.payRight _ _ _ q847 _ q873)
   have q875 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q797
   have q876 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 (log
     (HeckeWeil.Money.NormLemma.qp 15 0))) _ q875
   let q877 := q857 + q703
   have q878 := HeckeWeil.Money.payRight _ _ _ q847 _ (HeckeWeil.Money.payLeft _ _ _ q877 _ q876)
   have q880 := HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971774267 q16
   have q881 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 (log 1)) _ q880
   have q882 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q881
   have q883 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q882
   let q884 := q709 + q730
   let q885 := HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 (log
     (HeckeWeil.Money.NormLemma.qp 15 0)) + (q698 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q886 := q847 + (q885 + q877)
   have q887 := HeckeWeil.Money.payLeft _ _ _ q886 _ (HeckeWeil.Money.payLeft _ _ _ q884 _ q883)
   have q890 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q652
   have q891 := HeckeWeil.Money.payRight _ _ _ q885 _ (HeckeWeil.Money.payLeft _ _ _ q703 _ q890)
   let q892 := HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971774267 q16 + HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208
     (log 1)
   let q893 := HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666691608456742326333535962789725795458517827584 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q892
   let q894 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q893 + q884
   have q895 := HeckeWeil.Money.payRight _ _ _ q894 _ (HeckeWeil.Money.payRight _ _ _ q847 _ q891)
   have q896 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
   have q897 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q896
   have q898 := HeckeWeil.Money.payLeft _ _ _ q884 _ (HeckeWeil.Money.payLeft _ _ _ q893 _ q897)
   have q899 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q895 (HeckeWeil.Money.payLeft _ _ _ q886 _ q898)
   have q900 := HeckeWeil.Money.payLeaf 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840 75482795759870253719299608918944551738015744 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q901 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q892 _ q900)
   have q902 := HeckeWeil.Money.payLeft _ _ _ q886 _ (HeckeWeil.Money.payLeft _ _ _ q884 _ q901)
   let q903 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666616125660982456079816663180806850906779811840
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q892) + q884 + q886
   have q904 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q903
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q893 + q884 + q886) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q902
   have q905 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q899 (HeckeWeil.Money.payNeg _ _ _ _ q904)
   let q906 := q885 + q704
   let q907 := q847 + q906
   have q908 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q894 + q907) q903 q653 q905
   have q909 := HeckeWeil.Money.payLeaf 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971774267 1733 q16
   have q910 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 (log 1)) _ q909
   have q911 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666691608456742326333535962789725795458517827584 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q910
   have q912 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q911
   have q913 := HeckeWeil.Money.payLeft _ _ _ q907 _ (HeckeWeil.Money.payLeft _ _ _ q884 _ q912)
   have q914 := HeckeWeil.Money.payRight _ _ _ q709 _ (@HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q683 _ q681 q22
     (@HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 _ q729 q682 q22
     (@HeckeWeil.Money.payLeaf 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q22)))
   let q915 := q686 + HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 (log 1)
   let q916 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666691608456742326333535962789725795458517827584
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q915)
   have q917 := HeckeWeil.Money.payLeft _ _ _ q907 _ (HeckeWeil.Money.payRight _ _ _ q916 _ q914)
   have q918 := HeckeWeil.Money.payLeaf 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666691608456742326333535962789725795458517827584 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333308062830491228039908331590403425453389905920
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q919 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q915 _ q918)
   have q920 := HeckeWeil.Money.payLeft _ _ _ q907 _ (HeckeWeil.Money.payLeft _ _ _ q710 _ q919)
   let q921 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q915) + q710
   have q922 := HeckeWeil.Money.payScale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 2 (q916 + q710 + q907) (q921 + q907) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q920
   have q923 := HeckeWeil.Money.payRight _ _ _ q691 _ (@HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 _ q695 q692 q50
     (@HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q835 q694 q693 q50
     (@HeckeWeil.Money.payLeaf 0 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q50)))
   have q924 := HeckeWeil.Money.payRight _ _ _ q921 _ (HeckeWeil.Money.payLeft _ _ _ q906 _ q923)
   have q926 := HeckeWeil.Money.payLeaf 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 589709341873986357182028194679254310453248 (log 1)
   have q927 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q686 _ q926)
   have q928 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q927
   let q929 := q697 + q906
   have q930 := HeckeWeil.Money.payLeft _ _ _ q929 _ (HeckeWeil.Money.payLeft _ _ _ q710 _ q928)
   have q931 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 1179418683747972714364056389358508620906496 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q932 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q687 _ q931)
   have q933 := HeckeWeil.Money.payLeft _ _ _ q929 _ (HeckeWeil.Money.payLeft _ _ _ q710 _ q932)
   have q934 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q687) + q710 + q929) (q711 + q929) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q933
   have q935 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 (log
     (HeckeWeil.Money.NormLemma.qp 15 0))) _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q698 _ q842)
   have q936 := HeckeWeil.Money.payRight _ _ _ q697 _ (HeckeWeil.Money.payLeft _ _ _ q704 _ q935)
   have q937 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q934 (HeckeWeil.Money.payRight _ _ _ q711 _ q936)
   have q938 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q946 := fun (q650 : q13 = q504 → q10 = q502 → q22 = q500 → q32 = q496 → q35 = q494 → q38 = q492 → log 1 = 0 → log (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 → q75 = q16 → q44 = q486 → q47 = q484 → q50 = q482 → q75 ≤ q7 → 0 < q16 → q22 < q479 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) → 1 ≤ HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q651 : q654 ≤ q16) (q655 : q652 = q657) (q658 : 0 < q16) (q659 : q50 = q482) (q660 : q47 = q484) (q661 : q44 = q486)
     (q662 : q75 ≤ q7) (q663 : q75 = q16) (q664 : log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q656) (q665 : log
     (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q666 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
     (q667 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q668 : log 1 = 0) (q669 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q670 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q671 : q38 = q492) (q672 : q35 = q494) (q673 : q32 = q496) (q674 : q22 = q500) (q675 : q10 = q502) (q676 : q13 = q504) (q677 : @LT.lt ℝ _ 0 1) => have q714 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q712
     (HeckeWeil.Money.payLeft _ _ _ q706 _ q713) (HeckeWeil.Money.flipEq _ _ q676) :); have q724 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q718 q723 (HeckeWeil.Money.weakenEq _ _ q675) :);
     have q728 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q725 q727 (HeckeWeil.Money.flipEq _ _ q674) :); have q738 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q735 q737 (HeckeWeil.Money.flipEq _ _ q673) :);
     have q741 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q740 (@HeckeWeil.Money.payNeg 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 _ _ q32
     (@HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654031415245614019954165795201712726694952960 q734 _ _ q32 (HeckeWeil.Money.payRight _ _ _ q689 _ q736)))
     (HeckeWeil.Money.weakenEq _ _ q672) :); have q742 := (HeckeWeil.Money.stepLL _ _ _ q728 (HeckeWeil.Money.stepLL _ _ _ q738 q741) :); have q743 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q714 q724) q742 :);
     have q757 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q747 q756 (HeckeWeil.Money.weakenEq _ _ q671) :); have q768 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q763 q767 (@HeckeWeil.Money.flipEq _ _ q670) :);
     have q771 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q752 _ q766) q770 (@HeckeWeil.Money.flipEq _ _ q669) :); have q772 := (HeckeWeil.Money.stepLL _ _ _ q757 (HeckeWeil.Money.stepLL _ _ _ q768 q771) :);
     have q778 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q777 (@HeckeWeil.Money.payZero 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666653441705903740033596983767007033472384499712 _)
     (HeckeWeil.Money.weakenEq _ _ q668) :); have q791 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q781 _ q779) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q786 q790) (@HeckeWeil.Money.weakenEq _ _ q665) :);
     have q803 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q796 (HeckeWeil.Money.payRight _ _ _ q802 _ q800) (HeckeWeil.Money.flipEq _ _ q663) :); have q804 := (HeckeWeil.Money.stepLL _ _ _ q778 (HeckeWeil.Money.stepLL _ _ _ q791 q803) :);
     have q805 := (HeckeWeil.Money.stepLL _ _ _ q743 (HeckeWeil.Money.stepLL _ _ _ q772 q804) :); have q818 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q811 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q815 q817) (HeckeWeil.Money.weakenEq _ _ q661) :);
     have q830 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q822 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q827 q829) (HeckeWeil.Money.weakenEq _ _ q660) :); have q841 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q832 q840
     (HeckeWeil.Money.weakenEq _ _ q659) :); have q854 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q848 q850) q853 (HeckeWeil.Money.flipEq _ _ q655) :); have q869 := (HeckeWeil.Money.stepLT _ _ _ q854
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q862 q868 q666) :); have q870 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q818 q830) (HeckeWeil.Money.stepLT _ _ _ q841 q869) :); have q879 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q867 _ q878) (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 q867 _ _ q7
     (@HeckeWeil.Money.payRight 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 q754 _ q866 q7
     (@HeckeWeil.Money.payLeft 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971776000 q708 q709 q730 q7
     (HeckeWeil.Money.payRight _ _ _ q680 _ q679)))) q662 :); have q888 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992418849147368411972499477121027636016971774267 _) q887 q658 :); have q889 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q872 q874 q664) (HeckeWeil.Money.stepLT _ _ _ q879 q888) :); have q945 := (fun (q678 : q22 < q479) => have q925 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q917
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q922 q924) q678 :); have q939 := (q650 q676 q675 q674 q673 q672 q671 q668 q665 q663 q661 q660 q659 q662 q658 q678 q667 :); have q940 := (HeckeWeil.Money.Bridge.cmpLe _ _ _
     (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q938 2) q677 q939 :); have q941 := (HeckeWeil.Money.stepTL _ _ _ q925
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q930 q937 q940) :); have q942 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q908 q913 q651) q941 :); have q943 := (HeckeWeil.Money.stepTT _ _ _ q870
     (HeckeWeil.Money.stepTT _ _ _ q889 q942) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q805 q943) :) :); (HeckeWeil.Money.refuteLt _ _ q945 :)
   let q964 := HeckeWeil.Money.scale 236320 q13
   have q965 := HeckeWeil.Money.payRight _ _ _ q964 _ (HeckeWeil.Money.payLeaf 0 1772400 q7)
   let q966 := HeckeWeil.Money.scale 2954 q10
   let q967 := HeckeWeil.Money.scale 2954 q22
   let q968 := q966 + q967
   let q969 := HeckeWeil.Money.scale 1772400 q16
   let q970 := q969 + HeckeWeil.Money.scale 2954 (log 1)
   let q971 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q970
   have q972 := HeckeWeil.Money.payRight _ _ _ q971 _ (HeckeWeil.Money.payLeft _ _ _ q968 _ q965)
   let q973 := HeckeWeil.Money.scale 2954 q32
   let q974 := HeckeWeil.Money.scale 2954 q35
   let q975 := q973 + q974
   let q976 := HeckeWeil.Money.scale 5908 q38
   let q977 := HeckeWeil.Money.scale 2954 q44
   let q978 := q976 + q977
   let q979 := q975 + q978
   let q980 := HeckeWeil.Money.scale 2954 q47
   let q981 := HeckeWeil.Money.scale 2954 q50
   let q982 := q980 + q981
   let q983 := HeckeWeil.Money.scale 1772400 q75
   let q984 := HeckeWeil.Money.scale 2954 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q983
   let q985 := q982 + q984
   let q986 := q979 + q985
   let q987 := q964 + q82
   let q988 := q964 + HeckeWeil.Money.scale 1772400 q7
   let q989 := q988 + q968
   let q990 := q971 + q989 + q986
   have q991 := HeckeWeil.Money.payScale 17724 100 (q971 + (q987 + q968) + q986) q990 q7 (HeckeWeil.Money.payLeft _ _ _ q986 _ q972)
   have q992 := HeckeWeil.Money.payRight _ _ _ q971 _ (@HeckeWeil.Money.payLeft 17724 q987 _ q968 q13 (@HeckeWeil.Money.payLeft 17724 q964 _ q82 q13 (@HeckeWeil.Money.payLeaf 236320 17724 q13)))
   have q994 := HeckeWeil.Money.payLeft _ _ _ q967 _ (HeckeWeil.Money.payLeaf 0 2954 q10)
   let q995 := HeckeWeil.Money.scale 254044 q13 + q82
   have q996 := HeckeWeil.Money.payRight _ _ _ q971 _ (HeckeWeil.Money.payRight _ _ _ q995 _ q994)
   let q997 := q94 + q967
   have q998 := HeckeWeil.Money.payLeft _ _ _ q997 _ (@HeckeWeil.Money.payLeft 206780 _ _ q82 q13 (@HeckeWeil.Money.payLeaf 254044 206780 q13))
   have q999 := HeckeWeil.Money.payLeft _ _ _ q986 _ (HeckeWeil.Money.payRight _ _ _ q971 _ q998)
   let q1000 := HeckeWeil.Money.scale 460824 q13 + q82
   have q1001 := HeckeWeil.Money.payScale 2954 70 (q971 + (q995 + q997) + q986) (q971 + (q1000 + q997) + q986) q13 q999
   have q1003 := HeckeWeil.Money.payNeg _ _ _ _ (@HeckeWeil.Money.payLeft 2954 _ _ q986 q10 (@HeckeWeil.Money.payRight 2954 _ _ q971 q10 (@HeckeWeil.Money.payRight 2954 q997 q968 q1000 q10 q994)))
   have q1004 := HeckeWeil.Money.payRight _ _ _ q971 _ (@HeckeWeil.Money.payRight 2954 q968 _ q1000 q22 (@HeckeWeil.Money.payRight 2954 q967 _ q966 q22 (@HeckeWeil.Money.payLeaf 2954 2954 q22)))
   let q1006 := q966 + HeckeWeil.Money.scale 5908 q22
   have q1007 := HeckeWeil.Money.payLeft _ _ _ q1006 _ (@HeckeWeil.Money.payLeft 236320 _ _ q82 q13 (@HeckeWeil.Money.payLeaf 224504 236320 q13))
   have q1008 := HeckeWeil.Money.payLeft _ _ _ q986 _ (HeckeWeil.Money.payRight _ _ _ q971 _ q1007)
   let q1009 := q971 + (HeckeWeil.Money.scale 224504 q13 + q82 + q1006)
   have q1010 := HeckeWeil.Money.payScale 2954 80 (q1009 + q986) (q971 + (q1000 + q1006) + q986) q13 q1008
   have q1011 := HeckeWeil.Money.payLeft _ _ _ q974 _ (HeckeWeil.Money.payLeaf 2954 2954 q32)
   have q1012 := HeckeWeil.Money.payLeft _ _ _ q985 _ (HeckeWeil.Money.payLeft _ _ _ q978 _ q1011)
   have q1015 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 5908 q32) _ (HeckeWeil.Money.payLeaf 0 2954 q35)
   have q1016 := HeckeWeil.Money.payLeft _ _ _ q985 _ (HeckeWeil.Money.payLeft _ _ _ q978 _ q1015)
   have q1017 := HeckeWeil.Money.payLeft _ _ _ q978 _ (@HeckeWeil.Money.payLeft 2954 q973 _ q745 q32 (HeckeWeil.Money.payLeaf 2954 2954 q32))
   have q1018 := HeckeWeil.Money.payRight _ _ _ q1009 _ (HeckeWeil.Money.payLeft _ _ _ q985 _ q1017)
   have q1020 := HeckeWeil.Money.payLeft _ _ _ q977 _ (HeckeWeil.Money.payLeaf 0 5908 q38)
   let q1021 := q973 + q745
   have q1022 := HeckeWeil.Money.payLeft _ _ _ q985 _ (HeckeWeil.Money.payRight _ _ _ q1021 _ q1020)
   have q1023 := HeckeWeil.Money.payRight _ _ _ q971 _ (@HeckeWeil.Money.payLeft 11816 _ q987 q1006 q13 (@HeckeWeil.Money.payLeft 11816 _ q964 q82 q13 (@HeckeWeil.Money.payLeaf 224504 11816 q13)))
   let q1024 := q1021 + (q749 + q977)
   let q1025 := q1024 + q985
   let q1026 := q987 + q1006
   have q1027 := HeckeWeil.Money.payScale 5908 2 (q1009 + q1025) (q971 + q1026 + q1025) q13 (HeckeWeil.Money.payLeft _ _ _ q1025 _ q1023)
   have q1029 := HeckeWeil.Money.payRight _ _ _ q969 _ (HeckeWeil.Money.payLeaf 0 2954 (log 1))
   have q1030 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1029
   have q1031 := HeckeWeil.Money.payLeft _ _ _ q1025 _ (HeckeWeil.Money.payLeft _ _ _ q1026 _ q1030)
   have q1033 := HeckeWeil.Money.payRight _ _ _ q1024 _ (@HeckeWeil.Money.payRight 2954 _ q984 q982 _ (@HeckeWeil.Money.payLeft 2954 _ _ q983 _ (@HeckeWeil.Money.payLeaf 0 2954 _)))
   let q1034 := q969 + HeckeWeil.Money.scale 0 (log 1)
   let q1035 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1034 + q1026
   have q1036 := HeckeWeil.Money.payLeaf 27724 11816 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1037 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q1036
   have q1038 := HeckeWeil.Money.payLeft _ _ _ q1026 _ (HeckeWeil.Money.payLeft _ _ _ q1034 _ q1037)
   let q1039 := q1024 + (q982 + (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q983))
   have q1040 := HeckeWeil.Money.payScale 2954 4 (q1035 + q1039) (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 39540 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1034 + q1026 + q1039) (log (HeckeWeil.Money.NormLemma.qp 1 0))
     (HeckeWeil.Money.payLeft _ _ _ q1039 _ q1038)
   have q1041 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1040 (@HeckeWeil.Money.payLeft 2954 _ _ q1039 _ (@HeckeWeil.Money.payLeft 2954 _ _ q1026 _ (@HeckeWeil.Money.payRight 2954 q1034 q970 _ _ q1029)))
   have q1044 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2954 (log 1)) _ (HeckeWeil.Money.payLeaf 0 1772400 q16)
   have q1045 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 39540 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1044
   have q1046 := HeckeWeil.Money.payLeft _ _ _ q1039 _ (HeckeWeil.Money.payLeft _ _ _ q1026 _ q1045)
   have q1047 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 15 0))) _ (HeckeWeil.Money.payLeaf 1772400 1772400 q75)
   have q1048 := HeckeWeil.Money.payRight _ _ _ q1024 _ (HeckeWeil.Money.payRight _ _ _ q982 _ q1047)
   let q1049 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 39540 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q224 + HeckeWeil.Money.scale 2954 (log 1))
   let q1050 := q1049 + q1026
   let q1052 := HeckeWeil.Money.scale 3544800 q75
   let q1053 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q1052
   let q1054 := q982 + q1053
   have q1055 := HeckeWeil.Money.payLeft _ _ _ q1054 _ (@HeckeWeil.Money.payRight 2954 _ _ q1021 q44 (@HeckeWeil.Money.payRight 2954 q812 q977 q749 q44 (@HeckeWeil.Money.payLeaf 0 2954 q44)))
   have q1056 := HeckeWeil.Money.payLeft _ _ _ q1054 _ (@HeckeWeil.Money.payRight 2954 _ _ q1021 q38 (@HeckeWeil.Money.payLeft 2954 q749 _ q812 q38 (@HeckeWeil.Money.payLeaf 0 2954 q38)))
   have q1057 := HeckeWeil.Money.payLeft _ _ _ q1054 _ (@HeckeWeil.Money.payRight 2954 _ _ q1021 q38 (@HeckeWeil.Money.payLeft 2954 _ q976 q812 q38 (@HeckeWeil.Money.payLeaf 2954 2954 q38)))
   have q1058 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1050 _ q1056) (HeckeWeil.Money.payRight _ _ _ q1050 _ q1057)
   let q1060 := q976 + q812
   let q1061 := q1021 + q1060
   have q1062 := HeckeWeil.Money.payRight _ _ _ q1061 _ (@HeckeWeil.Money.payLeft 2954 _ q982 q1053 q47 (@HeckeWeil.Money.payLeft 2954 q823 q980 q981 q47 (@HeckeWeil.Money.payLeaf 0 2954 q47)))
   have q1063 := HeckeWeil.Money.payRight _ _ _ q973 _ (HeckeWeil.Money.payLeaf 0 2954 q35)
   let q1064 := q975 + q1060
   let q1065 := q823 + q981 + q1053
   have q1066 := HeckeWeil.Money.payLeft 2954 q1061 q1064 q1065 q35 (HeckeWeil.Money.payLeft _ _ _ q1060 _ q1063)
   have q1067 := HeckeWeil.Money.payRight _ _ _ q976 _ (HeckeWeil.Money.payLeaf 0 2954 q44)
   have q1068 := HeckeWeil.Money.payLeft 2954 q1064 q979 q1065 q44 (HeckeWeil.Money.payRight _ _ _ q975 _ q1067)
   have q1069 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1050 _ q1066) (HeckeWeil.Money.payRight _ _ _ q1050 _ q1068)
   have q1071 := HeckeWeil.Money.payRight _ _ _ q979 _ (@HeckeWeil.Money.payLeft 2954 q836 _ q1053 q50 (@HeckeWeil.Money.payRight 2954 q835 q981 q823 q50 (@HeckeWeil.Money.payLeaf 0 2954 q50)))
   have q1072 := HeckeWeil.Money.payLeaf 0 2954 (log (HeckeWeil.Money.NormLemma.qp 15 0))
   let q1073 := HeckeWeil.Money.scale 2954 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q1052
   have q1074 := HeckeWeil.Money.payRight 2954 q1053 q1073 q836 (log (HeckeWeil.Money.NormLemma.qp 15 0)) (HeckeWeil.Money.payLeft _ _ _ q1052 _ q1072)
   have q1075 := HeckeWeil.Money.payRight _ _ _ q1050 _ (HeckeWeil.Money.payRight _ _ _ q979 _ q1074)
   have q1076 := HeckeWeil.Money.payLeft _ _ _ q835 _ (HeckeWeil.Money.payLeaf 0 2954 q47)
   have q1077 := HeckeWeil.Money.payRight _ _ _ q979 _ (HeckeWeil.Money.payLeft _ _ _ q1073 _ q1076)
   have q1078 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1075 (HeckeWeil.Money.payRight _ _ _ q1050 _ q1077)
   have q1081 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2954 (log (HeckeWeil.Money.NormLemma.qp 15 0))) _ (HeckeWeil.Money.payLeaf 1772400 1772400 q75)
   let q1082 := q980 + q835
   have q1083 := HeckeWeil.Money.payRight 1772400 q984 q1073 q1082 q75 q1081
   have q1084 := HeckeWeil.Money.payRight _ _ _ q1050 _ (HeckeWeil.Money.payRight _ _ _ q979 _ q1083)
   have q1087 := HeckeWeil.Money.payRight _ _ _ q988 _ (@HeckeWeil.Money.payRight 2954 q967 _ q966 q22 (@HeckeWeil.Money.payLeaf 2954 2954 q22))
   let q1088 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 39540 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q970
   let q1089 := q979 + (q1082 + q984)
   have q1090 := HeckeWeil.Money.payLeft _ _ _ q1089 _ (HeckeWeil.Money.payRight _ _ _ q1088 _ q1087)
   have q1091 := HeckeWeil.Money.payLeaf 39540 5908 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1092 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q1091
   have q1093 := HeckeWeil.Money.payLeft _ _ _ q989 _ (HeckeWeil.Money.payLeft _ _ _ q970 _ q1092)
   let q1094 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 45448 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q970 + q989
   have q1095 := HeckeWeil.Money.payScale 2954 2 (q1088 + q989 + q1089) (q1094 + q1089) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1089 _ q1093)
   have q1096 := HeckeWeil.Money.payRight _ _ _ q980 _ (HeckeWeil.Money.payLeaf 0 2954 q50)
   have q1097 := HeckeWeil.Money.payRight _ _ _ q979 _ (HeckeWeil.Money.payLeft _ _ _ q984 _ q1096)
   have q1098 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1095 (HeckeWeil.Money.payRight _ _ _ q1094 _ q1097)
   have q1100 := HeckeWeil.Money.payLeaf 17724 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1101 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q1100
   have q1102 := HeckeWeil.Money.payLeft _ _ _ q989 _ (HeckeWeil.Money.payLeft _ _ _ q970 _ q1101)
   let q1103 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 17724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q970 + q989 + q986
   have q1104 := HeckeWeil.Money.payScale 6931 4 q1103 (q1094 + q986) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q986 _ q1102)
   have q1105 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 17724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 6931 6931 1)
   have q1106 := HeckeWeil.Money.payLeft _ _ _ q989 _ (HeckeWeil.Money.payLeft _ _ _ q970 _ q1105)
   have q1108 := HeckeWeil.Money.payLeaf 17724 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1109 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q1108
   have q1110 := HeckeWeil.Money.payLeft _ _ _ q989 _ (HeckeWeil.Money.payLeft _ _ _ q970 _ q1109)
   have q1111 := HeckeWeil.Money.payScale 1 10000 q1103 q990 (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q986 _ q1110)
   have q1117 := fun (q947 : q13 = q504) (q948 : q10 = q502) (q949 : q22 = q500) (q950 : q32 = q496) (q951 : q35 = q494) (q952 : q38 = q492) (q953 : log 1 = 0) (q954 : log (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q955 : q75 = q16) (q956 : q44 = q486) (q957 : q47 = q484) (q958 : q50 = q482) (q959 : q75 ≤ q7) (q960 : 0 < q16) (q961 : q22 < q479)
     (q962 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) => have q993 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q991 (HeckeWeil.Money.payLeft _ _ _ q986 _ q992)
     (HeckeWeil.Money.flipEq _ _ q947) :); have q1002 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q986 _ q996) q1001 (HeckeWeil.Money.weakenEq _ _ q948) :); have q1005 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1003
     (HeckeWeil.Money.payLeft _ _ _ q986 _ q1004) (HeckeWeil.Money.flipEq _ _ q949) :); have q1013 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1010 (HeckeWeil.Money.payRight _ _ _ q1009 _ q1012) (HeckeWeil.Money.flipEq _ _ q950) :);
     have q1014 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q993 q1002) (HeckeWeil.Money.stepLL _ _ _ q1005 q1013) :); have q1019 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1009 _ q1016)
     (HeckeWeil.Money.payNeg _ _ _ _ q1018) (HeckeWeil.Money.weakenEq _ _ q951) :); have q1028 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1009 _ q1022) q1027 (HeckeWeil.Money.weakenEq _ _ q952) :);
     have q1032 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1031 (@HeckeWeil.Money.payZero 2954 _) (HeckeWeil.Money.weakenEq _ _ q953) :); have q1042 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1035 _ q1033) q1041
     (@HeckeWeil.Money.weakenEq _ _ q954) :); have q1043 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1019 q1028) (HeckeWeil.Money.stepLL _ _ _ q1032 q1042) :); have q1051 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1046
     (HeckeWeil.Money.payRight _ _ _ q1050 _ q1048) (HeckeWeil.Money.flipEq _ _ q955) :); have q1059 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1050 _ q1055) q1058 (HeckeWeil.Money.weakenEq _ _ q956) :);
     have q1070 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1050 _ q1062) q1069 (HeckeWeil.Money.weakenEq _ _ q957) :); have q1079 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q1050 _ q1071) q1078 (HeckeWeil.Money.weakenEq _ _ q958) :); have q1080 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1051 q1059) (HeckeWeil.Money.stepLL _ _ _ q1070 q1079) :);
     have q1085 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1084 (@HeckeWeil.Money.payLeft 1772400 q1050 _ _ q7 (@HeckeWeil.Money.payRight 1772400 q1026 _ q1049 q7 (@HeckeWeil.Money.payLeft 1772400 q987 q988 q1006 q7 q965))) q959 :);
     have q1086 := (HeckeWeil.Money.stepLT _ _ _ q1085 (@HeckeWeil.Money.payLt 1772399 _ _ _ _ q16 (@HeckeWeil.Money.payZero 1772400 _) (@HeckeWeil.Money.payLeft 1772400 _ _ _ q16
     (@HeckeWeil.Money.payLeft 1772400 q1049 _ _ q16 q1045)) q960) :); have q1099 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1090 q1098 q961 :); have q1112 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 6931 q1103 _ _
     (HeckeWeil.Money.payLeft _ _ _ q986 _ q1106)) q1111 q962 :); have q1116 := (fun (q963 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q1107 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1104
     (HeckeWeil.Money.payLeft _ _ _ q986 _ q1106) q963 :); have q1113 := (HeckeWeil.Money.stepTT _ _ _ q1099 (HeckeWeil.Money.stepTT _ _ _ q1107 q1112) :); have q1114 := (HeckeWeil.Money.stepLT _ _ _ q1080
     (HeckeWeil.Money.stepTT _ _ _ q1086 q1113) :); have q1115 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1014 q1043) q1114 :); (HeckeWeil.Money.crash _ q1115 :) :); (HeckeWeil.Money.refuteLt _ _ q1116 :)
   have q1118 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q1119 := HeckeWeil.Money.protectCut _ q946 (HeckeWeil.Money.protectCut _ q1117) (@HeckeWeil.Money.Bridge.tangent _ q16 q652 (@HeckeWeil.Money.Bridge.right q16) 128 q378) (HeckeWeil.Money.DB.mulLogP _ _ q378) q378
     (HeckeWeil.Money.DB.mulLogP _ _ q291) q262 (HeckeWeil.Money.DB.mulLogP _ _ q251) q337 (HeckeWeil.Money.DB.rpLog _ _ _ q229 q230) (@HeckeWeil.Money.DB.logPosLe _ q15 (@exp_pos _) q377)
     (HeckeWeil.Money.LogConst.splitLog 15 1 4 0 rfl) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower log_one (@log_exp _) q1118 (HeckeWeil.Money.DB.powLog q8 2) (log_inv q31) (HeckeWeil.Money.DB.powLog q8 80) (log_inv q9)
     (HeckeWeil.Money.DB.powLog q8 70) (HeckeWeil.Money.DB.powLog q6 100) HeckeWeil.Money.DB.onePos
   have q1120 := HeckeWeil.Money.protectCut _ q649 q1119 q378 (HeckeWeil.Money.DB.mulLogP _ _ q291) q262 (HeckeWeil.Money.DB.mulLogP _ _ q251) q337 (HeckeWeil.Money.DB.rpLog _ _ _ q229 q230)
     (HeckeWeil.Money.LogConst.splitLog 15 1 4 0 rfl) log_one (HeckeWeil.Money.DB.powLog q8 2) (log_inv q31) (HeckeWeil.Money.DB.powLog q8 80) (log_inv q24) (HeckeWeil.Money.DB.powLog q8 800) (log_inv q9) (HeckeWeil.Money.DB.powLog q8 70)
     (HeckeWeil.Money.DB.powLog q6 100)
   have q1126 := fun (q1121 : q479 ≤ q22) (q1122 : 0 < q21) => have q1125 := (fun (q1123 : q21 < q396) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.Bridge.cmpLt _ q21 q22 (HeckeWeil.Money.Bridge.right q21) _ q396 q479
     (@HeckeWeil.Money.Bridge.dyadic _ q49 q50 (@HeckeWeil.Money.Bridge.right q49) 2) q1122 q1123) q1121 :); (HeckeWeil.Money.refuteLt _ _ q1125 :)
   let q1128 := log q401
   let q1129 := HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1128
   have q1134 := fun (q1127 : q1129 < q22) (q1130 : 0 < q21) => have q1133 := (fun (q1131 : q21 ≤ q402) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q21 q22 (HeckeWeil.Money.Bridge.right q21) _ q402 q1129
     (@HeckeWeil.Money.Bridge.dyadic _ q401 q1128 (@HeckeWeil.Money.Bridge.right q401) 2) q1130 q1131) q1127 :); (HeckeWeil.Money.refuteLe _ _ q1133 :)
   let q1136 := log q398
   let q1137 := HeckeWeil.Money.scale 76 q13
   let q1138 := log q399
   let q1139 := -q1136
   let q1140 := log q400
   let q1141 := q1138 + q38
   let q1142 := log (HeckeWeil.Money.NormLemma.qp 2 0) + q1140
   have q1165 := HeckeWeil.Money.payLeaf 0 929197716605442630897321594693681729415850666666666666666666666666666666666666666666666666666666658386028295365604117162095543394452566804371865600 q7
   let q1166 := HeckeWeil.Money.scale 176547566155034099870491102991799528589011626666666666666666666666666666666666666666666666666666665093345376119464782260798153244945987692830654464 q13
   let q1167 := HeckeWeil.Money.scale 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q10
   let q1168 := HeckeWeil.Money.scale 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q38
   let q1169 := HeckeWeil.Money.scale 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q22 + q1168
   let q1170 := q1167 + q1169
   have q1171 := HeckeWeil.Money.payLeft _ _ _ q1170 _ (HeckeWeil.Money.payRight _ _ _ q1166 _ q1165)
   let q1172 := HeckeWeil.Money.scale 929197716605442630897321594693681729415850666666666666666666666666666666666666666666666666666666658386028295365604117162095543394452566804371865600 q16
   let q1173 := q1172 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792 (log 1)
   let q1174 := HeckeWeil.Money.scale 8328410930389968893266093516892526975385600000000000000000000000000000000000000000000000000000000000832841093038996889326609351689252697538560000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1173
   let q1175 := HeckeWeil.Money.scale 5773254456946326436812056025909899699337297920000000000000000000000000000000000000000000000000000000577325445694632643681205602590989969933729792 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q1174
   let q1176 := HeckeWeil.Money.scale 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1136
   let q1177 := q1176 + HeckeWeil.Money.scale 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1138
   let q1178 := HeckeWeil.Money.scale 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1140
   let q1179 := HeckeWeil.Money.scale 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1128 + HeckeWeil.Money.scale 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664
     (log (HeckeWeil.Money.NormLemma.qp 2 0))
   let q1180 := q1178 + q1179
   let q1181 := q1177 + q1180
   let q1182 := HeckeWeil.Money.scale 929197716605442630897321594693681729415850666666666666666666666666666666666666666666666666666666658386028295365604117162095543394452566804371865600 q75
   let q1183 := q1182 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q1184 := HeckeWeil.Money.scale 577325445694632643681205602590989969933729792 q652
   let q1185 := HeckeWeil.Money.scale 577325445694632643681205602590989969933729792 q656
   let q1186 := q1185 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q1187 := q1184 + q1186
   let q1188 := q1183 + q1187
   let q1189 := q1181 + q1188
   have q1190 := HeckeWeil.Money.payLeft _ _ _ q1189 _ (HeckeWeil.Money.payRight _ _ _ q1175 _ q1171)
   let q1191 := q1166 + q82
   let q1192 := q1166 + HeckeWeil.Money.scale 929197716605442630897321594693681729415850666666666666666666666666666666666666666666666666666666658386028295365604117162095543394452566804371865600 q7
   let q1193 := q1192 + q1170
   let q1194 := q1175 + q1193
   have q1195 := HeckeWeil.Money.payScale 9291977166054426308973215946936817294158506666666666666666666666666666666666666666666666666666666583860282953656041171620955433944525668043718656 100 (q1175 + (q1191 + q1170) + q1189)
     (q1194 + q1189) q7 q1190
   have q1196 := HeckeWeil.Money.payRight _ _ _ q1175 _
     (@HeckeWeil.Money.payLeft 9291977166054426308973215946936817294158506666666666666666666666666666666666666666666666666666666583860282953656041171620955433944525668043718656 q1191 _ q1170 q13
     (@HeckeWeil.Money.payLeft 9291977166054426308973215946936817294158506666666666666666666666666666666666666666666666666666666583860282953656041171620955433944525668043718656 q1166 _ q82 q13
     (@HeckeWeil.Money.payLeaf 176547566155034099870491102991799528589011626666666666666666666666666666666666666666666666666666665093345376119464782260798153244945987692830654464 9291977166054426308973215946936817294158506666666666666666666666666666666666666666666666666666666583860282953656041171620955433944525668043718656 q13)))
   have q1198 := HeckeWeil.Money.payLeaf 0 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q10
   let q1199 := HeckeWeil.Money.scale 185839543321088526179464318938736345883170133333333333333333333333333333333333333333333333333333331677205659073120823432419108678890513360874373120 q13 + q82
   have q1200 := HeckeWeil.Money.payRight _ _ _ q1199 _ (HeckeWeil.Money.payLeft _ _ _ q1169 _ q1198)
   have q1201 := HeckeWeil.Money.payLeft _ _ _ q1189 _ (HeckeWeil.Money.payRight _ _ _ q1175 _ q1200)
   let q1202 := q94 + q1169
   have q1203 := HeckeWeil.Money.payLeft _ _ _ q1202 _ (@HeckeWeil.Money.payLeft 162609600405952460407031279071394302647773866666666666666666666666666666666666666666666666666666665217554951688980720503366720094029199190765076480 _ _ q82 q13
     (@HeckeWeil.Money.payLeaf 185839543321088526179464318938736345883170133333333333333333333333333333333333333333333333333333331677205659073120823432419108678890513360874373120 162609600405952460407031279071394302647773866666666666666666666666666666666666666666666666666666665217554951688980720503366720094029199190765076480 q13))
   have q1204 := HeckeWeil.Money.payLeft _ _ _ q1189 _ (HeckeWeil.Money.payRight _ _ _ q1175 _ q1203)
   let q1205 := HeckeWeil.Money.scale 348449143727040986586495598010130648530943999999999999999999999999999999999999999999999999999999996894760610762101543935785828772919712551639449600 q13 + q82
   have q1206 := HeckeWeil.Money.payScale 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 70 (q1175 + (q1199 + q1202) + q1189)
     (q1175 + (q1205 + q1202) + q1189) q13 q1204
   have q1208 := HeckeWeil.Money.payNeg _ _ _ _ (@HeckeWeil.Money.payLeft 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 _ _ q1189 q10
     (@HeckeWeil.Money.payRight 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 _ _ q1175 q10
     (@HeckeWeil.Money.payRight 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1202 q1170 q1205 q10
     (HeckeWeil.Money.payLeft _ _ _ q1169 _ q1198))))
   have q1209 := HeckeWeil.Money.payRight _ _ _ q1205 _
     (@HeckeWeil.Money.payRight 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1169 _ q1167 q22
     (@HeckeWeil.Money.payLeft 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 _ _ q1168 q22
     (@HeckeWeil.Money.payLeaf 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q22)))
   have q1210 := HeckeWeil.Money.payLeft _ _ _ q1189 _ (HeckeWeil.Money.payRight _ _ _ q1175 _ q1209)
   have q1212 := HeckeWeil.Money.payLeaf 0 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q38
   let q1213 := HeckeWeil.Money.scale 4645988583027213154486607973468408647079253333333333333333333333333333333333333333333333333333333291930141476828020585810477716972262834021859328 q22
   have q1214 := HeckeWeil.Money.payRight _ _ _ q1167 _ (HeckeWeil.Money.payRight _ _ _ q1213 _ q1212)
   have q1215 := HeckeWeil.Money.payRight _ _ _ q1175 _ (HeckeWeil.Money.payRight _ _ _ q1205 _ q1214)
   let q1216 := q1167 + (q1213 + q749)
   have q1217 := HeckeWeil.Money.payLeft _ _ _ q1216 _ (@HeckeWeil.Money.payLeft 4645988583027213154486607973468408647079253333333333333333333333333333333333333333333333333333333291930141476828020585810477716972262834021859328 _ _ q82 q13
     (@HeckeWeil.Money.payLeaf 348449143727040986586495598010130648530943999999999999999999999999999999999999999999999999999999996894760610762101543935785828772919712551639449600 4645988583027213154486607973468408647079253333333333333333333333333333333333333333333333333333333291930141476828020585810477716972262834021859328 q13))
   have q1218 := HeckeWeil.Money.payLeft _ _ _ q1189 _ (HeckeWeil.Money.payRight _ _ _ q1175 _ q1217)
   let q1219 := q1175 + (HeckeWeil.Money.scale 353095132310068199740982205983599057178023253333333333333333333333333333333333333333333333333333330186690752238929564521596306489891975385661308928 q13 + q82 + q1216) + q1189
   have q1220 := HeckeWeil.Money.payScale 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 2 (q1175 + (q1205 + q1216) + q1189) q1219 q13 q1218
   have q1222 := HeckeWeil.Money.payRight _ _ _ q1175 _
     (@HeckeWeil.Money.payLeft 176547566155034099870491102991799528589011626666666666666666666666666666666666666666666666666666665093345376119464782260798153244945987692830654464 q1191 _ q1216 q13
     (@HeckeWeil.Money.payLeft 176547566155034099870491102991799528589011626666666666666666666666666666666666666666666666666666665093345376119464782260798153244945987692830654464 q1166 _ q82 q13
     (@HeckeWeil.Money.payLeaf 176547566155034099870491102991799528589011626666666666666666666666666666666666666666666666666666665093345376119464782260798153244945987692830654464 176547566155034099870491102991799528589011626666666666666666666666666666666666666666666666666666665093345376119464782260798153244945987692830654464 q13)))
   let q1223 := q1191 + q1216
   let q1224 := q1175 + q1223
   have q1225 := HeckeWeil.Money.payScale 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 76 (q1224 + q1189) q1219 q13
     (HeckeWeil.Money.payLeft _ _ _ q1189 _ q1222)
   have q1226 := HeckeWeil.Money.payLeft _ _ _ q1188 _
     (@HeckeWeil.Money.payLeft 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1177 _ q1180 q1136
     (@HeckeWeil.Money.payLeft 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1176 _ _ q1136
     (@HeckeWeil.Money.payLeaf 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1136)))
   have q1230 := HeckeWeil.Money.payLeaf 0 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1138
   have q1231 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4645988583027213154486607973468408647079253333333333333333333333333333333333333333333333333333333291930141476828020585810477716972262834021859328 q1136) _ q1230
   have q1232 := HeckeWeil.Money.payLeft _ _ _ q1188 _ (HeckeWeil.Money.payLeft _ _ _ q1180 _ q1231)
   have q1233 := HeckeWeil.Money.payLeaf 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1136
   let q1234 := HeckeWeil.Money.scale 0 q1138
   have q1235 := HeckeWeil.Money.payLeft _ _ _ q1180 _ (HeckeWeil.Money.payLeft _ _ _ q1234 _ q1233)
   have q1236 := HeckeWeil.Money.payRight _ _ _ q1224 _ (HeckeWeil.Money.payLeft _ _ _ q1188 _ q1235)
   have q1238 := HeckeWeil.Money.payLeaf 577325445694632643681205602590989969933729792 5773254456946326436812056025909899699337297920000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q1239 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1238
   have q1240 := HeckeWeil.Money.payLeft _ _ _ q1223 _ (HeckeWeil.Money.payLeft _ _ _ q1174 _ q1239)
   let q1241 := q1176 + q1234
   let q1242 := q1241 + q1180
   let q1243 := q1242 + q1188
   let q1244 := HeckeWeil.Money.scale 577325445694632643681205602590989969933729792 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q1174 + q1223
   let q1245 := q1244 + q1243
   have q1246 := HeckeWeil.Money.payScale 577325445694632643681205602590989969933729792 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q1245 (q1224 + q1243) 1
     (HeckeWeil.Money.payLeft _ _ _ q1243 _ q1240)
   have q1247 := HeckeWeil.Money.payLeaf 577325445694632643681205602590989969933729792 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q1248 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 577325445694632643681205602590989969933729792 1) _ q1247
   have q1249 := HeckeWeil.Money.payLeft _ _ _ q1223 _ (HeckeWeil.Money.payLeft _ _ _ q1174 _ q1248)
   have q1250 := HeckeWeil.Money.payScale 577325445694632643681205602590989969933729792 1 q1245 (HeckeWeil.Money.scale 577325445694632643681205602590989969933729792 1 + HeckeWeil.Money.scale 1154650891389265287362411205181979939867459584
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q1174 + q1223 + q1243)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q1243 _ q1249)
   have q1252 := HeckeWeil.Money.payRight _ _ _ q1183 _ (@HeckeWeil.Money.payRight 577325445694632643681205602590989969933729792 q1186 _ q1184 _ (@HeckeWeil.Money.payRight 577325445694632643681205602590989969933729792 _ _ q1185 _
     (@HeckeWeil.Money.payLeaf 577325445694632643681205602590989969933729792 577325445694632643681205602590989969933729792 _)))
   have q1253 := HeckeWeil.Money.payRight _ _ _ q1244 _ (HeckeWeil.Money.payRight _ _ _ q1242 _ q1252)
   have q1255 := HeckeWeil.Money.payLeaf 577325445694632643681205602590989969933729792 577325445694632643681205602590989969933729792 (log 1)
   have q1256 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8328410930389968893266093516892526975385600000000000000000000000000000000000000000000000000000000000832841093038996889326609351689252697538560000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q1172 _ q1255)
   have q1257 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 577325445694632643681205602590989969933729792 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1256
   let q1258 := q1184 + (q1185 + HeckeWeil.Money.scale 1154650891389265287362411205181979939867459584 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q1259 := q1242 + (q1183 + q1258)
   have q1260 := HeckeWeil.Money.payLeft _ _ _ q1259 _ (HeckeWeil.Money.payLeft _ _ _ q1223 _ q1257)
   have q1262 := HeckeWeil.Money.payLeaf 0 929197716605442630897321594693681729415850666666666666666666666666666666666666666666666666666666658386028295365604117162095543394452566804371865600 q16
   have q1263 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1154650891389265287362411205181979939867459584 (log 1)) _ q1262
   have q1264 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8328410930389968893266093516892526975385600000000000000000000000000000000000000000000000000000000000832841093038996889326609351689252697538560000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1263
   have q1265 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 577325445694632643681205602590989969933729792 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1264
   have q1266 := HeckeWeil.Money.payLeft _ _ _ q1259 _ (HeckeWeil.Money.payLeft _ _ _ q1223 _ q1265)
   have q1267 := HeckeWeil.Money.payRight _ _ _ q1242 _
     (@HeckeWeil.Money.payLeft 929197716605442630897321594693681729415850666666666666666666666666666666666666666666666666666666658386028295365604117162095543394452566804371865600 q1183 _ q1258 q75
     (@HeckeWeil.Money.payLeft 929197716605442630897321594693681729415850666666666666666666666666666666666666666666666666666666658386028295365604117162095543394452566804371865600 q1182 _ _ q75
     (@HeckeWeil.Money.payLeaf 929197716605442630897321594693681729415850666666666666666666666666666666666666666666666666666666658386028295365604117162095543394452566804371865600 929197716605442630897321594693681729415850666666666666666666666666666666666666666666666666666666658386028295365604117162095543394452566804371865600 q75)))
   let q1268 := q224 + HeckeWeil.Money.scale 1154650891389265287362411205181979939867459584 (log 1)
   let q1269 := HeckeWeil.Money.scale 577325445694632643681205602590989969933729792 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8328410930389968893266093516892526975385600000000000000000000000000000000000000000000000000000000000832841093038996889326609351689252697538560000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1268)
   let q1270 := q1269 + q1223
   have q1274 := HeckeWeil.Money.payRight _ _ _ q1241 _
     (@HeckeWeil.Money.payLeft 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 _ q1178 q1179 q1140
     (@HeckeWeil.Money.payLeaf 0 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1140))
   let q1275 := HeckeWeil.Money.scale 1858395433210885261794643189387363458831701333333333333333333333333333333333333333333333333333333316772056590731208234324191086788905133608743731200 q75
   let q1276 := q1275 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q1277 := q1276 + q1258
   have q1278 := HeckeWeil.Money.payRight _ _ _ q1270 _ (HeckeWeil.Money.payLeft _ _ _ q1277 _ q1274)
   let q1279 := HeckeWeil.Money.scale 0 q1140
   have q1280 := HeckeWeil.Money.payLeft _ _ _ (q1279 + q1179) _
     (@HeckeWeil.Money.payRight 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1234 _ q1176 q1138 q1230)
   have q1281 := HeckeWeil.Money.payRight _ _ _ q1270 _ (HeckeWeil.Money.payLeft _ _ _ q1277 _ q1280)
   have q1282 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1281
     (@HeckeWeil.Money.payLeft 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1270 _ _ q38
     (@HeckeWeil.Money.payRight 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1223 _ q1269 q38
     (@HeckeWeil.Money.payRight 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1216 _ q1191 q38 q1214)))
   have q1284 := HeckeWeil.Money.payRight _ _ _ q1177 _
     (@HeckeWeil.Money.payRight 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 _ q1179 q1279 q1128
     (@HeckeWeil.Money.payLeft 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 _ _ _ q1128
     (@HeckeWeil.Money.payLeaf 0 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1128)))
   let q1285 := q1167 + (q1213 + q1168)
   let q1286 := q1191 + q1285
   let q1287 := q1269 + q1286
   have q1288 := HeckeWeil.Money.payRight _ _ _ q1287 _ (HeckeWeil.Money.payLeft _ _ _ q1277 _ q1284)
   have q1289 := HeckeWeil.Money.payLeaf 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664
     (log (HeckeWeil.Money.NormLemma.qp 2 0))
   let q1290 := HeckeWeil.Money.scale 0 q1128
   have q1291 := HeckeWeil.Money.payRight _ _ _ q1279 _ (HeckeWeil.Money.payRight _ _ _ q1290 _ q1289)
   have q1292 := HeckeWeil.Money.payLeft _ _ _ q1277 _ (HeckeWeil.Money.payRight _ _ _ q1177 _ q1291)
   have q1293 := HeckeWeil.Money.payLeaf 0 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1140
   let q1294 := q1290 + HeckeWeil.Money.scale 4645988583027213154486607973468408647079253333333333333333333333333333333333333333333333333333333291930141476828020585810477716972262834021859328 (log (HeckeWeil.Money.NormLemma.qp 2 0))
   have q1295 := HeckeWeil.Money.payRight _ _ _ q1177 _ (HeckeWeil.Money.payLeft _ _ _ q1294 _ q1293)
   have q1296 := HeckeWeil.Money.payRight _ _ _ q1287 _ (HeckeWeil.Money.payLeft _ _ _ q1277 _ q1295)
   have q1297 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1287 _ q1292) q1296
   have q1299 := HeckeWeil.Money.payLeaf 0 577325445694632643681205602590989969933729792 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q1300 := q844 + HeckeWeil.Money.scale 1154650891389265287362411205181979939867459584 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q1301 := HeckeWeil.Money.payLeft _ _ _ (q1184 + q1300) _ (HeckeWeil.Money.payRight _ _ _ q1275 _ q1299)
   let q1302 := q1177 + (q1178 + q1294)
   have q1303 := HeckeWeil.Money.payRight _ _ _ q1287 _ (HeckeWeil.Money.payRight _ _ _ q1302 _ q1301)
   have q1304 := HeckeWeil.Money.payLeaf 0 577325445694632643681205602590989969933729792 q656
   have q1305 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1154650891389265287362411205181979939867459584 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q1304
   have q1306 := HeckeWeil.Money.payRight _ _ _ q1276 _ (HeckeWeil.Money.payRight _ _ _ q1184 _ q1305)
   have q1307 := HeckeWeil.Money.payRight _ _ _ q1287 _ (HeckeWeil.Money.payRight _ _ _ q1302 _ q1306)
   have q1308 := HeckeWeil.Money.payLeaf 577325445694632643681205602590989969933729792 577325445694632643681205602590989969933729792 q652
   let q1309 := q1275 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q1310 := HeckeWeil.Money.payRight _ _ _ q1309 _ (HeckeWeil.Money.payLeft _ _ _ q1300 _ q1308)
   have q1311 := HeckeWeil.Money.payRight _ _ _ q1287 _ (HeckeWeil.Money.payRight _ _ _ q1302 _ q1310)
   have q1313 := HeckeWeil.Money.payLeaf 0 8328410930389968893266093516892526975385600000000000000000000000000000000000000000000000000000000000832841093038996889326609351689252697538560000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1314 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 577325445694632643681205602590989969933729792 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q1268 _ q1313)
   let q1315 := HeckeWeil.Money.scale 1154650891389265287362411205181979939867459584 q652
   let q1316 := q1309 + (q1315 + q1300)
   let q1317 := q1302 + q1316
   have q1318 := HeckeWeil.Money.payLeft _ _ _ q1317 _ (HeckeWeil.Money.payLeft _ _ _ q1286 _ q1314)
   let q1319 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1268
   let q1320 := HeckeWeil.Money.scale 577325445694632643681205602590989969933729792 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q1319 + q1286 + q1317
   have q1321 := HeckeWeil.Money.payScale 832841093038996889326609351689252697538560000000000000000000000000000000000000000000000000000000000083284109303899688932660935168925269753856 10000 q1320 (q1287 + q1317) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q1318
   have q1322 := HeckeWeil.Money.payLeaf 577325445694632643681205602590989969933729792 5773254456946326436812056025909899699337297920000000000000000000000000000000000000000000000000000000577325445694632643681205602590989969933729792 1
   have q1323 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1322
   have q1324 := HeckeWeil.Money.payLeft _ _ _ q1286 _ (HeckeWeil.Money.payLeft _ _ _ q1319 _ q1323)
   let q1325 := HeckeWeil.Money.scale 5773254456946326436812056025909899699337297920000000000000000000000000000000000000000000000000000001154650891389265287362411205181979939867459584 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q1319 + q1286
   let q1326 := q1325 + q1317
   have q1327 := HeckeWeil.Money.payScale 832841093038996889326609351689252697538560000000000000000000000000000000000000000000000000000000000083284109303899688932660935168925269753856 6932 q1320 q1326 1
     (HeckeWeil.Money.payLeft _ _ _ q1317 _ q1324)
   have q1329 := HeckeWeil.Money.payRight _ _ _ q1325 _
     (@HeckeWeil.Money.payLeft 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 _ q1302 q1316 _
     (@HeckeWeil.Money.payRight 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 _ _ q1177 _
     (@HeckeWeil.Money.payRight 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 _ q1294 q1178 _
     (HeckeWeil.Money.payRight _ _ _ q1290 _ q1289))))
   let q1330 := q1177 + (q1178 + (q1290 + HeckeWeil.Money.scale 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 (log
     (HeckeWeil.Money.NormLemma.qp 2 0))))
   let q1331 := q1330 + q1316
   let q1332 := q1325 + q1331
   have q1333 := HeckeWeil.Money.payScale 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184 4096 q1332 q1326 (log
     (HeckeWeil.Money.NormLemma.qp 2 0)) q1329
   have q1334 := HeckeWeil.Money.payLeaf 0 3682422347362755738779485543424118328306346666666666666666666666666666666666666666666666666666666633850391675908732624959403297888293772131827712 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1335 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5773254456946326436812056025909899699337297920000000000000000000000000000000000000000000000000000001154650891389265287362411205181979939867459584 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q1268 _ q1334)
   have q1336 := HeckeWeil.Money.payLeft _ _ _ q1331 _ (HeckeWeil.Money.payLeft _ _ _ q1286 _ q1335)
   let q1337 := HeckeWeil.Money.scale 5773254456946326436812056025909899699337297920000000000000000000000000000000000000000000000000000001154650891389265287362411205181979939867459584 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3682422347362755738779485543424118328306346666666666666666666666666666666666666666666666666666666633850391675908732624959403297888293772131827712
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1268)
   let q1338 := q1337 + q1286
   have q1339 := HeckeWeil.Money.payScale 567137278201564105772291012386280352426666666666666666666666666666666666666666666666666666666666661612566098245607981666318080685090677981184 6493 q1332 (q1338 + q1331) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q1336
   have q1343 := HeckeWeil.Money.payLeaf 577325445694632643681205602590989969933729792 577325445694632643681205602590989969933729792 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q1344 := HeckeWeil.Money.payRight _ _ _ q1315 _ (HeckeWeil.Money.payRight _ _ _ q844 _ q1343)
   have q1345 := HeckeWeil.Money.payRight _ _ _ q1330 _ (HeckeWeil.Money.payRight _ _ _ q1309 _ q1344)
   have q1346 := HeckeWeil.Money.payRight _ _ _ q1330 _ (@HeckeWeil.Money.payRight 577325445694632643681205602590989969933729792 _ _ q1309 q656 (@HeckeWeil.Money.payRight 577325445694632643681205602590989969933729792 _ q1186 q1315 q656
     (@HeckeWeil.Money.payLeft 577325445694632643681205602590989969933729792 q844 q1185 _ q656 q1304)))
   have q1348 := HeckeWeil.Money.payLeaf 929197716605442630897321594693681729415850666666666666666666666666666666666666666666666666666666658386028295365604117162095543394452566804371865600 929197716605442630897321594693681729415850666666666666666666666666666666666666666666666666666666658386028295365604117162095543394452566804371865600 q75
   have q1349 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q1348
   let q1350 := q1315 + q1186
   have q1351 := HeckeWeil.Money.payRight _ _ _ q1330 _ (HeckeWeil.Money.payLeft _ _ _ q1350 _ q1349)
   have q1353 := HeckeWeil.Money.payLeaf 0 929197716605442630897321594693681729415850666666666666666666666666666666666666666666666666666666658386028295365604117162095543394452566804370168993 q16
   have q1354 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1154650891389265287362411205181979939867459584 (log 1)) _ q1353
   have q1355 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3682422347362755738779485543424118328306346666666666666666666666666666666666666666666666666666666633850391675908732624959403297888293772131827712 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1354
   have q1356 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5773254456946326436812056025909899699337297920000000000000000000000000000000000000000000000000000001154650891389265287362411205181979939867459584 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1355
   let q1357 := q1192 + q1285
   let q1358 := q1182 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q1359 := q1330 + (q1358 + q1350)
   have q1360 := HeckeWeil.Money.payLeft _ _ _ q1359 _ (HeckeWeil.Money.payLeft _ _ _ q1357 _ q1356)
   let q1363 := HeckeWeil.Money.scale 929197716605442630897321594693681729415850666666666666666666666666666666666666666666666666666666658386028295365604117162095543394452566804370168993 q16 + HeckeWeil.Money.scale 1154650891389265287362411205181979939867459584
     (log 1)
   let q1364 := HeckeWeil.Money.scale 3682422347362755738779485543424118328306346666666666666666666666666666666666666666666666666666666707748048724821711016153720429535009923649241088 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1363
   let q1365 := HeckeWeil.Money.scale 5773254456946326436812056025909899699337297920000000000000000000000000000000000000000000000000000000577325445694632643681205602590989969933729792 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q1364 + q1357
   have q1366 := HeckeWeil.Money.payRight _ _ _ q1365 _ (@HeckeWeil.Money.payRight 577325445694632643681205602590989969933729792 _ _ q1330 q652 (@HeckeWeil.Money.payRight 577325445694632643681205602590989969933729792 q1187 q1350 q1358 q652
     (@HeckeWeil.Money.payLeft 577325445694632643681205602590989969933729792 q1184 q1315 q1186 q652 q1308)))
   have q1367 := HeckeWeil.Money.payLeaf 5773254456946326436812056025909899699337297920000000000000000000000000000000000000000000000000000000577325445694632643681205602590989969933729792 577325445694632643681205602590989969933729792 1
   have q1368 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1367
   have q1369 := HeckeWeil.Money.payLeft _ _ _ q1357 _ (HeckeWeil.Money.payLeft _ _ _ q1364 _ q1368)
   have q1370 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1366 (HeckeWeil.Money.payLeft _ _ _ q1359 _ q1369)
   have q1371 := HeckeWeil.Money.payLeaf 3682422347362755738779485543424118328306346666666666666666666666666666666666666666666666666666666633850391675908732624959403297888293772131827712 73897657048912978391194317131646716151517413376 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1372 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5773254456946326436812056025909899699337297920000000000000000000000000000000000000000000000000000001154650891389265287362411205181979939867459584 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q1363 _ q1371)
   have q1373 := HeckeWeil.Money.payLeft _ _ _ q1359 _ (HeckeWeil.Money.payLeft _ _ _ q1357 _ q1372)
   let q1374 := HeckeWeil.Money.scale 5773254456946326436812056025909899699337297920000000000000000000000000000000000000000000000000000001154650891389265287362411205181979939867459584 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3682422347362755738779485543424118328306346666666666666666666666666666666666666666666666666666666633850391675908732624959403297888293772131827712
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1363) + q1357 + q1359
   have q1375 := HeckeWeil.Money.payScale 577325445694632643681205602590989969933729792 128 q1374
     (HeckeWeil.Money.scale 5773254456946326436812056025909899699337297920000000000000000000000000000000000000000000000000000001154650891389265287362411205181979939867459584 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q1364 + q1357 + q1359) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q1373
   have q1376 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1370 (HeckeWeil.Money.payNeg _ _ _ _ q1375)
   let q1377 := q1358 + q1187
   let q1378 := q1330 + q1377
   have q1379 := HeckeWeil.Money.payScale 1696607 340282366920938463463374607431768211456 (q1365 + q1378) q1374 q653 q1376
   have q1380 := HeckeWeil.Money.payLeaf 929197716605442630897321594693681729415850666666666666666666666666666666666666666666666666666666658386028295365604117162095543394452566804370168993 1696607 q16
   have q1381 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1154650891389265287362411205181979939867459584 (log 1)) _ q1380
   have q1382 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3682422347362755738779485543424118328306346666666666666666666666666666666666666666666666666666666707748048724821711016153720429535009923649241088 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1381
   have q1383 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5773254456946326436812056025909899699337297920000000000000000000000000000000000000000000000000000000577325445694632643681205602590989969933729792 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1382
   have q1384 := HeckeWeil.Money.payLeft _ _ _ q1378 _ (HeckeWeil.Money.payLeft _ _ _ q1357 _ q1383)
   have q1386 := HeckeWeil.Money.payRight _ _ _ q1192 _
     (@HeckeWeil.Money.payRight 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1169 _ q1167 q22
     (@HeckeWeil.Money.payLeft 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 _ q1213 q1168 q22
     (@HeckeWeil.Money.payLeaf 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q22)))
   let q1387 := q1172 + HeckeWeil.Money.scale 1154650891389265287362411205181979939867459584 (log 1)
   let q1388 := HeckeWeil.Money.scale 5773254456946326436812056025909899699337297920000000000000000000000000000000000000000000000000000000577325445694632643681205602590989969933729792 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 3682422347362755738779485543424118328306346666666666666666666666666666666666666666666666666666666707748048724821711016153720429535009923649241088
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1387)
   have q1389 := HeckeWeil.Money.payLeft _ _ _ q1378 _ (HeckeWeil.Money.payRight _ _ _ q1388 _ q1386)
   have q1390 := HeckeWeil.Money.payLeaf 3682422347362755738779485543424118328306346666666666666666666666666666666666666666666666666666666707748048724821711016153720429535009923649241088 4645988583027213154486607973468408647079253333333333333333333333333333333333333333333333333333333291930141476828020585810477716972262834021859328
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1391 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5773254456946326436812056025909899699337297920000000000000000000000000000000000000000000000000000000577325445694632643681205602590989969933729792 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q1387 _ q1390)
   have q1392 := HeckeWeil.Money.payLeft _ _ _ q1378 _ (HeckeWeil.Money.payLeft _ _ _ q1193 _ q1391)
   let q1393 := HeckeWeil.Money.scale 5773254456946326436812056025909899699337297920000000000000000000000000000000000000000000000000000000577325445694632643681205602590989969933729792 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8328410930389968893266093516892526975385599999999999999999999999999999999999999999999999999999999999678190201649731601964198146507272757671100416
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1387) + q1193
   have q1394 := HeckeWeil.Money.payScale 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 2 (q1388 + q1193 + q1378) (q1393 + q1378) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q1392
   have q1395 := HeckeWeil.Money.payRight _ _ _ q1177 _
     (@HeckeWeil.Money.payRight 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 _ q1179 q1178 q1128
     (@HeckeWeil.Money.payLeft 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1290 _ _ q1128
     (@HeckeWeil.Money.payLeaf 0 2322994291513606577243303986734204323539626666666666666666666666666666666666666666666666666666666645965070738414010292905238858486131417010929664 q1128)))
   have q1396 := HeckeWeil.Money.payRight _ _ _ q1393 _ (HeckeWeil.Money.payLeft _ _ _ q1377 _ q1395)
   have q1398 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8328410930389968893266093516892526975385599999999999999999999999999999999999999999999999999999999999678190201649731601964198146507272757671100416 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q1172 _ q1255)
   have q1399 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5773254456946326436812056025909899699337297920000000000000000000000000000000000000000000000000000000577325445694632643681205602590989969933729792 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1398
   let q1400 := q1181 + q1377
   have q1401 := HeckeWeil.Money.payLeft _ _ _ q1400 _ (HeckeWeil.Money.payLeft _ _ _ q1193 _ q1399)
   have q1402 := HeckeWeil.Money.payLeaf 8328410930389968893266093516892526975385599999999999999999999999999999999999999999999999999999999999678190201649731601964198146507272757671100416 1154650891389265287362411205181979939867459584 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1403 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5773254456946326436812056025909899699337297920000000000000000000000000000000000000000000000000000000577325445694632643681205602590989969933729792 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q1173 _ q1402)
   have q1404 := HeckeWeil.Money.payLeft _ _ _ q1400 _ (HeckeWeil.Money.payLeft _ _ _ q1193 _ q1403)
   have q1405 := HeckeWeil.Money.payScale 577325445694632643681205602590989969933729792 2
     (HeckeWeil.Money.scale 5773254456946326436812056025909899699337297920000000000000000000000000000000000000000000000000000000577325445694632643681205602590989969933729792 1 + HeckeWeil.Money.scale 577325445694632643681205602590989969933729792
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8328410930389968893266093516892526975385599999999999999999999999999999999999999999999999999999999999678190201649731601964198146507272757671100416
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1173) + q1193 + q1400) (q1194 + q1400) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q1404
   have q1406 := HeckeWeil.Money.payLeft _ _ _ q1187 _ (@HeckeWeil.Money.payRight 577325445694632643681205602590989969933729792 _ _ q1182 _ q1299)
   have q1407 := HeckeWeil.Money.payRight _ _ _ q1194 _ (HeckeWeil.Money.payRight _ _ _ q1181 _ q1406)
   have q1415 := fun (q1135 : q13 = q504 → q10 = q502 → q22 = q500 → q38 = q492 → q1136 = q1137 → q1138 = q1139 → q75 = q16 → q1140 = q1141 → q1128 = q1142 → HeckeWeil.Money.scale 4096 (log
     (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (log (HeckeWeil.Money.NormLemma.qp 1 0)) → q75 ≤ q7 → 0 < q16 → q22 ≤ q1129 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) → 1 ≤ HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1143 : q654 ≤ q16) (q1144 : q652 = q657) (q1145 : 0 < q16) (q1146 : q1128 = q1142) (q1147 : q1140 = q1141) (q1148 : q75 ≤ q7)
     (q1149 : q75 = q16) (q1150 : log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q656) (q1151 : HeckeWeil.Money.scale 4096 (log
     (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1152 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1)
     (q1153 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1154 : log 1 = 0) (q1155 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q1156 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q1157 : q1138 = q1139) (q1158 : q1136 = q1137) (q1159 : q38 = q492) (q1160 : q22 = q500) (q1161 : q10 = q502) (q1162 : q13 = q504) (q1163 : @LT.lt ℝ _ 0 1) => have q1197 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1195
     (HeckeWeil.Money.payLeft _ _ _ q1189 _ q1196) (HeckeWeil.Money.flipEq _ _ q1162) :); have q1207 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1201 q1206 (HeckeWeil.Money.weakenEq _ _ q1161) :);
     have q1211 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1208 q1210 (HeckeWeil.Money.flipEq _ _ q1160) :); have q1221 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1189 _ q1215) q1220
     (HeckeWeil.Money.weakenEq _ _ q1159) :); have q1227 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1225 (HeckeWeil.Money.payRight _ _ _ q1224 _ q1226) (HeckeWeil.Money.flipEq _ _ q1158) :); have q1228 := (HeckeWeil.Money.stepLL _ _ _ q1211
     (HeckeWeil.Money.stepLL _ _ _ q1221 q1227) :); have q1229 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1197 q1207) q1228 :); have q1237 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q1224 _ q1232) (HeckeWeil.Money.payNeg _ _ _ _ q1236) (HeckeWeil.Money.weakenEq _ _ q1157) :); have q1251 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1246 q1250 (@HeckeWeil.Money.flipEq _ _ q1156) :);
     have q1254 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1243 _ q1249) q1253 (@HeckeWeil.Money.flipEq _ _ q1155) :); have q1261 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 577325445694632643681205602590989969933729792 _) q1260 (HeckeWeil.Money.flipEq _ _ q1154) :); have q1271 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1266 (HeckeWeil.Money.payRight _ _ _ q1270 _ q1267)
     (HeckeWeil.Money.flipEq _ _ q1149) :); have q1272 := (HeckeWeil.Money.stepLL _ _ _ q1254 (HeckeWeil.Money.stepLL _ _ _ q1261 q1271) :); have q1273 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1237 q1251) q1272 :);
     have q1283 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1278 q1282 (HeckeWeil.Money.weakenEq _ _ q1147) :); have q1298 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1288 q1297 (HeckeWeil.Money.weakenEq _ _ q1146) :);
     have q1312 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1303 q1307) q1311 (HeckeWeil.Money.flipEq _ _ q1144) :); have q1328 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1321 q1327 q1152 :);
     have q1340 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1333 q1339 q1151 :); have q1341 := (HeckeWeil.Money.stepLT _ _ _ q1312 (HeckeWeil.Money.stepTL _ _ _ q1328 q1340) :); have q1342 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q1283 q1298) q1341 :); have q1347 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1338 _ q1345) (HeckeWeil.Money.payRight _ _ _ q1338 _ q1346) q1150 :);
     have q1352 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1338 _ q1351)
     (@HeckeWeil.Money.payLeft 929197716605442630897321594693681729415850666666666666666666666666666666666666666666666666666666658386028295365604117162095543394452566804371865600 q1338 _ _ q7
     (@HeckeWeil.Money.payRight 929197716605442630897321594693681729415850666666666666666666666666666666666666666666666666666666658386028295365604117162095543394452566804371865600 q1286 _ q1337 q7
     (@HeckeWeil.Money.payLeft 929197716605442630897321594693681729415850666666666666666666666666666666666666666666666666666666658386028295365604117162095543394452566804371865600 q1191 q1192 q1285 q7
     (HeckeWeil.Money.payRight _ _ _ q1166 _ q1165)))) q1148 :); have q1361 := (HeckeWeil.Money.payLt _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 929197716605442630897321594693681729415850666666666666666666666666666666666666666666666666666666658386028295365604117162095543394452566804370168993 _) q1360 q1145 :);
     have q1362 := (HeckeWeil.Money.stepLT _ _ _ q1347 (HeckeWeil.Money.stepLT _ _ _ q1352 q1361) :); have q1385 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1379 q1384 q1143 :); have q1414 := (fun (q1164 : q22 ≤ q1129) =>
     have q1397 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1389 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1394 q1396) q1164 :); have q1408 := (q1135 q1162 q1161 q1160 q1159 q1158 q1157 q1149 q1147 q1146 q1151 q1148 q1145 q1164 q1153 :);
     have q1409 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q938 2) q1163 q1408 :);
     have q1410 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1401 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1405 q1407) q1409 :); have q1411 := (HeckeWeil.Money.stepLL _ _ _ q1385 (HeckeWeil.Money.stepLL _ _ _ q1397 q1410) :);
     have q1412 := (HeckeWeil.Money.stepTT _ _ _ q1342 (HeckeWeil.Money.stepTL _ _ _ q1362 q1411) :); have q1413 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1229 q1273) q1412 :); (HeckeWeil.Money.crash _ q1413 :) :);
     (HeckeWeil.Money.refuteLe _ _ q1414 :)
   let q1431 := HeckeWeil.Money.scale 1839136768 q13
   have q1432 := HeckeWeil.Money.payRight _ _ _ q1431 _ (HeckeWeil.Money.payLeaf 0 9679667200 q7)
   let q1433 := HeckeWeil.Money.scale 24199168 q10
   let q1434 := HeckeWeil.Money.scale 24199168 q22
   let q1435 := q1433 + q1434
   let q1436 := HeckeWeil.Money.scale 9679667200 q16
   let q1437 := HeckeWeil.Money.scale 33927245 1 + (HeckeWeil.Money.scale 135708980 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1436)
   have q1438 := HeckeWeil.Money.payRight _ _ _ q1437 _ (HeckeWeil.Money.payLeft _ _ _ q1435 _ q1432)
   let q1439 := HeckeWeil.Money.scale 24199168 q1136
   let q1440 := q1439 + HeckeWeil.Money.scale 24199168 q1138
   let q1441 := HeckeWeil.Money.scale 24199168 q38 + q1440
   let q1442 := HeckeWeil.Money.scale 24199168 q1140
   let q1443 := HeckeWeil.Money.scale 24199168 q1128
   let q1444 := q1442 + q1443
   let q1445 := HeckeWeil.Money.scale 24199168 (log (HeckeWeil.Money.NormLemma.qp 2 0)) + HeckeWeil.Money.scale 9679667200 q75
   let q1446 := q1444 + q1445
   let q1447 := q1441 + q1446
   let q1448 := q1431 + q82
   let q1449 := q1431 + HeckeWeil.Money.scale 9679667200 q7
   let q1450 := q1449 + q1435
   let q1451 := q1437 + q1450 + q1447
   have q1452 := HeckeWeil.Money.payScale 96796672 100 (q1437 + (q1448 + q1435) + q1447) q1451 q7 (HeckeWeil.Money.payLeft _ _ _ q1447 _ q1438)
   have q1453 := HeckeWeil.Money.payRight _ _ _ q1437 _ (@HeckeWeil.Money.payLeft 96796672 q1448 _ q1435 q13 (@HeckeWeil.Money.payLeft 96796672 q1431 _ q82 q13 (@HeckeWeil.Money.payLeaf 1839136768 96796672 q13)))
   have q1455 := HeckeWeil.Money.payLeft _ _ _ q1434 _ (HeckeWeil.Money.payLeaf 0 24199168 q10)
   let q1456 := HeckeWeil.Money.scale 1935933440 q13 + q82
   have q1457 := HeckeWeil.Money.payRight _ _ _ q1437 _ (HeckeWeil.Money.payRight _ _ _ q1456 _ q1455)
   let q1458 := q94 + q1434
   have q1459 := HeckeWeil.Money.payLeft _ _ _ q1458 _ (@HeckeWeil.Money.payLeft 1693941760 _ _ q82 q13 (@HeckeWeil.Money.payLeaf 1935933440 1693941760 q13))
   have q1460 := HeckeWeil.Money.payLeft _ _ _ q1447 _ (HeckeWeil.Money.payRight _ _ _ q1437 _ q1459)
   let q1461 := HeckeWeil.Money.scale 3629875200 q13 + q82
   have q1462 := HeckeWeil.Money.payScale 24199168 70 (q1437 + (q1456 + q1458) + q1447) (q1437 + (q1461 + q1458) + q1447) q13 q1460
   have q1464 := HeckeWeil.Money.payNeg _ _ _ _ (@HeckeWeil.Money.payLeft 24199168 _ _ q1447 q10 (@HeckeWeil.Money.payRight 24199168 _ _ q1437 q10 (@HeckeWeil.Money.payRight 24199168 q1458 q1435 q1461 q10 q1455)))
   have q1465 := HeckeWeil.Money.payRight _ _ _ q1437 _ (@HeckeWeil.Money.payRight 24199168 q1435 _ q1461 q22 (@HeckeWeil.Money.payRight 24199168 q1434 _ q1433 q22 (@HeckeWeil.Money.payLeaf 24199168 24199168 q22)))
   let q1468 := q1433 + HeckeWeil.Money.scale 48398336 q22
   let q1469 := q1437 + (q1461 + q1468)
   have q1470 := HeckeWeil.Money.payRight _ _ _ q1469 _ (@HeckeWeil.Money.payLeft 24199168 _ q1441 q1446 q38 (@HeckeWeil.Money.payLeft 24199168 q749 _ q1440 q38 (@HeckeWeil.Money.payLeaf 0 24199168 q38)))
   have q1471 := HeckeWeil.Money.payRight _ _ _ q1437 _ (@HeckeWeil.Money.payLeft 48398336 q1461 _ q1468 q13 (@HeckeWeil.Money.payLeft 48398336 _ _ q82 q13 (@HeckeWeil.Money.payLeaf 3629875200 48398336 q13)))
   let q1472 := q749 + q1440 + q1446
   let q1473 := q1437 + (HeckeWeil.Money.scale 3678273536 q13 + q82 + q1468) + q1472
   have q1474 := HeckeWeil.Money.payScale 24199168 2 (q1469 + q1472) q1473 q13 (HeckeWeil.Money.payLeft _ _ _ q1472 _ q1471)
   have q1476 := HeckeWeil.Money.payRight _ _ _ q1437 _ (@HeckeWeil.Money.payLeft 1839136768 q1448 _ q1468 q13 (@HeckeWeil.Money.payLeft 1839136768 q1431 _ q82 q13 (@HeckeWeil.Money.payLeaf 1839136768 1839136768 q13)))
   let q1477 := q1448 + q1468
   let q1478 := q1437 + q1477
   have q1479 := HeckeWeil.Money.payScale 24199168 76 (q1478 + q1472) q1473 q13 (HeckeWeil.Money.payLeft _ _ _ q1472 _ q1476)
   have q1480 := HeckeWeil.Money.payLeft _ _ _ q1446 _ (@HeckeWeil.Money.payRight 24199168 q1440 _ q749 q1136 (@HeckeWeil.Money.payLeft 24199168 q1439 _ _ q1136 (@HeckeWeil.Money.payLeaf 24199168 24199168 q1136)))
   have q1482 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 48398336 q1136) _ (HeckeWeil.Money.payLeaf 0 24199168 q1138)
   have q1483 := HeckeWeil.Money.payLeft _ _ _ q1446 _ (HeckeWeil.Money.payRight _ _ _ q749 _ q1482)
   have q1484 := HeckeWeil.Money.payLeft _ _ _ q1446 _ (@HeckeWeil.Money.payRight 24199168 _ _ q749 q1136 (@HeckeWeil.Money.payLeft 24199168 q1439 _ q1234 q1136 (@HeckeWeil.Money.payLeaf 24199168 24199168 q1136)))
   have q1485 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1478 _ q1484)
   have q1487 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 135708980 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 9679667200 q16)
   have q1488 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 33927245 1) _ q1487
   let q1489 := q749 + (q1439 + q1234)
   have q1490 := HeckeWeil.Money.payLeft _ _ _ (q1489 + q1446) _ (HeckeWeil.Money.payLeft _ _ _ q1477 _ q1488)
   have q1491 := HeckeWeil.Money.payLeaf 9679667200 9679667200 q75
   have q1492 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 24199168 (log (HeckeWeil.Money.NormLemma.qp 2 0))) _ q1491
   have q1493 := HeckeWeil.Money.payRight _ _ _ q1489 _ (HeckeWeil.Money.payRight _ _ _ q1444 _ q1492)
   let q1494 := HeckeWeil.Money.scale 33927245 1 + (HeckeWeil.Money.scale 135708980 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q224) + q1477
   have q1497 := HeckeWeil.Money.payLeft _ _ _ q1443 _ (HeckeWeil.Money.payLeaf 0 24199168 q1140)
   let q1498 := HeckeWeil.Money.scale 19359334400 q75
   let q1499 := HeckeWeil.Money.scale 24199168 (log (HeckeWeil.Money.NormLemma.qp 2 0)) + q1498
   have q1500 := HeckeWeil.Money.payRight _ _ _ q1489 _ (HeckeWeil.Money.payLeft _ _ _ q1499 _ q1497)
   let q1501 := q1279 + q1443 + q1499
   have q1502 := HeckeWeil.Money.payLeft _ _ _ q1501 _ (@HeckeWeil.Money.payRight 24199168 _ q1440 q749 q1138 (@HeckeWeil.Money.payRight 24199168 q1234 _ q1439 q1138 (HeckeWeil.Money.payLeaf 0 24199168 q1138)))
   have q1503 := HeckeWeil.Money.payLeft _ _ _ q1501 _ (@HeckeWeil.Money.payLeft 24199168 q749 _ q1440 q38 (@HeckeWeil.Money.payLeaf 0 24199168 q38))
   have q1504 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1494 _ q1502) (HeckeWeil.Money.payRight _ _ _ q1494 _ q1503)
   have q1506 := HeckeWeil.Money.payRight _ _ _ q1441 _ (@HeckeWeil.Money.payLeft 24199168 _ _ q1499 q1128 (@HeckeWeil.Money.payRight 24199168 q1290 q1443 q1279 q1128 (@HeckeWeil.Money.payLeaf 0 24199168 q1128)))
   have q1507 := HeckeWeil.Money.payLeaf 24199168 24199168 (log (HeckeWeil.Money.NormLemma.qp 2 0))
   have q1508 := HeckeWeil.Money.payRight _ _ _ (q1279 + q1290) _ (HeckeWeil.Money.payLeft _ _ _ q1498 _ q1507)
   have q1509 := HeckeWeil.Money.payRight _ _ _ q1494 _ (HeckeWeil.Money.payRight _ _ _ q1441 _ q1508)
   have q1510 := HeckeWeil.Money.payLeft _ _ _ q1290 _ (HeckeWeil.Money.payLeaf 0 24199168 q1140)
   let q1511 := HeckeWeil.Money.scale 48398336 (log (HeckeWeil.Money.NormLemma.qp 2 0)) + q1498
   have q1512 := HeckeWeil.Money.payRight _ _ _ q1441 _ (HeckeWeil.Money.payLeft _ _ _ q1511 _ q1510)
   have q1513 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1509 (HeckeWeil.Money.payRight _ _ _ q1494 _ q1512)
   let q1515 := q1442 + q1290
   let q1516 := q1441 + (q1515 + q1499)
   let q1517 := q1494 + q1516
   have q1518 := HeckeWeil.Money.payScale 5908 4096 q1517 (q1494 + (q1441 + (q1515 + q1511))) (log (HeckeWeil.Money.NormLemma.qp 2 0)) (@HeckeWeil.Money.payRight 24199168 _ _ q1494 _ (@HeckeWeil.Money.payRight 24199168 _ _ q1441 _
     (@HeckeWeil.Money.payRight 24199168 q1499 q1511 _ _ (HeckeWeil.Money.payLeft _ _ _ q1498 _ q1507))))
   have q1519 := HeckeWeil.Money.payLeaf 135708980 38360644 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1520 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 33927245 1) _ (HeckeWeil.Money.payLeft _ _ _ q224 _ q1519)
   have q1521 := HeckeWeil.Money.payLeft _ _ _ q1516 _ (HeckeWeil.Money.payLeft _ _ _ q1477 _ q1520)
   let q1522 := HeckeWeil.Money.scale 33927245 1 + (HeckeWeil.Money.scale 174069624 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q224)
   let q1523 := q1522 + q1477
   have q1524 := HeckeWeil.Money.payScale 5908 6493 q1517 (q1523 + q1516) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q1521
   have q1528 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 174069624 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 9679667200 q16)
   have q1529 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 33927245 1) _ q1528
   have q1530 := HeckeWeil.Money.payLeft _ _ _ (q1449 + q1468) _ q1529
   let q1531 := q1441 + (q1515 + q1445)
   have q1533 := HeckeWeil.Money.payRight _ _ _ q1449 _ (@HeckeWeil.Money.payRight 24199168 q1434 _ q1433 q22 (@HeckeWeil.Money.payLeaf 24199168 24199168 q22))
   let q1534 := HeckeWeil.Money.scale 33927245 1 + (HeckeWeil.Money.scale 174069624 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1436)
   have q1535 := HeckeWeil.Money.payLeft _ _ _ q1531 _ (HeckeWeil.Money.payRight _ _ _ q1534 _ q1533)
   have q1536 := HeckeWeil.Money.payLeaf 174069624 48398336 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1537 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 33927245 1) _ (HeckeWeil.Money.payLeft _ _ _ q1436 _ q1536)
   have q1538 := HeckeWeil.Money.payLeft _ _ _ q1531 _ (HeckeWeil.Money.payLeft _ _ _ q1450 _ q1537)
   let q1539 := HeckeWeil.Money.scale 33927245 1 + (HeckeWeil.Money.scale 222467960 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1436) + q1450
   have q1540 := HeckeWeil.Money.payScale 24199168 2 (q1534 + q1450 + q1531) (q1539 + q1531) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q1538
   have q1541 := HeckeWeil.Money.payRight _ _ _ q1442 _ (HeckeWeil.Money.payLeaf 0 24199168 q1128)
   have q1542 := HeckeWeil.Money.payRight _ _ _ q1441 _ (HeckeWeil.Money.payLeft _ _ _ q1445 _ q1541)
   have q1543 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1540 (HeckeWeil.Money.payRight _ _ _ q1539 _ q1542)
   have q1545 := HeckeWeil.Money.payLeaf 86758980 135708980 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1546 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 33927245 1) _ (HeckeWeil.Money.payLeft _ _ _ q1436 _ q1545)
   have q1547 := HeckeWeil.Money.payLeft _ _ _ q1447 _ (HeckeWeil.Money.payLeft _ _ _ q1450 _ q1546)
   let q1548 := HeckeWeil.Money.scale 86758980 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1436
   let q1549 := HeckeWeil.Money.scale 33927245 1 + q1548
   let q1550 := q1549 + q1450 + q1447
   have q1551 := HeckeWeil.Money.payScale 33927245 4 q1550 (q1539 + q1447) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q1547
   have q1552 := HeckeWeil.Money.payLeft _ _ _ q1548 _ (HeckeWeil.Money.payLeaf 33927245 33927245 1)
   have q1553 := HeckeWeil.Money.payLeft 33927245 q1549 (HeckeWeil.Money.scale 67854490 1 + q1548) q1450 1 q1552
   have q1555 := HeckeWeil.Money.payLeaf 86758980 48950000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1556 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 33927245 1) _ (HeckeWeil.Money.payLeft _ _ _ q1436 _ q1555)
   have q1557 := HeckeWeil.Money.payLeft _ _ _ q1447 _ (HeckeWeil.Money.payLeft _ _ _ q1450 _ q1556)
   have q1558 := HeckeWeil.Money.payScale 4895 10000 q1550 q1451 (log (HeckeWeil.Money.NormLemma.qp 1 0)) q1557
   have q1563 := fun (q1416 : q13 = q504) (q1417 : q10 = q502) (q1418 : q22 = q500) (q1419 : q38 = q492) (q1420 : q1136 = q1137) (q1421 : q1138 = q1139) (q1422 : q75 = q16) (q1423 : q1140 = q1141) (q1424 : q1128 = q1142)
     (q1425 : HeckeWeil.Money.scale 4096 (log (HeckeWeil.Money.NormLemma.qp 2 0)) ≤ HeckeWeil.Money.scale 6493 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q1426 : q75 ≤ q7) (q1427 : 0 < q16) (q1428 : q22 ≤ q1129)
     (q1429 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) => have q1454 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1452 (HeckeWeil.Money.payLeft _ _ _ q1447 _ q1453)
     (HeckeWeil.Money.flipEq _ _ q1416) :); have q1463 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1447 _ q1457) q1462 (HeckeWeil.Money.weakenEq _ _ q1417) :); have q1466 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1464
     (HeckeWeil.Money.payLeft _ _ _ q1447 _ q1465) (HeckeWeil.Money.flipEq _ _ q1418) :); have q1467 := (HeckeWeil.Money.stepLL _ _ _ q1454 (HeckeWeil.Money.stepLL _ _ _ q1463 q1466) :);
     have q1475 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1470 q1474 (HeckeWeil.Money.weakenEq _ _ q1419) :); have q1481 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1479 (HeckeWeil.Money.payRight _ _ _ q1478 _ q1480)
     (HeckeWeil.Money.flipEq _ _ q1420) :); have q1486 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1478 _ q1483) q1485 (HeckeWeil.Money.weakenEq _ _ q1421) :);
     have q1495 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1490 (HeckeWeil.Money.payRight _ _ _ q1494 _ q1493) (HeckeWeil.Money.flipEq _ _ q1422) :); have q1496 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1475 q1481)
     (HeckeWeil.Money.stepLL _ _ _ q1486 q1495) :); have q1505 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1494 _ q1500) q1504 (HeckeWeil.Money.weakenEq _ _ q1423) :);
     have q1514 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1494 _ q1506) q1513 (HeckeWeil.Money.weakenEq _ _ q1424) :); have q1525 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1518 q1524 q1425 :);
     have q1526 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 9679667200 _ q1516 q1523 q75 (@HeckeWeil.Money.payRight 9679667200 _ _ q1441 q75 (@HeckeWeil.Money.payRight 9679667200 q1445 q1499 q1515 q75 q1492)))
     (@HeckeWeil.Money.payLeft 9679667200 q1523 _ _ q7 (@HeckeWeil.Money.payRight 9679667200 q1477 _ q1522 q7 (@HeckeWeil.Money.payLeft 9679667200 q1448 q1449 q1468 q7 q1432))) q1426 :); have q1527 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q1505 q1514) (HeckeWeil.Money.stepLL _ _ _ q1525 q1526) :); have q1532 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 9679667200 _) (HeckeWeil.Money.payLeft _ _ _ q1531 _ q1530) q1427 :);
     have q1544 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1535 q1543 q1428 :); have q1559 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 4895 6931 q1550 _ _ (HeckeWeil.Money.payLeft _ _ _ q1447 _ q1553)) q1558 q1429 :);
     have q1562 := (fun (q1430 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q1554 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1551 (HeckeWeil.Money.payLeft _ _ _ q1447 _ q1553) q1430 :);
     have q1560 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTL _ _ _ q1532 q1544) (HeckeWeil.Money.stepTT _ _ _ q1554 q1559) :); have q1561 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1467 q1496)
     (HeckeWeil.Money.stepLT _ _ _ q1527 q1560) :); (HeckeWeil.Money.crash _ q1561 :) :); (HeckeWeil.Money.refuteLt _ _ q1562 :)
   have q1564 := HeckeWeil.Money.DB.evenPos _ 76 (HeckeWeil.Money.Translate.yes _ _ q259 this)
   have q1565 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q398) q1564
   have q1566 := HeckeWeil.Money.DB.mulPP _ _ q1565 (HeckeWeil.Money.Translate.yes _ _ q250 qi2)
   have q1567 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 2 0 q400) q1566
   have q1568 := HeckeWeil.Money.LogConst.powBound 2 1 4096 6493 rfl
   have q1569 := HeckeWeil.Money.protectCut _ q1415 (HeckeWeil.Money.protectCut _ q1563) (@HeckeWeil.Money.Bridge.tangent _ q16 q652 (@HeckeWeil.Money.Bridge.right q16) 128 q378) (HeckeWeil.Money.DB.mulLogP _ _ q378) q378
     (HeckeWeil.Money.DB.mulLogP _ _ q1567) (HeckeWeil.Money.DB.mulLogP _ _ q1566) q337 (HeckeWeil.Money.DB.rpLog _ _ _ q229 q230) (@HeckeWeil.Money.DB.logPosLe _ q15
     (@exp_pos _) q377) q1568 HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower log_one (@log_exp _) q1118 (log_inv q398) (HeckeWeil.Money.DB.powLog q8 76) (HeckeWeil.Money.DB.powLog q8 2) (log_inv q9)
     (HeckeWeil.Money.DB.powLog q8 70) (HeckeWeil.Money.DB.powLog q6 100) HeckeWeil.Money.DB.onePos
   have q1570 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q248 (Nat.cast (OfNat.ofNat (nat_lit 800)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 800) (@HeckeWeil.Money.NormLemma.tr _ _ q24
     (@HeckeWeil.Money.NormLemma.co₂ _ q248 q8 _ _ q245 (@HeckeWeil.Money.NormLemma.qp_nat 799)) (@HeckeWeil.Money.NormLemma.rpnat q8 799))
   have q1571 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1570)
   have q1572 := HeckeWeil.Money.NormLemma.tr _ _ _ q1571 (HeckeWeil.Money.NormLemma.ti1' q27)
   have q1573 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 q2) q1572
   have q1574 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) q249
   have q1575 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 80)
   have q1576 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q248 (Nat.cast (OfNat.ofNat (nat_lit 80)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 80) (@HeckeWeil.Money.NormLemma.tr _ _ q31
     (@HeckeWeil.Money.NormLemma.co₂ _ q248 q8 _ _ q245 (@HeckeWeil.Money.NormLemma.qp_nat 79)) (@HeckeWeil.Money.NormLemma.rpnat q8 79))
   have q1577 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1576)
   have q1578 := HeckeWeil.Money.NormLemma.tr _ _ _ q1577 (HeckeWeil.Money.NormLemma.ti1' q34)
   have q1579 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 3) (HeckeWeil.Money.NormLemma.tr _ _ _ q1575 q1578)
   have q1580 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1579 q249
   have q1581 := HeckeWeil.Money.NormLemma.tiass (HeckeWeil.Money.NormLemma.qp 3 0) q34 q37
   have q1582 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1574 (HeckeWeil.Money.NormLemma.tr _ _ _ q1580 q1581)
   have q1583 := HeckeWeil.Money.NormLemma.rr (HeckeWeil.Money.NormLemma.qp 3 0)
   have q1584 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q37 _) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ _ q37) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q46 q1583
     (@HeckeWeil.Money.NormLemma.tiass q34 q37 q37)))
   have q1585 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1583 q1584
   have q1586 := HeckeWeil.Money.NormLemma.tr _ _ _ q1585 (@HeckeWeil.Money.NormLemma.tr _ _ q49 (@HeckeWeil.Money.NormLemma.tiass' _ _ q46) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q46 q46 (@HeckeWeil.Money.NormLemma.qp_mul 3 0 3 0 15 0 rfl)
     (@HeckeWeil.Money.NormLemma.rr q46)))
   have q1587 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q37 _) q1586
   have q1588 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q1573 (HeckeWeil.Money.NormLemma.tr _ _ _ q1582 q1587)
   have q1589 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 2) q249
   have q1590 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 76)
   have q1591 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q248 (Nat.cast (OfNat.ofNat (nat_lit 76)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 76) (@HeckeWeil.Money.NormLemma.tr _ _ q398
     (@HeckeWeil.Money.NormLemma.co₂ _ q248 q8 _ _ q245 (@HeckeWeil.Money.NormLemma.qp_nat 75)) (@HeckeWeil.Money.NormLemma.rpnat q8 75))
   have q1592 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1591)
   have q1593 := HeckeWeil.Money.NormLemma.tr _ _ _ q1592 (HeckeWeil.Money.NormLemma.ti1' q399)
   have q1594 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1589 (HeckeWeil.Money.NormLemma.tr _ _ _ q1590 q1593)
   have q1595 := HeckeWeil.Money.NormLemma.tr _ _ _ q1594 (@HeckeWeil.Money.NormLemma.tr _ _ q401 (@HeckeWeil.Money.NormLemma.tiass _ q37 q399) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q400 (@HeckeWeil.Money.NormLemma.rr _)
     (@HeckeWeil.Money.NormLemma.ticomm q37 q399)))
   have q1596 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q1588 q1595
   have q1597 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 100)
   have q1598 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q248 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 100) (@HeckeWeil.Money.NormLemma.tr _ _ q58
     (@HeckeWeil.Money.NormLemma.co₂ _ q248 q8 _ _ q245 (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.rpnat q8 99))
   have q1599 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1598)
   have q1600 := HeckeWeil.Money.NormLemma.tr _ _ _ q1599 (HeckeWeil.Money.NormLemma.ti1' q61)
   have q1601 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q1597 q1600) (HeckeWeil.Money.NormLemma.rr ((ρ p)⁻¹))
   have q1602 := HeckeWeil.Money.NormLemma.tr _ _ _ q1601 (HeckeWeil.Money.NormLemma.ticomm q61 ((ρ p)⁻¹))
   have q1603 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.Translate.rdiv _ _) q1602
   have q1604 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q1583 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q37 _) (@HeckeWeil.Money.NormLemma.tiass _ q37 q37)))
     (@HeckeWeil.Money.NormLemma.tr _ _ q69 (@HeckeWeil.Money.NormLemma.tiass' _ _ q43) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ q43 q43 (@HeckeWeil.Money.NormLemma.qp_mul 3 0 2 0 11 0 rfl) (@HeckeWeil.Money.NormLemma.rr q43)))
   have q1605 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q37 _) q1604
   have q1606 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q1574 q1589) q1605
   have q1607 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q1573 q1606
   have q1608 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q1603 q1607
   have q1609 := HeckeWeil.Money.NormLemma.tr _ _ _ q1608 (HeckeWeil.Money.NormLemma.ticomm q64 q70)
   have q1610 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q1596 q1609
   have q1611 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 70)
   have q1612 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q248 (Nat.cast (OfNat.ofNat (nat_lit 70)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 70) (@HeckeWeil.Money.NormLemma.tr _ _ q9
     (@HeckeWeil.Money.NormLemma.co₂ _ q248 q8 _ _ q245 (@HeckeWeil.Money.NormLemma.qp_nat 69)) (@HeckeWeil.Money.NormLemma.rpnat q8 69))
   have q1613 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q1612)
   have q1614 := HeckeWeil.Money.NormLemma.tr _ _ _ q1613 (HeckeWeil.Money.NormLemma.ti1' q21)
   have q1615 := HeckeWeil.Money.Translate.r_le q5 _ _ _ q1610 (HeckeWeil.Money.NormLemma.tr _ _ _ q1611 q1614)
   have q1621 := HeckeWeil.Money.payRight _ _ _ q329 _ (@HeckeWeil.Money.payRight 3 q78 _ q68 q73 (@HeckeWeil.Money.payLeft 3 q74 _ q77 q73 (@HeckeWeil.Money.payRight 3 _ _ _ q73 (HeckeWeil.Money.payLeaf 3 3 q73))))
   have q1622 := HeckeWeil.Money.payLeaf 13 3 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1623 := HeckeWeil.Money.payLeft _ _ _ q86 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q1622)
   let q1624 := q329 + q79
   have q1625 := HeckeWeil.Money.payLeft _ _ _ q1624 _ (HeckeWeil.Money.payLeft _ _ _ q385 _ q1623)
   let q1626 := HeckeWeil.Money.scale 16 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q18 + q86
   have q1627 := HeckeWeil.Money.payScale 3 1 (q387 + q1624) (q1626 + q385 + q1624) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q1625
   have q1628 := HeckeWeil.Money.payRight _ _ _ q1626 _ (@HeckeWeil.Money.payLeft 3 _ _ q41 q28 (@HeckeWeil.Money.payRight 3 q126 q30 q384 q28 (@HeckeWeil.Money.payRight 3 q121 q29 q26 q28 (HeckeWeil.Money.payLeaf 0 3 q28))))
   have q1629 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1627 (HeckeWeil.Money.payLeft _ _ _ q1624 _ q1628)
   let q1632 := HeckeWeil.Money.scale 2 q69
   let q1634 := HeckeWeil.Money.scale 2 q27
   let q1635 := HeckeWeil.Money.scale 0 q70
   have q1636 := HeckeWeil.Money.payLeft _ _ _ (q1632 + q1635) _ (HeckeWeil.Money.payLeaf 2 2 q27)
   have q1637 := HeckeWeil.Money.payRight _ _ _ q394 _ (@HeckeWeil.Money.payLeft 2 q1632 _ q1635 q69 (@HeckeWeil.Money.payLeaf 2 2 q69))
   have q1643 := fun (q1630 : q70 = q70) (q1631 : q1632 < q70) => have q1638 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ q1634 q70 (@HeckeWeil.Money.payRight 2 _ _ q1632 q70 (@HeckeWeil.Money.payLeaf 0 2 q70)))
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1636 q1637) (HeckeWeil.Money.weakenEq _ _ q1630) :); have q1639 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q69 q1637) (@HeckeWeil.Money.payRight 1 _ _ q394 q70
     (@HeckeWeil.Money.payRight 1 q1635 _ q1632 q70 (@HeckeWeil.Money.payLeaf 0 1 q70))) q1631 :); have q1642 := (fun (q1633 : q1634 < q70) => have q1640 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 1 2 _ _ q27
     (@HeckeWeil.Money.payLeft 2 q1634 q394 _ q27 (HeckeWeil.Money.payLeaf 2 2 q27))) (@HeckeWeil.Money.payRight 1 _ _ q1634 q70 (@HeckeWeil.Money.payRight 1 _ _ q1632 q70 (@HeckeWeil.Money.payLeaf 1 1 q70))) q1633 :);
     have q1641 := (HeckeWeil.Money.stepLT _ _ _ q1638 (HeckeWeil.Money.stepTT _ _ _ q1639 q1640) :); (HeckeWeil.Money.crash _ q1641 :) :); (HeckeWeil.Money.refuteLt _ _ q1642 :)
   let q1645 := log q69
   let q1646 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1645
   have q1651 := fun (q1644 : q1646 < q73) (q1647 : 0 < q70) => have q1650 := (fun (q1648 : q70 ≤ q1632) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q70 q73 (HeckeWeil.Money.Bridge.right q70) _ q1632 q1646
     (@HeckeWeil.Money.Bridge.dyadic _ q69 q1645 (@HeckeWeil.Money.Bridge.right q69) 1) q1647 q1648) q1644 :); (HeckeWeil.Money.refuteLe _ _ q1650 :)
   let q1683 := HeckeWeil.Money.scale 442 q13
   have q1684 := HeckeWeil.Money.payRight _ _ _ q1683 _ (HeckeWeil.Money.payLeaf 0 5400 q7)
   let q1685 := q506 + q544
   let q1686 := HeckeWeil.Money.scale 5400 q16
   let q1687 := q1686 + HeckeWeil.Money.scale 5 (log 1)
   let q1688 := HeckeWeil.Money.scale 18 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1687
   have q1689 := HeckeWeil.Money.payRight _ _ _ q1688 _ (HeckeWeil.Money.payLeft _ _ _ q1685 _ q1684)
   let q1690 := q33 + q36
   let q1691 := HeckeWeil.Money.scale 3 q44
   let q1692 := HeckeWeil.Money.scale 3 q38 + q1691
   let q1693 := q1690 + q1692
   let q1694 := HeckeWeil.Money.scale 3 q1136
   let q1695 := HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q1694
   let q1696 := q52 + q1695
   let q1697 := q1693 + q1696
   let q1698 := HeckeWeil.Money.scale 3 q1138
   let q1699 := HeckeWeil.Money.scale 3 q1140
   let q1700 := HeckeWeil.Money.scale 3 q1128
   let q1701 := q1699 + q1700
   let q1702 := q1698 + q1701
   let q1703 := HeckeWeil.Money.scale 3 q1645
   let q1704 := HeckeWeil.Money.scale 3 (log (HeckeWeil.Money.NormLemma.qp 2 0)) + q1703
   let q1705 := HeckeWeil.Money.scale 3 (log (HeckeWeil.Money.NormLemma.qp 11 0)) + q55
   let q1706 := q1704 + q1705
   let q1707 := HeckeWeil.Money.scale 3 q56 + q60 + q67
   let q1708 := HeckeWeil.Money.scale 5400 q75
   let q1709 := q1708 + HeckeWeil.Money.scale 3 (log (HeckeWeil.Money.NormLemma.qp 0 1))
   let q1710 := q74 + q1709
   let q1711 := q1707 + q1710
   let q1712 := q1702 + q1706 + q1711
   have q1713 := HeckeWeil.Money.payLeft _ _ _ q1712 _ (HeckeWeil.Money.payLeft _ _ _ q1697 _ q1689)
   let q1714 := q1683 + q82
   let q1715 := q1683 + HeckeWeil.Money.scale 5400 q7
   have q1716 := HeckeWeil.Money.payScale 54 100 (q1688 + (q1714 + q1685) + q1697 + q1712) (q1688 + (q1715 + q1685) + q1697 + q1712) q7 q1713
   have q1717 := HeckeWeil.Money.payRight _ _ _ q1688 _ (@HeckeWeil.Money.payLeft 54 q1714 _ q1685 q13 (@HeckeWeil.Money.payLeft 54 q1683 _ q82 q13 (@HeckeWeil.Money.payLeaf 442 54 q13)))
   have q1718 := HeckeWeil.Money.payLeft _ _ _ q1712 _ (HeckeWeil.Money.payLeft _ _ _ q1697 _ q1717)
   have q1720 := HeckeWeil.Money.payRight _ _ _ q1688 _ (@HeckeWeil.Money.payLeft 140 _ _ q1685 q13 (@HeckeWeil.Money.payLeft 140 _ _ q82 q13 (@HeckeWeil.Money.payLeaf 356 140 q13)))
   have q1721 := HeckeWeil.Money.payLeft _ _ _ q1712 _ (HeckeWeil.Money.payLeft _ _ _ q1697 _ q1720)
   let q1722 := HeckeWeil.Money.scale 356 q13 + q82
   have q1723 := HeckeWeil.Money.payScale 2 70 (q1688 + (q1722 + q1685) + q1697 + q1712) (q1688 + (HeckeWeil.Money.scale 496 q13 + q82 + q1685) + q1697 + q1712) q13 q1721
   have q1724 := HeckeWeil.Money.payRight _ _ _ q1688 _ (@HeckeWeil.Money.payRight 2 q1685 _ q1722 q10 (@HeckeWeil.Money.payLeft 2 q506 _ q544 q10 (@HeckeWeil.Money.payLeaf 2 2 q10)))
   have q1725 := HeckeWeil.Money.payLeft _ _ _ q1712 _ (HeckeWeil.Money.payLeft _ _ _ q1697 _ q1724)
   have q1727 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q10) _ (HeckeWeil.Money.payLeaf 3 2 q22)
   have q1728 := HeckeWeil.Money.payRight _ _ _ q1688 _ (HeckeWeil.Money.payRight _ _ _ q1722 _ q1727)
   have q1729 := HeckeWeil.Money.payLeft _ _ _ q1712 _ (HeckeWeil.Money.payLeft _ _ _ q1697 _ q1728)
   have q1730 := HeckeWeil.Money.payRight _ _ _ q1688 _ (@HeckeWeil.Money.payRight 2 _ _ q1722 q10 (@HeckeWeil.Money.payLeft 2 q506 _ q23 q10 (@HeckeWeil.Money.payLeaf 2 2 q10)))
   have q1731 := HeckeWeil.Money.payLeft _ _ _ q1712 _ (HeckeWeil.Money.payLeft _ _ _ q1697 _ q1730)
   have q1734 := HeckeWeil.Money.payLeft _ _ _ q1696 _ (@HeckeWeil.Money.payLeft 2 _ q1690 q1692 q32 (@HeckeWeil.Money.payLeft 2 q130 q33 q36 q32 (@HeckeWeil.Money.payLeaf 0 2 q32)))
   let q1735 := q506 + q23
   let q1736 := q1688 + (q1722 + q1735)
   have q1737 := HeckeWeil.Money.payLeft _ _ _ q1712 _ (HeckeWeil.Money.payRight _ _ _ q1736 _ q1734)
   have q1738 := HeckeWeil.Money.payRight _ _ _ q1688 _ (@HeckeWeil.Money.payLeft 160 q1722 _ q1735 q13 (@HeckeWeil.Money.payLeft 160 _ _ q82 q13 (@HeckeWeil.Money.payLeaf 356 160 q13)))
   let q1739 := q130 + q36 + q1692 + q1696
   have q1740 := HeckeWeil.Money.payLeft _ _ _ q1712 _ (HeckeWeil.Money.payLeft _ _ _ q1739 _ q1738)
   let q1741 := q1688 + (HeckeWeil.Money.scale 516 q13 + q82 + q1735)
   have q1742 := HeckeWeil.Money.payScale 2 80 (q1736 + q1739 + q1712) (q1741 + q1739 + q1712) q13 q1740
   have q1744 := HeckeWeil.Money.payLeft _ _ _ q1696 _ (@HeckeWeil.Money.payLeft 2 q1690 _ q1692 q35 (@HeckeWeil.Money.payRight 2 q36 q141 q33 q35 (@HeckeWeil.Money.payLeaf 2 2 q35)))
   have q1745 := HeckeWeil.Money.payLeft _ _ _ q1712 _ (HeckeWeil.Money.payRight _ _ _ q1741 _ q1744)
   have q1747 := HeckeWeil.Money.payRight _ _ _ q1688 _ (@HeckeWeil.Money.payLeft 2 _ _ q1735 q13 (@HeckeWeil.Money.payLeft 2 _ _ q82 q13 (@HeckeWeil.Money.payLeaf 514 2 q13)))
   let q1748 := q33 + q141
   let q1749 := q1748 + q1692 + q1696
   have q1750 := HeckeWeil.Money.payLeft _ _ _ q1712 _ (HeckeWeil.Money.payLeft _ _ _ q1749 _ q1747)
   let q1751 := q1688 + (HeckeWeil.Money.scale 514 q13 + q82 + q1735)
   have q1752 := HeckeWeil.Money.payScale 1 2 (q1751 + q1749 + q1712) (q1741 + q1749 + q1712) q13 q1750
   have q1753 := HeckeWeil.Money.payLeft _ _ _ q1696 _ (@HeckeWeil.Money.payRight 1 q1692 _ q1748 q38 (@HeckeWeil.Money.payLeft 1 _ q39 q1691 q38 (@HeckeWeil.Money.payLeaf 3 1 q38)))
   have q1754 := HeckeWeil.Money.payLeft _ _ _ q1712 _ (HeckeWeil.Money.payRight _ _ _ q1751 _ q1753)
   let q1756 := q1748 + (q39 + q1691)
   have q1757 := HeckeWeil.Money.payRight _ _ _ q1756 _ (@HeckeWeil.Money.payRight 3 _ q1695 q52 q1136 (@HeckeWeil.Money.payRight 3 _ q1694 _ q1136 (@HeckeWeil.Money.payLeaf 0 3 q1136)))
   have q1758 := HeckeWeil.Money.payLeft _ _ _ q1712 _ (HeckeWeil.Money.payRight _ _ _ q1751 _ q1757)
   have q1759 := HeckeWeil.Money.payRight _ _ _ q1688 _ (@HeckeWeil.Money.payLeft 228 _ _ q1735 q13 (@HeckeWeil.Money.payLeft 228 _ _ q82 q13 (@HeckeWeil.Money.payLeaf 514 228 q13)))
   let q1760 := q1756 + (q52 + (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + HeckeWeil.Money.scale 0 q1136))
   have q1761 := HeckeWeil.Money.payLeft _ _ _ q1712 _ (HeckeWeil.Money.payLeft _ _ _ q1760 _ q1759)
   let q1762 := q1688 + (HeckeWeil.Money.scale 742 q13 + q82 + q1735)
   have q1763 := HeckeWeil.Money.payScale 3 76 (q1751 + q1760 + q1712) (q1762 + q1760 + q1712) q13 q1761
   have q1766 := HeckeWeil.Money.payLeft _ _ _ q1706 _ (@HeckeWeil.Money.payLeft 3 q1698 _ q1701 q1138 (@HeckeWeil.Money.payLeaf 3 3 q1138))
   let q1767 := q1756 + q1696
   let q1768 := q1762 + q1767
   have q1769 := HeckeWeil.Money.payRight _ _ _ q1768 _ (HeckeWeil.Money.payLeft _ _ _ q1711 _ q1766)
   let q1771 := HeckeWeil.Money.scale 6 q1138 + q1701
   have q1772 := HeckeWeil.Money.payRight _ _ _ q1771 _ (@HeckeWeil.Money.payRight 3 _ q1705 q1704 q54 (@HeckeWeil.Money.payRight 3 q154 q55 _ q54 (HeckeWeil.Money.payLeaf 0 3 q54)))
   have q1773 := HeckeWeil.Money.payRight _ _ _ q1768 _ (HeckeWeil.Money.payLeft _ _ _ q1711 _ q1772)
   let q1774 := HeckeWeil.Money.scale 3 (log (HeckeWeil.Money.NormLemma.qp 11 0)) + q154
   let q1775 := q1771 + (q1704 + q1774)
   have q1776 := HeckeWeil.Money.payRight _ _ _ q1775 _ (@HeckeWeil.Money.payLeft 3 _ q1707 q1710 q56 (@HeckeWeil.Money.payLeft 3 _ _ q67 q56 (@HeckeWeil.Money.payLeft 3 q162 _ q60 q56 (HeckeWeil.Money.payLeaf 0 3 q56))))
   have q1777 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1768 _ q1776)
   have q1779 := HeckeWeil.Money.payRight _ _ _ q1688 _ (@HeckeWeil.Money.payLeft 300 q1714 _ q1735 q13 (@HeckeWeil.Money.payLeft 300 q1683 _ q82 q13 (@HeckeWeil.Money.payLeaf 442 300 q13)))
   let q1780 := q162 + q60
   let q1781 := q1780 + q67
   let q1782 := q1775 + (q1781 + q1710)
   have q1783 := HeckeWeil.Money.payLeft _ _ _ q1782 _ (HeckeWeil.Money.payLeft _ _ _ q1767 _ q1779)
   let q1784 := q1714 + q1735
   let q1785 := q1688 + q1784 + q1767
   have q1786 := HeckeWeil.Money.payScale 3 100 (q1785 + q1782) (q1768 + q1782) q13 q1783
   have q1787 := HeckeWeil.Money.payRight _ _ _ q1775 _ (@HeckeWeil.Money.payLeft 3 q1781 _ q1710 q59 (@HeckeWeil.Money.payLeft 3 q1780 _ q67 q59 (@HeckeWeil.Money.payRight 3 q60 q171 q162 q59 (HeckeWeil.Money.payLeaf 3 3 q59))))
   have q1789 := HeckeWeil.Money.payLeft _ _ _ q66 _ (HeckeWeil.Money.payLeaf 0 3 q62)
   have q1790 := HeckeWeil.Money.payRight _ _ _ (q162 + q171) _ q1789
   have q1791 := HeckeWeil.Money.payRight _ _ _ q1775 _ (HeckeWeil.Money.payLeft _ _ _ q1710 _ q1790)
   have q1792 := HeckeWeil.Money.payRight _ _ _ q1775 _ (@HeckeWeil.Money.payLeft 3 _ _ q1710 q59 (@HeckeWeil.Money.payLeft 3 q1780 _ q175 q59 (@HeckeWeil.Money.payRight 3 q60 q171 q162 q59 (HeckeWeil.Money.payLeaf 3 3 q59))))
   have q1793 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1785 _ q1792)
   have q1796 := HeckeWeil.Money.payLeft _ _ _ q1767 _ (@HeckeWeil.Money.payLeft 5 q1688 _ q1784 _ (@HeckeWeil.Money.payRight 5 q1687 _ _ _ (@HeckeWeil.Money.payRight 5 _ _ q1686 _ (HeckeWeil.Money.payLeaf 5 5 (log 1)))))
   let q1797 := q1780 + q175
   let q1798 := q1775 + (q1797 + q1710)
   have q1800 := HeckeWeil.Money.payRight _ _ _ q1686 _ (HeckeWeil.Money.payLeaf 7 3 (log 1))
   have q1801 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 21 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1800
   have q1802 := HeckeWeil.Money.payLeft _ _ _ q1767 _ (HeckeWeil.Money.payLeft _ _ _ q1784 _ q1801)
   have q1803 := HeckeWeil.Money.payLeaf 18 3 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1804 := HeckeWeil.Money.payLeft _ _ _ (q1686 + HeckeWeil.Money.scale 10 (log 1)) _ q1803
   have q1805 := HeckeWeil.Money.payLeft _ _ _ q1767 _ (HeckeWeil.Money.payLeft _ _ _ q1784 _ q1804)
   have q1806 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1798 _ q1805)
   have q1807 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1798 _ q1802) q1806
   have q1808 := HeckeWeil.Money.payRight _ _ _ q1797 _ (@HeckeWeil.Money.payRight 3 q1709 _ q74 _ (@HeckeWeil.Money.payRight 3 _ _ q1708 _ (@HeckeWeil.Money.payLeaf 3 3 _)))
   let q1809 := q1686 + HeckeWeil.Money.scale 7 (log 1)
   let q1810 := HeckeWeil.Money.scale 21 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1809 + q1784 + q1767
   have q1811 := HeckeWeil.Money.payRight _ _ _ q1810 _ (HeckeWeil.Money.payRight _ _ _ q1775 _ q1808)
   have q1813 := HeckeWeil.Money.payRight _ _ _ q1771 _ (@HeckeWeil.Money.payRight 3 _ q1774 q1704 _ (@HeckeWeil.Money.payLeft 3 _ _ q154 _ (@HeckeWeil.Money.payLeaf 0 3 _)))
   let q1814 := q1797 + (q74 + (q1708 + HeckeWeil.Money.scale 6 (log (HeckeWeil.Money.NormLemma.qp 0 1))))
   have q1815 := HeckeWeil.Money.payRight _ _ _ q1810 _ (HeckeWeil.Money.payLeft _ _ _ q1814 _ q1813)
   have q1816 := HeckeWeil.Money.payLeaf 21 6 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1817 := HeckeWeil.Money.payLeft _ _ _ q1784 _ (HeckeWeil.Money.payLeft _ _ _ q1809 _ q1816)
   let q1818 := HeckeWeil.Money.scale 0 (log (HeckeWeil.Money.NormLemma.qp 11 0)) + q154
   let q1819 := q1771 + (q1704 + q1818) + q1814
   have q1820 := HeckeWeil.Money.payLeft _ _ _ q1819 _ (HeckeWeil.Money.payLeft _ _ _ q1767 _ q1817)
   let q1821 := HeckeWeil.Money.scale 27 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1809 + q1784 + q1767
   have q1822 := HeckeWeil.Money.payScale 3 2 (q1810 + q1819) (q1821 + q1819) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q1820
   have q1823 := HeckeWeil.Money.payRight _ _ _ q1771 _ (@HeckeWeil.Money.payLeft 3 q1704 _ q1818 _ (@HeckeWeil.Money.payLeft 3 _ _ q1703 _ (@HeckeWeil.Money.payLeaf 3 3 _)))
   have q1824 := HeckeWeil.Money.payRight _ _ _ q1821 _ (HeckeWeil.Money.payLeft _ _ _ q1814 _ q1823)
   have q1826 := HeckeWeil.Money.payLeaf 19 8 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q1827 := HeckeWeil.Money.payLeft _ _ _ q1784 _ (HeckeWeil.Money.payLeft _ _ _ q1687 _ q1826)
   let q1828 := q1771 + (HeckeWeil.Money.scale 6 (log (HeckeWeil.Money.NormLemma.qp 2 0)) + q1703 + q1818)
   let q1829 := q1828 + q1814
   have q1830 := HeckeWeil.Money.payLeft _ _ _ q1829 _ (HeckeWeil.Money.payLeft _ _ _ q1767 _ q1827)
   let q1831 := HeckeWeil.Money.scale 19 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1687
   let q1832 := q1831 + q1784
   have q1833 := HeckeWeil.Money.payScale 2 4 (q1832 + q1767 + q1829) (HeckeWeil.Money.scale 27 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1687 + q1784 + q1767 + q1829) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q1830
   have q1834 := HeckeWeil.Money.payRight _ _ _ q1686 _ (HeckeWeil.Money.payLeaf 5 2 (log 1))
   have q1835 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1834
   have q1836 := HeckeWeil.Money.payLeft _ _ _ q1767 _ (HeckeWeil.Money.payLeft _ _ _ q1784 _ q1835)
   have q1837 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1833 (HeckeWeil.Money.payLeft _ _ _ q1829 _ q1836)
   have q1838 := HeckeWeil.Money.payRight _ _ _ q1832 _ (@HeckeWeil.Money.payRight 2 q1696 _ q1756 _ (@HeckeWeil.Money.payRight 2 q1695 _ q52 _ (@HeckeWeil.Money.payLeft 2 _ _ q1694 _ q212)))
   have q1842 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 5 (log 1)) _ (HeckeWeil.Money.payLeaf 0 5400 q16)
   have q1843 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 19 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q1842
   let q1844 := HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 15 0)) + q1694
   let q1845 := q52 + q1844
   let q1846 := q1756 + q1845
   have q1847 := HeckeWeil.Money.payLeft _ _ _ q1846 _ (HeckeWeil.Money.payLeft _ _ _ q1784 _ q1843)
   have q1848 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 6 (log (HeckeWeil.Money.NormLemma.qp 0 1))) _ (HeckeWeil.Money.payLeaf 5400 5400 q75)
   have q1849 := HeckeWeil.Money.payRight _ _ _ q1797 _ (HeckeWeil.Money.payRight _ _ _ q74 _ q1848)
   let q1850 := HeckeWeil.Money.scale 19 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q225
   let q1851 := q1850 + q1784
   have q1852 := HeckeWeil.Money.payRight _ _ _ (q1851 + q1846) _ (HeckeWeil.Money.payRight _ _ _ q1828 _ q1849)
   have q1854 := HeckeWeil.Money.payLeft _ _ _ q1845 _ (@HeckeWeil.Money.payRight 1 _ _ q1748 q44 (@HeckeWeil.Money.payRight 1 q45 q1691 q39 q44 (@HeckeWeil.Money.payLeaf 2 1 q44)))
   let q1855 := HeckeWeil.Money.scale 10800 q75
   let q1856 := q1855 + HeckeWeil.Money.scale 6 (log (HeckeWeil.Money.NormLemma.qp 0 1))
   let q1857 := q74 + q1856
   let q1858 := q1797 + q1857
   let q1859 := q1828 + q1858
   have q1860 := HeckeWeil.Money.payLeft _ _ _ q1859 _ (HeckeWeil.Money.payRight _ _ _ q1851 _ q1854)
   have q1861 := HeckeWeil.Money.payLeft _ _ _ q1845 _ (@HeckeWeil.Money.payRight 1 _ _ q1748 q38 (@HeckeWeil.Money.payLeft 1 q39 _ q45 q38 (@HeckeWeil.Money.payLeaf 4 1 q38)))
   have q1862 := HeckeWeil.Money.payLeft _ _ _ q1859 _ (HeckeWeil.Money.payRight _ _ _ q1851 _ q1861)
   have q1863 := HeckeWeil.Money.payLeft _ _ _ q1845 _ (@HeckeWeil.Money.payRight 1 _ _ q1748 q38 (@HeckeWeil.Money.payLeft 1 _ _ q45 q38 (@HeckeWeil.Money.payLeaf 5 1 q38)))
   have q1864 := HeckeWeil.Money.payLeft _ _ _ q1859 _ (HeckeWeil.Money.payRight _ _ _ q1851 _ q1863)
   have q1866 := HeckeWeil.Money.payRight _ _ _ q33 _ (HeckeWeil.Money.payLeaf 2 2 q35)
   let q1867 := HeckeWeil.Money.scale 6 q38
   let q1868 := q1867 + q812
   have q1869 := HeckeWeil.Money.payLeft _ _ _ q1845 _ (HeckeWeil.Money.payLeft _ _ _ q1868 _ q1866)
   have q1870 := HeckeWeil.Money.payLeft _ _ _ q1859 _ (HeckeWeil.Money.payRight _ _ _ q1851 _ q1869)
   have q1871 := HeckeWeil.Money.payLeft _ _ _ q1845 _ (@HeckeWeil.Money.payRight 2 q1868 _ q1748 q44 (@HeckeWeil.Money.payRight 2 q812 q45 q1867 q44 (@HeckeWeil.Money.payLeaf 0 2 q44)))
   have q1872 := HeckeWeil.Money.payLeft _ _ _ q1859 _ (HeckeWeil.Money.payRight _ _ _ q1851 _ q1871)
   have q1873 := HeckeWeil.Money.payLeft _ _ _ q1844 _ (@HeckeWeil.Money.payLeft 2 q48 _ q51 q47 (@HeckeWeil.Money.payLeaf 2 2 q47))
   let q1874 := q1690 + q1868
   have q1875 := HeckeWeil.Money.payRight _ _ _ q1851 _ (HeckeWeil.Money.payRight _ _ _ q1874 _ q1873)
   have q1877 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6 (log (HeckeWeil.Money.NormLemma.qp 2 0))) _ (HeckeWeil.Money.payLeaf 0 3 q1645)
   have q1878 := HeckeWeil.Money.payRight _ _ _ q1771 _ (HeckeWeil.Money.payLeft _ _ _ q1818 _ q1877)
   let q1879 := q265 + q1844
   let q1880 := q1851 + (q1874 + q1879)
   have q1881 := HeckeWeil.Money.payRight _ _ _ q1880 _ (HeckeWeil.Money.payLeft _ _ _ q1858 _ q1878)
   have q1882 := HeckeWeil.Money.payLeaf 0 3 (log (HeckeWeil.Money.NormLemma.qp 11 0))
   let q1883 := HeckeWeil.Money.scale 0 q1645
   let q1884 := HeckeWeil.Money.scale 6 (log (HeckeWeil.Money.NormLemma.qp 2 0)) + q1883
   have q1885 := HeckeWeil.Money.payRight _ _ _ q1884 _ (HeckeWeil.Money.payLeft _ _ _ q154 _ q1882)
   have q1886 := HeckeWeil.Money.payLeft _ _ _ q1858 _ (HeckeWeil.Money.payRight _ _ _ q1771 _ q1885)
   have q1887 := HeckeWeil.Money.payLeft _ _ _ q1879 _ (@HeckeWeil.Money.payRight 3 q1868 _ q1690 q44 (@HeckeWeil.Money.payRight 3 q812 q1691 q1867 q44 (@HeckeWeil.Money.payLeaf 0 3 q44)))
   let q1888 := q1771 + (q1884 + q1774)
   have q1889 := HeckeWeil.Money.payLeft _ _ _ (q1888 + q1858) _ (HeckeWeil.Money.payRight _ _ _ q1851 _ q1887)
   have q1890 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1880 _ q1886) q1889
   have q1893 := HeckeWeil.Money.payRight _ _ _ q1888 _ (@HeckeWeil.Money.payLeft 3 _ q1797 q1857 q65 (@HeckeWeil.Money.payRight 3 q269 q175 q1780 q65 (@HeckeWeil.Money.payRight 3 q268 q66 q174 q65 (HeckeWeil.Money.payLeaf 0 3 q65))))
   let q1894 := q1851 + (q1690 + (q1867 + q1691) + q1879)
   have q1895 := HeckeWeil.Money.payLeft _ _ _ (q1780 + q269 + q1857) _ (@HeckeWeil.Money.payRight 3 _ _ q1771 q54 (@HeckeWeil.Money.payRight 3 q1774 q1705 q1884 q54 (@HeckeWeil.Money.payRight 3 q154 q55 _ q54
     (HeckeWeil.Money.payLeaf 0 3 q54))))
   let q1896 := q1884 + q1705
   let q1897 := q1771 + q1896
   have q1898 := HeckeWeil.Money.payRight _ _ _ q1897 _ (@HeckeWeil.Money.payLeft 3 _ _ q1857 q62 (@HeckeWeil.Money.payRight 3 q269 q281 q1780 q62 (@HeckeWeil.Money.payLeft 3 q174 q63 q268 q62 (HeckeWeil.Money.payLeaf 0 3 q62))))
   have q1899 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1894 _ q1895) (HeckeWeil.Money.payRight _ _ _ q1894 _ q1898)
   have q1901 := HeckeWeil.Money.payLeft _ _ _ q1896 _ (@HeckeWeil.Money.payLeft 3 q1698 _ q1701 q1138 (@HeckeWeil.Money.payLeaf 3 3 q1138))
   let q1902 := q1780 + q281
   let q1903 := q1902 + q1857
   let q1904 := q1851 + (q1693 + q1879)
   have q1905 := HeckeWeil.Money.payRight _ _ _ q1904 _ (HeckeWeil.Money.payLeft _ _ _ q1903 _ q1901)
   have q1906 := HeckeWeil.Money.payLeft _ _ _ q1879 _ (@HeckeWeil.Money.payRight 3 q1692 _ q1690 q38 (@HeckeWeil.Money.payLeft 3 _ q1867 q1691 q38 (@HeckeWeil.Money.payLeaf 3 3 q38)))
   have q1907 := HeckeWeil.Money.payLeft _ _ _ (q1897 + q1903) _ (HeckeWeil.Money.payRight _ _ _ q1851 _ q1906)
   have q1908 := HeckeWeil.Money.payLeft _ _ _ q1896 _ (@HeckeWeil.Money.payRight 3 q1701 _ q1698 q1140 (@HeckeWeil.Money.payLeft 3 q1699 _ q1700 q1140 (@HeckeWeil.Money.payLeaf 3 3 q1140)))
   have q1909 := HeckeWeil.Money.payRight _ _ _ q1904 _ (HeckeWeil.Money.payLeft _ _ _ q1903 _ q1908)
   have q1911 := HeckeWeil.Money.payRight _ _ _ q52 _ (HeckeWeil.Money.payLeft _ _ _ q1694 _ q212)
   have q1912 := HeckeWeil.Money.payRight _ _ _ q1851 _ (HeckeWeil.Money.payRight _ _ _ q1693 _ q1911)
   let q1913 := q1698 + (HeckeWeil.Money.scale 6 q1140 + q1700) + q1896
   let q1914 := q1913 + q1903
   have q1915 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q1914 _ q1912) (@HeckeWeil.Money.payLeft 2 _ q1904 q1914 q47 (@HeckeWeil.Money.payRight 2 _ _ q1851 q47
     (@HeckeWeil.Money.payRight 2 q1845 q1879 q1693 q47 q1873)))
   have q1916 := HeckeWeil.Money.payLeft _ _ _ q1695 _ (@HeckeWeil.Money.payRight 2 q51 _ q48 q50 (@HeckeWeil.Money.payLeaf 2 2 q50))
   have q1917 := HeckeWeil.Money.payRight _ _ _ q1851 _ (HeckeWeil.Money.payRight _ _ _ q1693 _ q1916)
   have q1919 := HeckeWeil.Money.payRight _ _ _ q1902 _ (@HeckeWeil.Money.payLeft 3 _ q74 q1856 q72 (@HeckeWeil.Money.payLeft 3 q300 _ _ q72 (@HeckeWeil.Money.payLeaf 0 3 q72)))
   let q1920 := q1693 + (q296 + q1695)
   let q1921 := q1851 + q1920
   have q1922 := HeckeWeil.Money.payRight _ _ _ q1921 _ (HeckeWeil.Money.payRight _ _ _ q1913 _ q1919)
   have q1923 := HeckeWeil.Money.payRight _ _ _ q1921 _ (@HeckeWeil.Money.payRight 3 _ _ q1913 q73 (@HeckeWeil.Money.payRight 3 _ _ q1902 q73 (@HeckeWeil.Money.payLeft 3 _ q305 q1856 q73 q301)))
   let q1924 := q305 + q1856
   have q1925 := HeckeWeil.Money.payLeft _ _ _ q1924 _ (HeckeWeil.Money.payRight _ _ _ q1780 _ q304)
   have q1926 := HeckeWeil.Money.payRight _ _ _ q1921 _ (HeckeWeil.Money.payRight _ _ _ q1913 _ q1925)
   have q1929 := HeckeWeil.Money.payRight _ _ _ q1702 _ (@HeckeWeil.Money.payLeft 3 _ q1884 q1705 _ (@HeckeWeil.Money.payLeft 3 _ _ q1883 _ (@HeckeWeil.Money.payLeaf 3 3 _)))
   let q1930 := q1781 + q1924
   have q1931 := HeckeWeil.Money.payRight _ _ _ q1921 _ (HeckeWeil.Money.payLeft _ _ _ q1930 _ q1929)
   have q1932 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1931 (@HeckeWeil.Money.payRight 3 _ _ q1921 q1140 (@HeckeWeil.Money.payLeft 3 _ q1913 q1930 q1140 q1908))
   let q1933 := HeckeWeil.Money.scale 3 (log (HeckeWeil.Money.NormLemma.qp 2 0)) + q1883 + q1705
   have q1934 := HeckeWeil.Money.payLeft _ _ _ q1933 _ (@HeckeWeil.Money.payRight 3 q1701 _ q1698 q1128 (@HeckeWeil.Money.payRight 3 q1700 _ q1699 q1128 (@HeckeWeil.Money.payLeaf 3 3 q1128)))
   have q1935 := HeckeWeil.Money.payRight _ _ _ q1921 _ (HeckeWeil.Money.payLeft _ _ _ q1930 _ q1934)
   have q1937 := HeckeWeil.Money.payRight _ _ _ q1781 _ (@HeckeWeil.Money.payRight 3 _ q1856 q305 _ (@HeckeWeil.Money.payRight 3 _ _ q1855 _ (@HeckeWeil.Money.payLeaf 3 3 _)))
   let q1938 := q1698 + (q1699 + HeckeWeil.Money.scale 6 q1128) + q1933
   have q1939 := HeckeWeil.Money.payRight _ _ _ q1921 _ (HeckeWeil.Money.payRight _ _ _ q1938 _ q1937)
   have q1940 := HeckeWeil.Money.payLeft _ _ _ (q305 + (q1855 + HeckeWeil.Money.scale 3 (log (HeckeWeil.Money.NormLemma.qp 0 1)))) _ (@HeckeWeil.Money.payLeft 3 q1780 _ q67 q56 (@HeckeWeil.Money.payLeft 3 q162 _ q60 q56
     (HeckeWeil.Money.payLeaf 0 3 q56)))
   have q1941 := HeckeWeil.Money.payRight _ _ _ q1921 _ (HeckeWeil.Money.payRight _ _ _ q1938 _ q1940)
   have q1943 := HeckeWeil.Money.payRight _ _ _ q1938 _ (@HeckeWeil.Money.payRight 5400 _ _ q1707 q75 (@HeckeWeil.Money.payRight 5400 q1709 _ q305 q75 (@HeckeWeil.Money.payLeft 5400 q1708 q1855 _ q75
     (HeckeWeil.Money.payLeaf 5400 5400 q75))))
   let q1944 := q1707 + (q305 + q1709)
   let q1945 := q1938 + q1944
   have q1946 := HeckeWeil.Money.payLeft _ _ _ q1945 _ (@HeckeWeil.Money.payLeft 5400 q1851 _ q1920 q7 (@HeckeWeil.Money.payRight 5400 q1784 _ q1850 q7 (@HeckeWeil.Money.payLeft 5400 q1714 q1715 q1735 q7 q1684)))
   let q1948 := q1715 + q1735
   have q1949 := HeckeWeil.Money.payZero 5400 (q1850 + q1948 + q1920 + q1945)
   have q1950 := HeckeWeil.Money.payLeft _ _ _ q1945 _ (@HeckeWeil.Money.payLeft 5400 _ _ q1920 q16 (@HeckeWeil.Money.payLeft 5400 q1850 q1831 q1948 q16 q1843))
   have q1953 := HeckeWeil.Money.payLeft _ _ _ q1920 _ (@HeckeWeil.Money.payLeft 6 _ q1831 q1948 _ (@HeckeWeil.Money.payLeft 6 _ _ q1687 _ (@HeckeWeil.Money.payLeaf 13 6 _)))
   let q1954 := q1702 + q1933
   let q1955 := q1954 + q1944
   let q1956 := HeckeWeil.Money.scale 13 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1687
   let q1957 := q1831 + q1948 + q1920
   have q1958 := HeckeWeil.Money.payScale 3 2 (q1956 + q1948 + q1920 + q1955) (q1957 + q1955) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1955 _ q1953)
   have q1959 := HeckeWeil.Money.payRight _ _ _ q1957 _ (HeckeWeil.Money.payLeft _ _ _ q1944 _ q1934)
   have q1960 := HeckeWeil.Money.payRight _ _ _ q1956 _ (@HeckeWeil.Money.payRight 3 q1735 _ q1715 q22 (@HeckeWeil.Money.payRight 3 q23 _ q506 q22 (@HeckeWeil.Money.payLeaf 3 3 q22)))
   have q1961 := HeckeWeil.Money.payLeft _ _ _ q1955 _ (HeckeWeil.Money.payLeft _ _ _ q1920 _ q1960)
   have q1963 := HeckeWeil.Money.payRight _ _ _ q1707 _ (@HeckeWeil.Money.payLeft 3 q305 _ q1709 q72 (@HeckeWeil.Money.payLeft 3 q300 _ _ q72 (@HeckeWeil.Money.payLeaf 0 3 q72)))
   have q1964 := HeckeWeil.Money.payRight _ _ _ q1957 _ (HeckeWeil.Money.payRight _ _ _ q1954 _ q1963)
   have q1966 := HeckeWeil.Money.payRight _ _ _ q1954 _ (@HeckeWeil.Money.payRight 3 q1710 _ q1707 q73 (@HeckeWeil.Money.payLeft 3 q74 _ q1709 q73 (@HeckeWeil.Money.payRight 3 _ _ _ q73 (HeckeWeil.Money.payLeaf 3 3 q73))))
   have q1967 := HeckeWeil.Money.payLeft _ _ _ q1920 _ (@HeckeWeil.Money.payLeft 3 q1831 _ q1948 _ (@HeckeWeil.Money.payLeft 3 _ _ q1687 _ (@HeckeWeil.Money.payLeaf 19 3 _)))
   let q1968 := q1954 + q1711
   let q1969 := HeckeWeil.Money.scale 22 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q1687 + q1948
   let q1970 := q1969 + q1920
   have q1971 := HeckeWeil.Money.payScale 3 1 (q1957 + q1968) (q1970 + q1968) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1968 _ q1967)
   have q1972 := HeckeWeil.Money.payRight _ _ _ q1702 _ (@HeckeWeil.Money.payLeft 3 _ q1704 q1705 q1645 (@HeckeWeil.Money.payRight 3 q1883 q1703 _ q1645 (HeckeWeil.Money.payLeaf 0 3 q1645)))
   have q1973 := HeckeWeil.Money.payRight _ _ _ q1970 _ (HeckeWeil.Money.payLeft _ _ _ q1711 _ q1972)
   have q1975 := HeckeWeil.Money.payLeft _ _ _ q1697 _ (@HeckeWeil.Money.payLeft 4 q1688 _ q1948 _ (@HeckeWeil.Money.payLeft 4 _ _ q1687 _ (@HeckeWeil.Money.payLeaf 18 4 _)))
   have q1976 := HeckeWeil.Money.payScale 2 2 (q1688 + q1948 + q1697 + q1712) (q1969 + q1697 + q1712) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q1712 _ q1975)
   have q1977 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1976 (@HeckeWeil.Money.payLeft 2 _ q1970 q1712 q50 (@HeckeWeil.Money.payRight 2 q1697 q1920 q1969 q50 (HeckeWeil.Money.payRight _ _ _ q1693 _ q1916)))
   have q1978 := HeckeWeil.Money.payLeft _ _ _ q1697 _ (@HeckeWeil.Money.payRight 2 q1948 _ q1688 q22 (@HeckeWeil.Money.payRight 2 q1735 q1685 q1715 q22 (@HeckeWeil.Money.payRight 2 q23 q544 q506 q22 (HeckeWeil.Money.payLeaf 3 2 q22))))
   have q1984 := fun (q1652 : q22 ≤ HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q72) (q1653 : q479 ≤ q22) (q1654 : q1129 < q22) (q1655 : 0 < q16) (q1656 : q1128 = q1142) (q1657 : q72 = q73 + q65) (q1658 : q50 = q482)
     (q1659 : q1140 = q1141) (q1660 : q65 = q54 + q62) (q1661 : q1645 = log (HeckeWeil.Money.NormLemma.qp 11 0) + q44) (q1662 : q47 = q484) (q1663 : q44 = q486) (q1664 : q75 ≤ q7) (q1665 : q75 = q16) (q1666 : log
     (HeckeWeil.Money.NormLemma.qp 0 1) < q56) (q1667 : log (HeckeWeil.Money.NormLemma.qp 15 0) = HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q1668 : log
     (HeckeWeil.Money.NormLemma.qp 11 0) = HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log (HeckeWeil.Money.NormLemma.qp 2 0)) (q1669 : log (HeckeWeil.Money.NormLemma.qp 0 1) = log 1 + -log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (q1670 : log 1 = 0) (q1671 : q62 = -q59) (q1672 : q59 = HeckeWeil.Money.scale 100 q13) (q1673 : q54 = -q56) (q1674 : q1138 = q1139) (q1675 : q1136 = q1137) (q1676 : q38 = q492) (q1677 : q35 = q494)
     (q1678 : q32 = q496) (q1679 : q22 = q500) (q1680 : q10 = q502) (q1681 : q13 = q504) => have q1719 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1716 q1718 (HeckeWeil.Money.flipEq _ _ q1681) :);
     have q1726 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1723 q1725 (HeckeWeil.Money.flipEq _ _ q1680) :); have q1732 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1729 (HeckeWeil.Money.payNeg _ _ _ _ q1731) (HeckeWeil.Money.weakenEq _ _ q1679) :);
     have q1733 := (HeckeWeil.Money.stepLL _ _ _ q1719 (HeckeWeil.Money.stepLL _ _ _ q1726 q1732) :); have q1743 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1737 q1742 (HeckeWeil.Money.weakenEq _ _ q1678) :);
     have q1746 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 2 _ _ q32 (@HeckeWeil.Money.payLeft 2 _ _ q1712 q32 (@HeckeWeil.Money.payRight 2 q1739 q1697 q1741 q32 q1734))) q1745 (HeckeWeil.Money.flipEq _ _ q1677) :);
     have q1755 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1752 q1754 (HeckeWeil.Money.flipEq _ _ q1676) :); have q1764 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1758 q1763 (HeckeWeil.Money.weakenEq _ _ q1675) :);
     have q1765 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1743 q1746) (HeckeWeil.Money.stepLL _ _ _ q1755 q1764) :); have q1770 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payNeg 3 _ _ q1136
     (@HeckeWeil.Money.payLeft 3 _ _ q1712 q1136 (@HeckeWeil.Money.payRight 3 q1760 _ q1762 q1136 q1757))) q1769 (HeckeWeil.Money.flipEq _ _ q1674) :); have q1778 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1773 q1777
     (HeckeWeil.Money.weakenEq _ _ q1673) :); have q1788 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1786 (HeckeWeil.Money.payRight _ _ _ q1785 _ q1787) (HeckeWeil.Money.flipEq _ _ q1672) :); have q1794 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q1785 _ q1791) q1793 (@HeckeWeil.Money.weakenEq q62 _ q1671) :); have q1795 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1770 q1778) (HeckeWeil.Money.stepLL _ _ _ q1788 q1794) :);
     have q1799 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 5 _) (HeckeWeil.Money.payLeft _ _ _ q1798 _ q1796) (HeckeWeil.Money.flipEq _ _ q1670) :); have q1812 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1807 q1811
     (@HeckeWeil.Money.flipEq _ _ q1669) :); have q1825 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1815 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1822 q1824) (@HeckeWeil.Money.weakenEq _ _ q1668) :);
     have q1839 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1837 (HeckeWeil.Money.payLeft _ _ _ q1829 _ q1838) (@HeckeWeil.Money.flipEq _ _ q1667) :); have q1840 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1799 q1812)
     (HeckeWeil.Money.stepLL _ _ _ q1825 q1839) :); have q1841 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1733 q1765) (HeckeWeil.Money.stepLL _ _ _ q1795 q1840) :); have q1853 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q1829 _ q1847) q1852 (HeckeWeil.Money.flipEq _ _ q1665) :); have q1865 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1860 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1862 q1864)
     (HeckeWeil.Money.weakenEq _ _ q1663) :); have q1876 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1870 q1872) (HeckeWeil.Money.payLeft _ _ _ q1859 _ q1875) (HeckeWeil.Money.flipEq _ _ q1662) :);
     have q1891 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1881 q1890 (@HeckeWeil.Money.weakenEq q1645 _ q1661) :); have q1892 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1853 q1865)
     (HeckeWeil.Money.stepLL _ _ _ q1876 q1891) :); have q1900 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1894 _ q1893) q1899 (@HeckeWeil.Money.weakenEq q65 _ q1660) :);
     have q1910 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1905 q1907) q1909 (HeckeWeil.Money.flipEq _ _ q1659) :); have q1918 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1915
     (HeckeWeil.Money.payLeft _ _ _ q1914 _ q1917) (HeckeWeil.Money.flipEq _ _ q1658) :); have q1927 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1922 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1923 q1926) (@HeckeWeil.Money.weakenEq q72 _ q1657) :);
     have q1928 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1900 q1910) (HeckeWeil.Money.stepLL _ _ _ q1918 q1927) :); have q1936 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1932 q1935 (HeckeWeil.Money.flipEq _ _ q1656) :);
     have q1942 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1939 q1941 q1666 :); have q1947 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q1921 _ q1943) q1946 q1664 :);
     have q1951 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q1949 q1950 q1655 :); have q1952 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q1936 q1942) (HeckeWeil.Money.stepLT _ _ _ q1947 q1951) :);
     have q1962 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1958 q1959) q1961 q1654 :); have q1965 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1961 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1958 q1964) q1652 :);
     have q1979 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q1977 (HeckeWeil.Money.payLeft _ _ _ q1712 _ q1978) q1653 :); have q1983 := (fun (q1682 : q73 ≤ q1646) => have q1974 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q1957 _ q1966) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q1971 q1973) q1682 :); have q1980 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTL _ _ _ q1962 q1965)
     (HeckeWeil.Money.stepLL _ _ _ q1974 q1979) :); have q1981 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q1892 q1928) (HeckeWeil.Money.stepTT _ _ _ q1952 q1980) :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q1841 q1981) :) :); (HeckeWeil.Money.refuteLe _ _ q1983 :)
   have q1985 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 11 0 q43) q251
   let q1991 := q384 + q30 + q41
   have q1992 := HeckeWeil.Money.payLeft _ _ _ q1991 _ (@HeckeWeil.Money.payLeft 4 q19 _ q86 _ (@HeckeWeil.Money.payLeft 4 _ _ q18 _ (@HeckeWeil.Money.payLeaf 12 4 _)))
   let q1993 := q1626 + q1991
   have q1994 := HeckeWeil.Money.payScale 2 2 (q87 + q1991 + q80) (q1993 + q80) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q80 _ q1992)
   have q1995 := HeckeWeil.Money.payRight _ _ _ q45 _ (@HeckeWeil.Money.payRight 2 q51 _ q48 q50 (@HeckeWeil.Money.payLeaf 2 2 q50))
   have q1996 := HeckeWeil.Money.payLeft _ _ _ q79 _ (HeckeWeil.Money.payLeft _ _ _ q57 _ q1995)
   have q1997 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q1994 (HeckeWeil.Money.payRight _ _ _ q1993 _ q1996)
   have q1998 := HeckeWeil.Money.payRight _ _ _ q87 _ (@HeckeWeil.Money.payLeft 2 _ _ q41 q22 (@HeckeWeil.Money.payLeft 2 q384 q23 q30 q22 (@HeckeWeil.Money.payLeaf 1 2 q22)))
   have q1999 := HeckeWeil.Money.payLe _ _ _ _ _ _ q1997 (HeckeWeil.Money.payLeft _ _ _ q80 _ q1998) q1119
   have q2003 := fun (q1 : ¬q5 ≤ 1 / Param.P p ^ 70) => have q1616 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q1615 q1) :); have q1617 := (HeckeWeil.Money.protectCut _ q470
     (HeckeWeil.Money.protectCut _ q477 q1120 q392) (HeckeWeil.Money.protectCut _ q1126 q1119 q392) (HeckeWeil.Money.protectCut _ q1134 q1569 q392) q1616 (HeckeWeil.Money.NormLemma.rr q406) (HeckeWeil.Money.NormLemma.rr q405)
     (HeckeWeil.Money.NormLemma.rr q404) :); have q1618 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q21) _ q411 _ (@HeckeWeil.Money.Bridge.dyadic _ q71 q72 (@HeckeWeil.Money.Bridge.right q71) 2) q392 q1617 :);
     have q1619 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q379 _ q383) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q388 q390) q1618 :); have q1620 := (HeckeWeil.Money.stepTL _ _ _
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q380 q381 q378) q1619 :); have q1986 := (HeckeWeil.Money.protectCut _ q1984 q1618 q1119 q1569 q378 (HeckeWeil.Money.DB.mulLogP _ _ q1567) (HeckeWeil.Money.DB.mulLogP _ _ q311)
     (HeckeWeil.Money.DB.mulLogP _ _ q291) (HeckeWeil.Money.DB.mulLogP _ _ q1566) q279 (HeckeWeil.Money.DB.mulLogP _ _ q1985) q262 (HeckeWeil.Money.DB.mulLogP _ _ q251) q337 (HeckeWeil.Money.DB.rpLog _ _ _ q229 q230) q327
     (HeckeWeil.Money.LogConst.splitLog 15 1 4 0 rfl) (HeckeWeil.Money.LogConst.splitLog 11 1 2 2 rfl) (HeckeWeil.Money.LogConst.ratLog 0 1) log_one (log_inv q58) (HeckeWeil.Money.DB.powLog q8 100) (log_inv (ρ p)) (log_inv q398)
     (HeckeWeil.Money.DB.powLog q8 76) (HeckeWeil.Money.DB.powLog q8 2) (log_inv q31) (HeckeWeil.Money.DB.powLog q8 80) (log_inv q9) (HeckeWeil.Money.DB.powLog q8 70) (HeckeWeil.Money.DB.powLog q6 100) :);
     have q1987 := (HeckeWeil.Money.protectCut _ q1651 q1986 (HeckeWeil.Money.DB.addPN _ _ q309 q310) :); have q1988 := (HeckeWeil.Money.protectCut _ q1643 (HeckeWeil.Money.NormLemma.rr q70) q1987 :);
     have q1989 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q70) _ q1634 _ (@HeckeWeil.Money.Bridge.dyadic _ q27 q28 (@HeckeWeil.Money.Bridge.right q27) 1) (HeckeWeil.Money.DB.addPN _ _ q309 q310) q1988 :);
     have q1990 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q387 _ q1621) q1629 q1989 :); have q2000 := (HeckeWeil.Money.stepTL _ _ _ q1620 (HeckeWeil.Money.stepLL _ _ _ q1990 q1999) :);
     have q2001 := (HeckeWeil.Money.stepLT _ _ _ q294 (HeckeWeil.Money.stepTT _ _ _ q339 q2000) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q199 q2001) :)
   exact Classical.byContradiction q2003)

/-- Prediction from a common track, measured in endpoint valuations. -/
theorem prediction :
    (𝔼 i, error (r.ν (some i)) (r.predictor n) (r.signal n i)) ≤ 1/p.P^30 := by
  have ht : 0 < 1/p.P^34 := by (set_option backward.isDefEq.respectTransparency false in
                                have q2 := HeckeWeil.Money.DB.rpPos _ (Nat.cast p.t) (HeckeWeil.Money.NormLemma.qp_pos 1 0)
                                let q3 : ℝ := Nat.cast (Param.r p)
                                have q4 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr (Nat.cast p.t))
                                have q5 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q4
                                have q6 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q5
                                have q7 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) q6
                                have q8 := HeckeWeil.Money.Translate.yes _ _ q7 (Param.r_eq p)
                                have q9 := HeckeWeil.Money.stepTL _ _ _ q2 (HeckeWeil.Money.flipEq _ _ q8)
                                let q11 := (q3 ^ 100) ^ 34
                                have q15 := fun (q10 : q11 ≤ 0) => have q14 := (fun (q12 : 0 < q3 ^ 100) => HeckeWeil.Money.absurdLt _ _ (HeckeWeil.Money.DB.evenPos _ 34 q12) q10 :); (HeckeWeil.Money.refuteLt _ _ q14 :)
                                have q20 := fun (q16 : q11⁻¹ ≤ 0) => have q19 := (fun (q17 : 0 < q11) => have q18 := (HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q11) q17 :); (HeckeWeil.Money.absurdLt _ _ q18 q16 :) :);
                                  (HeckeWeil.Money.refuteLt _ _ q19 :)
                                have q21 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 34)
                                have q22 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q3) (HeckeWeil.Money.NormLemma.qp_nat 99)
                                have q23 := HeckeWeil.Money.NormLemma.tr _ _ _ q22 (HeckeWeil.Money.NormLemma.rpnat q3 99)
                                have q24 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q3 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q23
                                have q25 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q24 (HeckeWeil.Money.NormLemma.qp_nat 33)
                                have q26 := HeckeWeil.Money.NormLemma.tr _ _ _ q25 (HeckeWeil.Money.NormLemma.rpnat (q3 ^ 100) 33)
                                have q27 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) (Param.X p ^ OfNat.ofNat (nat_lit 100)) (Nat.cast (OfNat.ofNat (nat_lit 34)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 34) q26
                                have q28 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q27)
                                have q29 := HeckeWeil.Money.NormLemma.tr _ _ _ q28 (HeckeWeil.Money.NormLemma.ti1' (q11⁻¹))
                                have q30 := HeckeWeil.Money.Translate.r_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ q21 q29)
                                have q34 := fun (q1 : ¬0 < 1 / Param.P p ^ 34) => have q31 := (HeckeWeil.Money.refuteLt _ _ (HeckeWeil.Money.Translate.no _ _ q30 q1) :); have q32 := (HeckeWeil.Money.protectCut _ q15
                                  (HeckeWeil.Money.protectCut _ q20 q31) :); (HeckeWeil.Money.badPair _ _ (HeckeWeil.Money.DB.evenPos _ 100 q9) q32 :)
                                exact Classical.byContradiction q34)
  refine (r.error_mean n _ ht).trans
    ((add_le_add_right (mul_le_mul_of_nonneg_left (r.penalty_small n) (by positivity)) _).trans ?_)
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   let q3 := 1 / Param.P p ^ 34
   let q4 : ℝ := Nat.cast (Param.r p)
   let q5 := log q4
   have q6 := HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q5
   let q7 := q4 ^ 100
   let q8 := q7 ^ 30
   let q9 := log q8
   let q10 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q9
   let q11 := log q7
   let q12 := HeckeWeil.Money.scale 144620005941398846971934208158501489868799999999999999999999999999999999999999999999999999999999998711204355052630035324911110574698122885201920 q11
   let q13 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q12
   have q14 := HeckeWeil.Money.payRight _ _ _ q13 _ (HeckeWeil.Money.payLeft _ _ _ q10 _ q6)
   let q15 : ℝ := Nat.cast p.t
   let q16 := log (HeckeWeil.Money.NormLemma.qp 1 0) * q15
   let q17 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q16
   let q18 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q17
   let q19 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q18
   let q20 := q8⁻¹
   let q21 := log q20
   let q22 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q21
   let q23 := q7 ^ 34
   let q24 := log q23
   let q25 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q24
   let q26 := q22 + q25
   let q27 := q23⁻¹
   let q28 := log q27
   let q29 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q28
   let q30 := HeckeWeil.Money.NormLemma.qp 1 0 * q27
   let q31 := log q30
   let q32 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q31
   let q33 := q29 + q32
   let q34 := q26 + q33
   let q35 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q15)
   let q36 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q35
   let q37 := q36 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q38 := log q16
   let q39 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q38
   let q40 := log q15
   let q41 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q40
   let q42 := q41 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q43 := q39 + q42
   let q44 := q37 + q43
   let q45 := q34 + q44
   have q46 := HeckeWeil.Money.payLeft _ _ _ q45 _ (HeckeWeil.Money.payRight _ _ _ q19 _ q14)
   let q47 := HeckeWeil.Money.scale 0 q5
   let q48 := q47 + q10
   let q49 := q13 + q48
   let q50 := q19 + q49
   let q51 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q5 + q10
   let q52 := q13 + q51
   let q53 := q19 + q52
   have q54 := HeckeWeil.Money.payScale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 100 (q50 + q45) (q53 + q45) q5 q46
   have q55 := HeckeWeil.Money.payRight _ _ _ q19 _ (@HeckeWeil.Money.payLeft 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q13 _ q48 q11
     (@HeckeWeil.Money.payRight 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q12 _ _ q11
     (@HeckeWeil.Money.payLeaf 144620005941398846971934208158501489868799999999999999999999999999999999999999999999999999999999998711204355052630035324911110574698122885201920 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999848376982947368239449989542420552720339435520 q11)))
   have q56 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q4 100)
   have q57 := HeckeWeil.Money.payLe _ _ _ _ _ _ q54 (HeckeWeil.Money.payLeft _ _ _ q45 _ q55) q56
   let q58 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (log 1) + HeckeWeil.Money.scale 161634124287445770145102938530089900441599999999999999999999999999999999999999999999999999999999998559581337999998274774900652995250843224637440 q11
   have q59 := HeckeWeil.Money.payRight _ _ _ q58 _ (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q10 q47 q9
     (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q9))
   have q60 := HeckeWeil.Money.payLeft _ _ _ q45 _ (HeckeWeil.Money.payRight _ _ _ q19 _ q59)
   have q61 := HeckeWeil.Money.payLeaf 161634124287445770145102938530089900441599999999999999999999999999999999999999999999999999999999998559581337999998274774900652995250843224637440 127605887595351923798765477786913079295999999999999999999999999999999999999999999999999999999999998862827372105261795874921568154145402545766400 q11
   have q62 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q61
   let q63 := HeckeWeil.Money.scale 0 q9
   let q64 := q47 + q63
   have q65 := HeckeWeil.Money.payRight _ _ _ q19 _ (HeckeWeil.Money.payLeft _ _ _ q64 _ q62)
   let q66 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (log 1) + HeckeWeil.Money.scale 289240011882797693943868416317002979737599999999999999999999999999999999999999999999999999999999997422408710105260070649822221149396245770403840 q11
   have q67 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 30 (q19 + (q58 + q64) + q45)
     (q19 + (q66 + q64) + q45) q11 (HeckeWeil.Money.payLeft _ _ _ q45 _ q65)
   have q68 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.powLog q7 30)
   have q69 := HeckeWeil.Money.stepLL _ _ _ q57 (HeckeWeil.Money.payLe _ _ _ _ _ _ q60 q67 q68)
   have q70 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q9
   have q71 := HeckeWeil.Money.payRight _ _ _ q66 _ (HeckeWeil.Money.payRight _ _ _ q47 _ q70)
   have q72 := HeckeWeil.Money.payLeft _ _ _ q45 _ (HeckeWeil.Money.payRight _ _ _ q19 _ q71)
   have q73 := HeckeWeil.Money.payLeft _ _ _ q44 _ (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q26 _ q33 q21
     (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q22 _ q25 q21
     (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q21)))
   let q74 := q19 + (q66 + q48)
   have q75 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payNeg _ _ _ _ q72) (HeckeWeil.Money.payRight _ _ _ q74 _ q73) (@HeckeWeil.Money.flipEq q21 _ (@log_inv q8))
   have q76 := HeckeWeil.Money.payLeaf 144620005941398846971934208158501489868799999999999999999999999999999999999999999999999999999999998711204355052630035324911110574698122885201920 144620005941398846971934208158501489868799999999999999999999999999999999999999999999999999999999998711204355052630035324911110574698122885201920 q11
   have q77 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q76
   have q78 := HeckeWeil.Money.payRight _ _ _ q19 _ (HeckeWeil.Money.payLeft _ _ _ q48 _ q77)
   let q79 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q21
   let q80 := q79 + q25
   let q81 := q80 + q33 + q44
   have q82 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 34 (q50 + q81) (q74 + q81) q11
     (HeckeWeil.Money.payLeft _ _ _ q81 _ q78)
   have q83 := HeckeWeil.Money.payLeft _ _ _ q44 _ (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q80 _ q33 q24
     (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q25 _ q79 q24
     (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q24)))
   have q84 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q7 34)
   have q85 := HeckeWeil.Money.payLe _ _ _ _ _ _ q82 (HeckeWeil.Money.payRight _ _ _ q50 _ q83) q84
   have q86 := HeckeWeil.Money.stepLL _ _ _ q69 (HeckeWeil.Money.stepLL _ _ _ q75 q85)
   have q87 := HeckeWeil.Money.payRight _ _ _ (q79 + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q24) _
     (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q29 q32 q28
     (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q28))
   have q88 := HeckeWeil.Money.payRight _ _ _ q50 _ (HeckeWeil.Money.payLeft _ _ _ q44 _ q87)
   let q89 := HeckeWeil.Money.scale 0 q28
   let q90 := q89 + q32
   have q91 := HeckeWeil.Money.payLeft _ _ _ q90 _ (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q25 _ q79 q24
     (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q24))
   have q92 := HeckeWeil.Money.payRight _ _ _ q50 _ (HeckeWeil.Money.payLeft _ _ _ q44 _ q91)
   have q93 := HeckeWeil.Money.payLe _ _ _ _ _ _ q88 (HeckeWeil.Money.payNeg _ _ _ _ q92) (@HeckeWeil.Money.weakenEq q28 _ (@log_inv q23))
   have q94 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q95 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q94
   have q96 := HeckeWeil.Money.payLeft _ _ _ q49 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q95)
   let q97 := q80 + q90
   let q98 := q97 + q44
   let q99 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q18
   let q100 := q99 + q49
   let q101 := q100 + q98
   have q102 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q101 (q50 + q98) 1
     (HeckeWeil.Money.payLeft _ _ _ q98 _ q96)
   have q103 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q104 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1) _ q103
   have q105 := HeckeWeil.Money.payLeft _ _ _ q49 _ (HeckeWeil.Money.payLeft _ _ _ q18 _ q104)
   have q106 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q101 (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q18 + q49 + q98)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q98 _ q105)
   have q107 := HeckeWeil.Money.payLe _ _ _ _ _ _ q102 q106 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q108 := HeckeWeil.Money.payRight _ _ _ q37 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q42 _ q39 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q41 _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   have q109 := HeckeWeil.Money.payRight _ _ _ q100 _ (HeckeWeil.Money.payRight _ _ _ q97 _ q108)
   have q110 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q98 _ q105) q109 (@HeckeWeil.Money.flipEq _ _ (@log_exp _))
   have q111 := HeckeWeil.Money.payRight _ _ _ q99 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q13 _ q48 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q12 _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   let q112 := q39 + (q41 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q113 := q97 + (q37 + q112)
   have q114 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) (HeckeWeil.Money.payLeft _ _ _ q113 _ q111) (HeckeWeil.Money.flipEq _ _ log_one)
   have q115 := HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q16
   have q116 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q115
   have q117 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q116
   let q118 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q12
   let q119 := q118 + q48
   have q120 := HeckeWeil.Money.payLeft _ _ _ q113 _ (HeckeWeil.Money.payLeft _ _ _ q119 _ q117)
   have q121 := HeckeWeil.Money.payRight _ _ _ q97 _ (@HeckeWeil.Money.payLeft 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q37 _ q112 q35
     (@HeckeWeil.Money.payLeft 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q36 _ _ q35
     (@HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q35)))
   let q122 := HeckeWeil.Money.scale 0 q16
   let q123 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q122)
   let q124 := q123 + q119
   have q125 := HeckeWeil.Money.NormLemma.ticomm q15 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q126 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q127 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q125 q126)
   have q128 := HeckeWeil.Money.payLe _ _ _ _ _ _ q120 (HeckeWeil.Money.payRight _ _ _ q124 _ q121) q127
   have q129 := HeckeWeil.Money.stepLL _ _ _ q110 (HeckeWeil.Money.stepLL _ _ _ q114 q128)
   have q130 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q93 q107) q129
   let q131 := HeckeWeil.Money.scale 3402823669209384634633746074317682114559999999999999999999999999999999999999999999999999999999999969675396589473647889997908484110544067887104000 q35
   let q132 := q131 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q133 := q132 + q112
   have q134 := HeckeWeil.Money.payLeft _ _ _ q133 _ (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q90 q80 q31
     (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q32 q89 q31
     (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q31)))
   have q135 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q136 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q135)
   let q137 := HeckeWeil.Money.scale 0 q31
   have q138 := HeckeWeil.Money.payLeft _ _ _ (q80 + (q89 + q137) + q133) _ (HeckeWeil.Money.payLeft _ _ _ q119 _ q136)
   have q139 := HeckeWeil.Money.payLeft _ _ _ q133 _ (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ _ q80 q28
     (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q89 q29 q137 q28
     (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q28)))
   let q140 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 12760588759535192379876547778691307929599999999999999999999999999999999999999999999999999999999999962944951654144406021155822123717600613498880
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q122)
   let q141 := q140 + q119
   have q142 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q138 (HeckeWeil.Money.payRight _ _ _ q141 _ q139)
   have q143 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 34)
   have q144 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q145 := HeckeWeil.Money.NormLemma.tr _ _ _ q144 (HeckeWeil.Money.NormLemma.rpnat q4 99)
   have q146 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q145
   have q147 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q146 (HeckeWeil.Money.NormLemma.qp_nat 33)
   have q148 := HeckeWeil.Money.NormLemma.tr _ _ _ q147 (HeckeWeil.Money.NormLemma.rpnat q7 33)
   let q149 := Param.X p ^ 100
   have q150 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q149 (Nat.cast (OfNat.ofNat (nat_lit 34)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 34) q148
   have q151 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q150)
   have q152 := HeckeWeil.Money.NormLemma.tr _ _ _ q151 (HeckeWeil.Money.NormLemma.ti1' q27)
   have q153 := HeckeWeil.Money.Translate.r_lt _ _ _ _ (HeckeWeil.Money.NormLemma.rr 0) (HeckeWeil.Money.NormLemma.tr _ _ _ q143 q152)
   have q154 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 q27) (HeckeWeil.Money.Translate.yes _ _ q153 ht)
   have q155 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q154)
   have q156 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q124 _ q134) q142 q155
   have q157 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q158 := HeckeWeil.Money.scale 0 q40 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q159 := q39 + q158
   have q160 := HeckeWeil.Money.payLeft _ _ _ q159 _ (HeckeWeil.Money.payRight _ _ _ q131 _ q157)
   let q161 := q29 + q137
   let q162 := q80 + q161
   have q163 := HeckeWeil.Money.payRight _ _ _ q141 _ (HeckeWeil.Money.payRight _ _ _ q162 _ q160)
   have q164 := HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q40
   have q165 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q164
   have q166 := HeckeWeil.Money.payRight _ _ _ q132 _ (HeckeWeil.Money.payRight _ _ _ q39 _ q165)
   have q167 := HeckeWeil.Money.payRight _ _ _ q141 _ (HeckeWeil.Money.payRight _ _ _ q162 _ q166)
   have q168 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q38
   let q169 := q131 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q170 := HeckeWeil.Money.payRight _ _ _ q169 _ (HeckeWeil.Money.payLeft _ _ _ q158 _ q168)
   have q171 := HeckeWeil.Money.payRight _ _ _ q141 _ (HeckeWeil.Money.payRight _ _ _ q162 _ q170)
   have q180 := fun (q172 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q173 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) =>
     have q175 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6932 6931 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) (@HeckeWeil.Money.payScale 6932 10000 _ _ _
     (@HeckeWeil.Money.payRight 69320000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69320000 69320000 _))) q172 :); have q176 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payScale 6931 10000 _ _ _
     (@HeckeWeil.Money.payRight 69310000 _ _ _ _ (@HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@HeckeWeil.Money.payScale 6931 6932 _ _ _ (@HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@HeckeWeil.Money.payLeaf 0 48045692 _))) q173 :);
     have q179 := (fun (q174 : log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q177 := (HeckeWeil.Money.stepTL _ _ _ q176 (@HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@HeckeWeil.Money.payRight 10000 _ _ _ _
     (@HeckeWeil.Money.payLeaf 69320000 10000 _)) (@HeckeWeil.Money.payZero 10000 _) q174) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q175 q177) :) :); (HeckeWeil.Money.refuteLe _ _ q179 :)
   have q181 := HeckeWeil.Money.protectCut _ q180 HeckeWeil.Money.LogConst.lower HeckeWeil.Money.LogConst.upper
   have q182 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q183 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q184 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q183
   have q185 := HeckeWeil.Money.NormLemma.tr _ _ _ q184 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q186 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q185
   have q187 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ q186) (HeckeWeil.Money.NormLemma.rr q15)
   have q188 := HeckeWeil.Money.Translate.yes _ _ q187 (Param.t_big p)
   have q189 := HeckeWeil.Money.DB.mulPP _ _ q181 (HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q188)
   have q190 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q189)
   have q191 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q163 q167) q171 q190
   have q192 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q193 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q192)
   let q194 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q38
   let q195 := q194 + q158
   let q196 := q162 + (q169 + q195)
   have q197 := HeckeWeil.Money.payLeft _ _ _ q196 _ (HeckeWeil.Money.payLeft _ _ _ q119 _ q193)
   let q198 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q122
   let q199 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q198
   let q200 := q199 + q119 + q196
   have q201 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q200 (q141 + q196) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q197
   have q202 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
   have q203 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q202
   have q204 := HeckeWeil.Money.payLeft _ _ _ q119 _ (HeckeWeil.Money.payLeft _ _ _ q198 _ q203)
   let q205 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q198
   let q206 := q205 + q119
   have q207 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q200 (q206 + q196) 1
     (HeckeWeil.Money.payLeft _ _ _ q196 _ q204)
   have q208 := HeckeWeil.Money.payLt _ _ _ _ _ _ q201 q207 HeckeWeil.Money.LogConst.upper
   have q209 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q210 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q40) _ q209
   have q211 := HeckeWeil.Money.payRight _ _ _ q169 _ (HeckeWeil.Money.payRight _ _ _ q194 _ q210)
   have q212 := HeckeWeil.Money.payRight _ _ _ q206 _ (HeckeWeil.Money.payRight _ _ _ q162 _ q211)
   have q213 := HeckeWeil.Money.payRight _ _ _ q162 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q169 q40 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q42 q194 q40
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q41 _ q40 q164)))
   have q214 := HeckeWeil.Money.payLe _ _ _ _ _ _ q212 (HeckeWeil.Money.payRight _ _ _ q206 _ q213) (@HeckeWeil.Money.DB.logPosLe _ q15 (@exp_pos _) q188)
   have q215 := HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q156 q191) (HeckeWeil.Money.stepTL _ _ _ q208 q214)
   have q216 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q35
   have q217 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q216
   let q218 := q194 + q42
   have q219 := HeckeWeil.Money.payRight _ _ _ q162 _ (HeckeWeil.Money.payLeft _ _ _ q218 _ q217)
   have q220 := HeckeWeil.Money.DB.rpPos _ q15 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q221 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q15)
   have q222 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q221
   have q223 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q222
   have q224 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q4) q223
   have q225 := HeckeWeil.Money.Translate.yes _ _ q224 (Param.r_eq p)
   have q226 := HeckeWeil.Money.DB.logPosLe _ _ q220 (HeckeWeil.Money.flipEq _ _ q225)
   have q227 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q206 _ q219)
     (@HeckeWeil.Money.payLeft 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q206 _ _ q5
     (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q119 _ q205 q5
     (@HeckeWeil.Money.payRight 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943552000 q48 q51 q118 q5
     (HeckeWeil.Money.payLeft _ _ _ q10 _ q6)))) q226
   have q228 := HeckeWeil.Money.payLeaf 0 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943550267 q16
   have q229 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q228
   have q230 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q229
   let q231 := q118 + q51
   let q232 := q36 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q233 := q162 + (q232 + q218)
   have q234 := HeckeWeil.Money.payLeft _ _ _ q233 _ (HeckeWeil.Money.payLeft _ _ _ q231 _ q230)
   have q235 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943550267 _) q234 q189
   let q236 := HeckeWeil.Money.scale 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943550267 q16
   let q237 := HeckeWeil.Money.scale 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000037577041496712313581796994524082731822874624 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q236
   let q238 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q237 + q231
   have q239 := HeckeWeil.Money.payRight _ _ _ q238 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q162 q38 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q43 q218 q232 q38
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q39 q194 q42 q38 q168)))
   have q240 := HeckeWeil.Money.payLeaf 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 1
   have q241 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q240
   have q242 := HeckeWeil.Money.payLeft _ _ _ q231 _ (HeckeWeil.Money.payLeft _ _ _ q237 _ q241)
   have q243 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q239 (HeckeWeil.Money.payLeft _ _ _ q233 _ q242)
   have q244 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 75482795759870253719299608918944551738015744 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q245 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q236 _ q244)
   have q246 := HeckeWeil.Money.payLeft _ _ _ q233 _ (HeckeWeil.Money.payLeft _ _ _ q231 _ q245)
   let q247 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q236) + q231 + q233
   have q248 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q247
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q237 + q231 + q233) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q246
   have q249 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q243 (HeckeWeil.Money.payNeg _ _ _ _ q248)
   let q250 := q232 + q43
   let q251 := q162 + q250
   let q252 := q38 + 1 + -HeckeWeil.Money.scale 128 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q253 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q238 + q251) q247 q252 q249
   have q254 := HeckeWeil.Money.payLeaf 1701411834604692317316873037158841057279999999999999999999999999999999999999999999999999999999999984837698294736823944998954242055272033943550267 1733 q16
   have q255 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000037577041496712313581796994524082731822874624 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q254
   have q256 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q255
   have q257 := HeckeWeil.Money.payLeft _ _ _ q251 _ (HeckeWeil.Money.payLeft _ _ _ q231 _ q256)
   have q258 := HeckeWeil.Money.payLe _ _ _ _ _ _ q253 q257 (@HeckeWeil.Money.Bridge.tangent _ q16 q38 (@HeckeWeil.Money.Bridge.right q16) 128 q189)
   have q259 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q21
   have q260 := HeckeWeil.Money.payLeft _ _ _ q161 _ (HeckeWeil.Money.payLeft _ _ _ q25 _ q259)
   let q261 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000037577041496712313581796994524082731822874624
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q17) + q231
   have q262 := HeckeWeil.Money.payRight _ _ _ q261 _ (HeckeWeil.Money.payLeft _ _ _ q250 _ q260)
   have q263 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643200000000000000000000000000000000000000000000000000000000000037577041496712313581796994524082731822874624 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q264 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q17 _ q263)
   let q265 := q26 + q161 + q250
   have q266 := HeckeWeil.Money.payLeft _ _ _ q265 _ (HeckeWeil.Money.payLeft _ _ _ q231 _ q264)
   let q267 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q17)
   let q268 := q267 + q231
   have q269 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 1 (q261 + q265) (q268 + q265) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q266
   have q270 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q31
   have q271 := HeckeWeil.Money.payRight _ _ _ q26 _ (HeckeWeil.Money.payRight _ _ _ q29 _ q270)
   have q272 := HeckeWeil.Money.payRight _ _ _ q268 _ (HeckeWeil.Money.payLeft _ _ _ q250 _ q271)
   have q278 := fun (q273 : 0 < q23) (q274 : 0 ≤ q7) => have q277 := (fun (q275 : q7 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.powZero _ 33 q274 q275) q273 :); (HeckeWeil.Money.refuteLe _ _ q277 :)
   have q283 := fun (q279 : 0 < q27) => have q282 := (fun (q280 : q23 ≤ 0) => have q281 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q23) q280 :); (HeckeWeil.Money.absurdLe _ _ q281 q279 :) :);
     (HeckeWeil.Money.refuteLe _ _ q282 :)
   have q284 := HeckeWeil.Money.protectCut _ q283 (HeckeWeil.Money.Translate.yes _ _ q153 ht)
   have q285 := HeckeWeil.Money.protectCut _ q278 q284 (HeckeWeil.Money.DB.evenNN q4 50)
   have q286 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q8) (HeckeWeil.Money.DB.evenPos _ 30 q285)
   let q288 := q7 ^ 70
   let q289 := q288⁻¹
   let q290 := q289 * q23
   let q291 := HeckeWeil.Money.NormLemma.qp 1 0 * q290
   let q292 := q30 + q291
   let q295 := HeckeWeil.Money.scale 2 q291
   let q297 := HeckeWeil.Money.scale 2 q30
   let q298 := HeckeWeil.Money.scale 0 q292
   let q299 := q298 + HeckeWeil.Money.scale 2 q20
   have q300 := HeckeWeil.Money.payLeft _ _ _ q299 _ (@HeckeWeil.Money.payLeft 2 q297 _ q295 q30 (@HeckeWeil.Money.payLeaf 2 2 q30))
   let q301 := HeckeWeil.Money.scale 4 q30
   have q302 := HeckeWeil.Money.payRight _ _ _ q301 _ (HeckeWeil.Money.payLeaf 2 2 q291)
   have q303 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q300 (HeckeWeil.Money.payLeft _ _ _ q299 _ q302)
   have q305 := HeckeWeil.Money.payRight _ _ _ q298 _ (HeckeWeil.Money.payLeaf 0 2 q20)
   let q306 := q301 + HeckeWeil.Money.scale 4 q291
   let q307 := HeckeWeil.Money.scale 0 q20
   have q308 := HeckeWeil.Money.payLeft _ _ _ q307 _ (HeckeWeil.Money.payLeaf 0 2 q292)
   let q310 := q301 + q295
   let q311 := HeckeWeil.Money.scale 2 q292
   let q312 := q311 + q307
   have q313 := HeckeWeil.Money.payScale 1 2 (q310 + q312) (q306 + q312) q291 (@HeckeWeil.Money.payLeft 2 _ q306 _ q291 q302)
   have q314 := HeckeWeil.Money.payRight _ _ _ q310 _ (@HeckeWeil.Money.payRight 1 q307 _ q311 q20 (@HeckeWeil.Money.payLeaf 0 1 q20))
   let q315 := q311 + HeckeWeil.Money.scale 1 q20
   have q316 := HeckeWeil.Money.payScale 1 2 (q297 + q295 + q315) (q310 + q315) q30 (@HeckeWeil.Money.payLeft 2 _ q310 _ q30 (@HeckeWeil.Money.payLeft 2 q297 q301 q295 q30 (@HeckeWeil.Money.payLeaf 2 2 q30)))
   have q321 := fun (q287 : q292 = q292) (q293 : q20 < q292) (q294 : q295 ≤ q20) => have q304 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 2 _ _ _ q292 (@HeckeWeil.Money.payLeft 2 _ _ _ q292
     (@HeckeWeil.Money.payLeaf 0 2 q292))) q303 (HeckeWeil.Money.weakenEq _ _ q287) :); have q309 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q306 _ q305) (HeckeWeil.Money.payRight _ _ _ q306 _ q308) q293 :);
     have q320 := (fun (q296 : q297 ≤ q20) => have q317 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q316 (@HeckeWeil.Money.payRight 1 q315 _ _ q20 (@HeckeWeil.Money.payRight 1 _ _ q311 q20 (@HeckeWeil.Money.payLeaf 1 1 q20))) q296 :);
     have q318 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q313 q314 q294) q317 :); have q319 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepLT _ _ _ q304 q309) q318 :); (HeckeWeil.Money.crash _ q319 :) :);
     (HeckeWeil.Money.refuteLe _ _ q320 :)
   have q322 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.tr _ _ _ q143 q152)
   have q323 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 2 q3) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q23 (HeckeWeil.Money.NormLemma.qp_nat 1) (@HeckeWeil.Money.NormLemma.tr _ _ q23
     (@HeckeWeil.Money.NormLemma.co _ q3 q27 (HeckeWeil.Money.NormLemma.tr _ _ _ q143 q152)) (@HeckeWeil.Money.NormLemma.iviv q23)))
   have q324 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 70)
   have q325 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q149 (Nat.cast (OfNat.ofNat (nat_lit 70)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 70) (@HeckeWeil.Money.NormLemma.tr _ _ q288
     (@HeckeWeil.Money.NormLemma.co₂ _ q149 q7 _ _ q146 (@HeckeWeil.Money.NormLemma.qp_nat 69)) (@HeckeWeil.Money.NormLemma.rpnat q7 69))
   have q326 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q325)
   have q327 := HeckeWeil.Money.NormLemma.tr _ _ _ q326 (HeckeWeil.Money.NormLemma.ti1' q289)
   have q328 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q323 (HeckeWeil.Money.NormLemma.tr _ _ _ q324 q327)
   have q329 := HeckeWeil.Money.NormLemma.tr _ _ _ q328 (@HeckeWeil.Money.NormLemma.tr _ _ q291 (@HeckeWeil.Money.NormLemma.tiass _ q23 q289) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q290 (@HeckeWeil.Money.NormLemma.rr _)
     (@HeckeWeil.Money.NormLemma.ticomm q23 q289)))
   have q330 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q322 q329
   have q331 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 30)
   have q332 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q149 (Nat.cast (OfNat.ofNat (nat_lit 30)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 30) (@HeckeWeil.Money.NormLemma.tr _ _ q8
     (@HeckeWeil.Money.NormLemma.co₂ _ q149 q7 _ _ q146 (@HeckeWeil.Money.NormLemma.qp_nat 29)) (@HeckeWeil.Money.NormLemma.rpnat q7 29))
   have q333 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q332)
   have q334 := HeckeWeil.Money.NormLemma.tr _ _ _ q333 (HeckeWeil.Money.NormLemma.ti1' q20)
   have q335 := HeckeWeil.Money.Translate.r_le _ _ _ _ q330 (HeckeWeil.Money.NormLemma.tr _ _ _ q331 q334)
   let q338 := log q291
   let q339 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q338
   have q344 := fun (q337 : q339 ≤ q21) (q340 : 0 < q20) => have q343 := (fun (q341 : q20 < q295) => HeckeWeil.Money.absurdLt _ _ (@HeckeWeil.Money.Bridge.cmpLt _ q20 q21 (HeckeWeil.Money.Bridge.right q20) _ q295 q339
     (@HeckeWeil.Money.Bridge.dyadic _ q291 q338 (@HeckeWeil.Money.Bridge.right q291) 1) q340 q341) q337 :); (HeckeWeil.Money.refuteLt _ _ q343 :)
   let q346 := HeckeWeil.Money.scale 100 q5
   let q347 := HeckeWeil.Money.scale 30 q11
   let q348 := -q9
   let q349 := HeckeWeil.Money.scale 34 q11
   let q350 := log q288
   let q351 := log q289
   let q352 := log q290
   let q353 := q351 + q24
   let q354 := log (HeckeWeil.Money.NormLemma.qp 1 0) + q352
   have q376 := HeckeWeil.Money.payLeaf 0 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000 q5
   let q377 := q10 + q22
   let q378 := HeckeWeil.Money.scale 297747071055821155530452781502797185023999999999999999999999999999999999999999999999999999999999997346597201578944190374816992359672605940121600 q11
   let q379 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1) + q378
   have q380 := HeckeWeil.Money.payRight _ _ _ q379 _ (HeckeWeil.Money.payLeft _ _ _ q377 _ q376)
   let q381 := HeckeWeil.Money.scale 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000 q16
   let q382 := HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q381
   let q383 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q382
   let q384 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q350
   let q385 := q25 + q384
   let q386 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q351
   let q387 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q352
   let q388 := HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q338
   let q389 := q387 + q388
   let q390 := q386 + q389
   let q391 := q385 + q390
   let q392 := HeckeWeil.Money.scale 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000 q35
   let q393 := q392 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q394 := q393 + q43
   let q395 := q391 + q394
   have q396 := HeckeWeil.Money.payLeft _ _ _ q395 _ (HeckeWeil.Money.payRight _ _ _ q383 _ q380)
   let q397 := q47 + q377
   let q398 := HeckeWeil.Money.scale 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000 q5
   let q399 := q398 + q377
   let q400 := q379 + q399
   let q401 := q383 + q400
   have q402 := HeckeWeil.Money.payScale 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280 100 (q383 + (q379 + q397) + q395) (q401 + q395) q5 q396
   have q403 := HeckeWeil.Money.payLeaf 297747071055821155530452781502797185023999999999999999999999999999999999999999999999999999999999997346597201578944190374816992359672605940121600 25521177519070384759753095557382615859199999999999999999999999999999999999999999999999999999999999772565474421052359174984313630829080509153280 q11
   have q404 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q403
   have q405 := HeckeWeil.Money.payRight _ _ _ q383 _ (HeckeWeil.Money.payLeft _ _ _ q397 _ q404)
   let q407 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (log 1) + HeckeWeil.Money.scale 323268248574891540290205877060179800883199999999999999999999999999999999999999999999999999999999997119162675999996549549801305990501686449274880 q11
   have q408 := HeckeWeil.Money.payRight _ _ _ q407 _ (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q377 q47 q9
     (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q63 q10 q22 q9 q70))
   have q409 := HeckeWeil.Money.payLeft _ _ _ q395 _ (HeckeWeil.Money.payRight _ _ _ q383 _ q408)
   have q410 := HeckeWeil.Money.payLeaf 323268248574891540290205877060179800883199999999999999999999999999999999999999999999999999999999997119162675999996549549801305990501686449274880 127605887595351923798765477786913079295999999999999999999999999999999999999999999999999999999999998862827372105261795874921568154145402545766400 q11
   have q411 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q410
   let q412 := q47 + (q63 + q22)
   have q413 := HeckeWeil.Money.payRight _ _ _ q383 _ (HeckeWeil.Money.payLeft _ _ _ q412 _ q411)
   let q414 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (log 1) + HeckeWeil.Money.scale 450874136170243464088971354847092880179199999999999999999999999999999999999999999999999999999999995981990048105258345424722874144647088995041280 q11
   have q415 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 30 (q383 + (q407 + q412) + q395)
     (q383 + (q414 + q412) + q395) q11 (HeckeWeil.Money.payLeft _ _ _ q395 _ q413)
   have q417 := HeckeWeil.Money.payRight _ _ _ q414 _ (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q377 q47 q9
     (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q63 q10 q22 q9 q70))
   have q418 := HeckeWeil.Money.payLeft _ _ _ q395 _ (HeckeWeil.Money.payRight _ _ _ q383 _ q417)
   have q419 := HeckeWeil.Money.payRight _ _ _ q383 _ (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q397 _ q414 q21
     (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q377 _ q47 q21
     (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q22 q79 q10 q21 q259)))
   have q421 := HeckeWeil.Money.payLeft _ _ _ q394 _ (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q385 q390 q24
     (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q25 q384 q24
     (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q24)))
   let q422 := q10 + q79
   let q423 := q47 + q422
   let q424 := q383 + (q414 + q423)
   have q425 := HeckeWeil.Money.payRight _ _ _ q383 _ (@HeckeWeil.Money.payLeft 144620005941398846971934208158501489868799999999999999999999999999999999999999999999999999999999998711204355052630035324911110574698122885201920 q414 _ q423 q11
     (@HeckeWeil.Money.payRight 144620005941398846971934208158501489868799999999999999999999999999999999999999999999999999999999998711204355052630035324911110574698122885201920 _ _ _ q11
     (@HeckeWeil.Money.payLeaf 450874136170243464088971354847092880179199999999999999999999999999999999999999999999999999999999995981990048105258345424722874144647088995041280 144620005941398846971934208158501489868799999999999999999999999999999999999999999999999999999999998711204355052630035324911110574698122885201920 q11)))
   let q426 := HeckeWeil.Money.scale 0 q24
   let q427 := q426 + q384
   let q428 := q427 + q390 + q394
   let q429 := q383 + (HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (log 1) + HeckeWeil.Money.scale 595494142111642311060905563005594370047999999999999999999999999999999999999999999999999999999999994693194403157888380749633984719345211880243200 q11 + q423) + q428
   have q430 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 34 (q424 + q428) q429 q11
     (HeckeWeil.Money.payLeft _ _ _ q428 _ q425)
   have q432 := HeckeWeil.Money.payRight _ _ _ q383 _ (@HeckeWeil.Money.payLeft 297747071055821155530452781502797185023999999999999999999999999999999999999999999999999999999999997346597201578944190374816992359672605940121600 q379 _ q423 q11
     (@HeckeWeil.Money.payRight 297747071055821155530452781502797185023999999999999999999999999999999999999999999999999999999999997346597201578944190374816992359672605940121600 q378 _ _ q11
     (@HeckeWeil.Money.payLeaf 297747071055821155530452781502797185023999999999999999999999999999999999999999999999999999999999997346597201578944190374816992359672605940121600 297747071055821155530452781502797185023999999999999999999999999999999999999999999999999999999999997346597201578944190374816992359672605940121600 q11)))
   let q433 := q379 + q423
   let q434 := q383 + q433
   have q435 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 70 (q434 + q428) q429 q11
     (HeckeWeil.Money.payLeft _ _ _ q428 _ q432)
   have q436 := HeckeWeil.Money.payLeft _ _ _ q394 _ (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q427 _ q390 q350
     (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q384 _ q426 q350
     (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q350)))
   have q440 := HeckeWeil.Money.payRight _ _ _ (q426 + HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 q350) _
     (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q386 q389 q351
     (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q351))
   have q441 := HeckeWeil.Money.payRight _ _ _ q434 _ (HeckeWeil.Money.payLeft _ _ _ q394 _ q440)
   let q442 := HeckeWeil.Money.scale 0 q351
   let q443 := q442 + q389
   have q444 := HeckeWeil.Money.payLeft _ _ _ q443 _ (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q384 _ q426 q350
     (@HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q350))
   have q445 := HeckeWeil.Money.payRight _ _ _ q434 _ (HeckeWeil.Money.payLeft _ _ _ q394 _ q444)
   let q447 := HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q382
   let q448 := q447 + q433
   let q449 := q427 + q443
   let q450 := q449 + q394
   let q451 := q448 + q450
   have q452 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q451 (q434 + q450) 1
     (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q434 _ _
     (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q383 q433 _
     (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q382 _ q95)))
   have q453 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q451 (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q382 + q433 + q450)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q448 _ q450 _
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q447 _ q433 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q382 _ q104)))
   have q455 := HeckeWeil.Money.payRight _ _ _ q449 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q43 q112 q393 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q42 _ q39 _
     (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q41 _ q209)))
   have q457 := HeckeWeil.Money.payRight _ _ _ q447 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q379 _ q423 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q378 _
     (@HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
   let q458 := q449 + (q393 + q112)
   have q460 := HeckeWeil.Money.payLeaf 0 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000 q16
   have q461 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q460
   have q462 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q461
   let q463 := HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1) + q378
   let q464 := q463 + q423
   have q465 := HeckeWeil.Money.payLeft _ _ _ q458 _ (HeckeWeil.Money.payLeft _ _ _ q464 _ q462)
   have q466 := HeckeWeil.Money.payRight _ _ _ q449 _
     (@HeckeWeil.Money.payLeft 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000 q393 _ q112 q35
     (@HeckeWeil.Money.payLeft 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000 q392 _ _ q35
     (@HeckeWeil.Money.payLeaf 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000 q35)))
   let q467 := q123 + q464
   have q471 := HeckeWeil.Money.payRight _ _ _ q427 _ (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q389 q442 q352
     (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q387 q388 q352
     (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q352)))
   let q472 := HeckeWeil.Money.scale 5104235503814076951950619111476523171839999999999999999999999999999999999999999999999999999999999954513094884210471834996862726165816101830656000 q35
   let q473 := q472 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q474 := q473 + q112
   have q475 := HeckeWeil.Money.payRight _ _ _ q467 _ (HeckeWeil.Money.payLeft _ _ _ q474 _ q471)
   have q476 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q351
   let q477 := HeckeWeil.Money.scale 0 q352
   let q478 := q477 + q388
   have q479 := HeckeWeil.Money.payRight _ _ _ q427 _ (HeckeWeil.Money.payLeft _ _ _ q478 _ q476)
   have q480 := HeckeWeil.Money.payRight _ _ _ q467 _ (HeckeWeil.Money.payLeft _ _ _ q474 _ q479)
   have q481 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q24
   have q482 := HeckeWeil.Money.payLeft _ _ _ (q386 + q478) _ (HeckeWeil.Money.payLeft _ _ _ q384 _ q481)
   have q483 := HeckeWeil.Money.payRight _ _ _ q467 _ (HeckeWeil.Money.payLeft _ _ _ q474 _ q482)
   have q485 := HeckeWeil.Money.payRight _ _ _ q385 _ (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q478 q386 q338
     (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q388 q477 q338
     (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q338)))
   have q486 := HeckeWeil.Money.payRight _ _ _ q467 _ (HeckeWeil.Money.payLeft _ _ _ q474 _ q485)
   have q487 := HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q352
   let q488 := HeckeWeil.Money.scale 0 q338
   have q489 := HeckeWeil.Money.payRight _ _ _ q386 _ (HeckeWeil.Money.payLeft _ _ _ q488 _ q487)
   have q490 := HeckeWeil.Money.payLeft _ _ _ q474 _ (HeckeWeil.Money.payRight _ _ _ q385 _ q489)
   let q491 := q140 + q464
   have q492 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q467 _ _ _
     (@HeckeWeil.Money.payLeft 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q123 q140 q464 _ q136))
     (HeckeWeil.Money.payRight _ _ _ q491 _ q490)
   have q494 := HeckeWeil.Money.payLeft _ _ _ q159 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q472 _ q157)
   let q495 := q385 + (q386 + (q387 + q488))
   have q496 := HeckeWeil.Money.payRight _ _ _ q491 _ (HeckeWeil.Money.payRight _ _ _ q495 _ q494)
   have q497 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q496 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q491 q40 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q474 q495 q40
     (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q159 q112 q473 q40 (HeckeWeil.Money.payRight _ _ _ q39 _ q165))))
   let q499 := q472 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q500 := q495 + (q499 + q195)
   let q501 := q199 + q464 + q500
   have q502 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q501 (q491 + q500) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 _ q491 _ _
     (@HeckeWeil.Money.payLeft 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000 q199 q140 q464 _ q193))
   let q503 := q205 + q464
   have q504 := HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q501 (q503 + q500) 1
     (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 _ _ q500 _
     (@HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 q199 q205 q464 _ (HeckeWeil.Money.payLeft _ _ _ q198 _ q203)))
   have q505 := HeckeWeil.Money.payRight _ _ _ q495 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q218 q499 q40 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q42 q194 q40
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q41 _ q40 q164)))
   have q509 := HeckeWeil.Money.payRight _ _ _ q495 _
     (@HeckeWeil.Money.payLeft 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000 _ q499 q218 q35
     (@HeckeWeil.Money.payLeft 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000 q392 q472 _ q35
     (@HeckeWeil.Money.payLeaf 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000 q35)))
   let q510 := q392 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q511 := q510 + q218
   let q512 := q495 + q511
   have q513 := HeckeWeil.Money.payLeft _ _ _ q512 _ (@HeckeWeil.Money.payRight 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000 q464 _ q205 q5
     (@HeckeWeil.Money.payRight 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000 q423 _ q463 q5
     (@HeckeWeil.Money.payLeft 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915328000 q47 q398 q422 q5 q376)))
   have q515 := HeckeWeil.Money.payLeaf 0 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915326267 q16
   have q516 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q515
   have q517 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q516
   have q518 := HeckeWeil.Money.payLeft _ _ _ (q463 + (q398 + q422)) _ q517
   let q520 := HeckeWeil.Money.scale 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915326267 q16
   let q521 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q520)
   have q522 := HeckeWeil.Money.payRight _ _ _ q521 _ (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q399 _ q463 q21
     (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q377 q422 q398 q21
     (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q22 q79 q10 q21 q259)))
   have q523 := HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880
     (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q524 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q520 _ q523)
   let q525 := q463 + q399
   have q526 := HeckeWeil.Money.payLeft _ _ _ q512 _ (HeckeWeil.Money.payLeft _ _ _ q525 _ q524)
   let q527 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q520) + q525
   have q528 := HeckeWeil.Money.payScale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 1 (q521 + q525 + q512) (q527 + q512) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q526
   have q529 := HeckeWeil.Money.payRight _ _ _ q385 _ (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 _ q389 q386 q338
     (@HeckeWeil.Money.payRight 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q488 q388 q387 q338
     (@HeckeWeil.Money.payLeaf 0 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999962094245736842059862497385605138180084858880 q338)))
   have q530 := HeckeWeil.Money.payRight _ _ _ q527 _ (HeckeWeil.Money.payLeft _ _ _ q511 _ q529)
   let q532 := HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q520
   let q533 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q532 + q525
   have q534 := HeckeWeil.Money.payRight _ _ _ q533 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q511 q391 q38 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q43 q218 q510 q38
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q39 q194 q42 q38 q168)))
   have q535 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q534 (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q533 _ _ _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q525 _
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q532 _ q241)))
   have q536 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999924188491473684119724994771210276360169717760 75482795759870253719299608918944551738015744 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q537 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q520 _ q536)
   let q538 := q391 + q511
   have q539 := HeckeWeil.Money.payLeft _ _ _ q538 _ (HeckeWeil.Money.payLeft _ _ _ q525 _ q537)
   let q540 := q527 + q538
   have q541 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q540
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000001179418683747972714364056389358508620906496 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q532 + q525 + q538) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q539
   have q542 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q535 (HeckeWeil.Money.payNeg _ _ _ _ q541)
   let q543 := q391 + (q510 + q43)
   have q544 := HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (q533 + q543) q540 q252 q542
   have q545 := HeckeWeil.Money.payLeaf 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915326267 1733 q16
   have q546 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ q545
   have q547 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q546
   have q548 := HeckeWeil.Money.payLeft _ _ _ q543 _ (HeckeWeil.Money.payLeft _ _ _ q525 _ q547)
   have q549 := HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log 1)
   have q550 := HeckeWeil.Money.payLeft _ _ _ q399 _ (HeckeWeil.Money.payLeft _ _ _ q378 _ q549)
   let q551 := HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504
     (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q381)
   have q552 := HeckeWeil.Money.payLeft _ _ _ q543 _ (HeckeWeil.Money.payRight _ _ _ q551 _ q550)
   have q553 := HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999999671287233554373444294380129220911907733504 1179418683747972714364056389358508620906496 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))
   have q554 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (HeckeWeil.Money.payLeft _ _ _ q381 _ q553)
   have q555 := HeckeWeil.Money.payLeft _ _ _ q543 _ (HeckeWeil.Money.payLeft _ _ _ q400 _ q554)
   have q556 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q551 + q400 + q543) (q401 + q543) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q555
   have q557 := HeckeWeil.Money.payRight _ _ _ q401 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q394 q391 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q510 q393 q43 _
     (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q392 _ q157)))
   have q558 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q566 := fun (q345 : q11 = q346 → q9 = q347 → q21 = q348 → q24 = q349 → q350 = HeckeWeil.Money.scale 70 q11 → q351 = -q350 → q35 = q16 → q352 = q353 → q338 = q354 → HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) → q35 ≤ q5 → 0 < q16 → q21 < q339 → 1 ≤ HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q355 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q252 ≤ q16)
     (q356 : q38 = log (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q40) (q357 : 0 < q16) (q358 : q338 = q354) (q359 : q352 = q353) (q360 : q35 ≤ q5) (q361 : q35 = q16) (q362 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q40) (q363 : HeckeWeil.Money.scale 10000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q364 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q365 : log 1 = 0) (q366 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q367 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q368 : q351 = -q350) (q369 : q350 = HeckeWeil.Money.scale 70 q11) (q370 : q24 = q349) (q371 : q21 = q348) (q372 : q9 = q347) (q373 : q11 = q346) (q374 : @LT.lt ℝ _ 0 1) => have q406 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q402
     (HeckeWeil.Money.payLeft _ _ _ q395 _ q405) (HeckeWeil.Money.flipEq _ _ q373) :); have q416 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q409 q415 (HeckeWeil.Money.weakenEq _ _ q372) :); have q420 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payNeg _ _ _ _ q418) (HeckeWeil.Money.payLeft _ _ _ q395 _ q419) (HeckeWeil.Money.flipEq _ _ q371) :); have q431 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q424 _ q421) q430
     (HeckeWeil.Money.weakenEq _ _ q370) :); have q437 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q435 (HeckeWeil.Money.payRight _ _ _ q434 _ q436) (HeckeWeil.Money.flipEq _ _ q369) :); have q438 := (HeckeWeil.Money.stepLL _ _ _ q420
     (HeckeWeil.Money.stepLL _ _ _ q431 q437) :); have q439 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q406 q416) q438 :); have q446 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q441 (HeckeWeil.Money.payNeg _ _ _ _ q445)
     (@HeckeWeil.Money.weakenEq q351 _ q368) :); have q454 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q452 q453 (@HeckeWeil.Money.flipEq _ _ q367) :); have q456 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q448 _ q450 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q447 _ q433 _
     (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q382 _ q104))) (HeckeWeil.Money.payRight _ _ _ q448 _ q455) (@HeckeWeil.Money.flipEq _ _ q366) :); have q459 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) (HeckeWeil.Money.payLeft _ _ _ q458 _ q457) (HeckeWeil.Money.flipEq _ _ q365) :); have q468 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q465
     (HeckeWeil.Money.payRight _ _ _ q467 _ q466) (HeckeWeil.Money.flipEq _ _ q361) :); have q469 := (HeckeWeil.Money.stepLL _ _ _ q456 (HeckeWeil.Money.stepLL _ _ _ q459 q468) :); have q470 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q446 q454) q469 :); have q484 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q475 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q480 q483) (HeckeWeil.Money.weakenEq _ _ q359) :);
     have q493 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q486 q492 (HeckeWeil.Money.weakenEq _ _ q358) :); have q498 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q497 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q491 q38
     (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q495 q38 (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q159 q195 _ q38 (HeckeWeil.Money.payLeft _ _ _ q158 _ q168))))
     (@HeckeWeil.Money.flipEq q38 _ q356) :); have q506 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q500 q503 _
     (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q495 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q195 q499 _ (HeckeWeil.Money.payRight _ _ _ q194 _ q210))))
     (HeckeWeil.Money.payRight _ _ _ q503 _ q505) q362 :); have q507 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q502 q504 q363) q506 :); have q508 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q484 q493) (HeckeWeil.Money.stepLT _ _ _ q498 q507) :); have q514 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q503 _ q509) q513 q360 :);
     have q519 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 2552117751907038475975309555738261585919999999999999999999999999999999999999999999999999999999999977256547442105235917498431363082908050915326267 _)
     (HeckeWeil.Money.payLeft _ _ _ q512 _ q518) q357 :); have q565 := (fun (q375 : q21 < q339) => have q531 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q512 _ q522)
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q528 q530) q375 :); have q559 := (q345 q373 q372 q371 q370 q369 q368 q361 q359 q358 q364 q360 q357 q375 :); have q560 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _
     (HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q558 2) q374 q559 :); have q561 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q552
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q556 q557) q560 :); have q562 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q544 q548 q355) q561 :); have q563 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.stepLT _ _ _ q514 q519) (HeckeWeil.Money.stepTL _ _ _ q531 q562) :); have q564 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q439 q470) (HeckeWeil.Money.stepTT _ _ _ q508 q563) :);
     (HeckeWeil.Money.crash _ q564 :) :); (HeckeWeil.Money.refuteLt _ _ q565 :)
   let q581 := HeckeWeil.Money.scale 8862 q9
   have q582 := HeckeWeil.Money.payLeft _ _ _ q581 _ (HeckeWeil.Money.payLeaf 0 5317200 q5)
   let q583 := HeckeWeil.Money.scale 620340 q11
   let q584 := HeckeWeil.Money.scale 5317200 q16
   let q585 := HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q584
   let q586 := HeckeWeil.Money.scale 6931 1 + q585
   have q587 := HeckeWeil.Money.payRight _ _ _ q586 _ (HeckeWeil.Money.payRight _ _ _ q583 _ q582)
   let q588 := HeckeWeil.Money.scale 8862 q21
   let q589 := HeckeWeil.Money.scale 8862 q24
   let q590 := HeckeWeil.Money.scale 8862 q350
   let q591 := q589 + q590
   let q592 := q588 + q591
   let q593 := HeckeWeil.Money.scale 8862 q351
   let q594 := HeckeWeil.Money.scale 8862 q352
   let q595 := q593 + q594
   let q596 := HeckeWeil.Money.scale 8862 q338
   let q597 := HeckeWeil.Money.scale 5317200 q35
   let q598 := q596 + q597
   let q599 := q595 + q598
   let q600 := q592 + q599
   let q601 := q47 + q581
   let q602 := q583 + q601
   let q603 := q586 + q602
   let q604 := q583 + (HeckeWeil.Money.scale 5317200 q5 + q581)
   have q605 := HeckeWeil.Money.payScale 53172 100 (q603 + q600) (q586 + q604 + q600) q5 (HeckeWeil.Money.payLeft _ _ _ q600 _ q587)
   have q606 := HeckeWeil.Money.payLeft _ _ _ q600 _ (@HeckeWeil.Money.payRight 53172 q602 _ q586 q11 (@HeckeWeil.Money.payLeft 53172 q583 _ q601 q11 (@HeckeWeil.Money.payLeaf 620340 53172 q11)))
   have q608 := HeckeWeil.Money.payRight _ _ _ q47 _ (HeckeWeil.Money.payLeaf 0 8862 q9)
   have q609 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 673512 q11) _ q608
   have q610 := HeckeWeil.Money.payLeft _ _ _ q600 _ (HeckeWeil.Money.payRight _ _ _ q586 _ q609)
   have q611 := HeckeWeil.Money.payLeft _ _ _ q600 _ (@HeckeWeil.Money.payRight 265860 _ _ q586 q11 (@HeckeWeil.Money.payLeft 265860 _ _ q64 q11 (@HeckeWeil.Money.payLeaf 673512 265860 q11)))
   let q612 := HeckeWeil.Money.scale 939372 q11
   have q613 := HeckeWeil.Money.payScale 8862 30 (q586 + (HeckeWeil.Money.scale 673512 q11 + q64) + q600) (q586 + (q612 + q64) + q600) q11 q611
   have q615 := HeckeWeil.Money.payRight 8862 (q612 + q64) (q612 + q601) q586 q9 (HeckeWeil.Money.payRight _ _ _ q612 _ q608)
   have q616 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q600 _ q615)
   let q617 := q586 + (q612 + q601)
   have q618 := HeckeWeil.Money.payRight _ _ _ q617 _ (@HeckeWeil.Money.payLeft 8862 q592 _ q599 q21 (@HeckeWeil.Money.payLeft 8862 q588 _ q591 q21 (@HeckeWeil.Money.payLeaf 8862 8862 q21)))
   have q621 := HeckeWeil.Money.payLeft _ _ _ q590 _ (HeckeWeil.Money.payLeaf 0 8862 q24)
   let q622 := HeckeWeil.Money.scale 17724 q21
   have q623 := HeckeWeil.Money.payLeft _ _ _ q599 _ (HeckeWeil.Money.payRight _ _ _ q622 _ q621)
   let q624 := q622 + (q426 + q590)
   let q625 := q624 + q599
   have q626 := HeckeWeil.Money.payLeft _ _ _ q625 _ (@HeckeWeil.Money.payRight 301308 _ _ q586 q11 (@HeckeWeil.Money.payLeft 301308 q612 _ q601 q11 (@HeckeWeil.Money.payLeaf 939372 301308 q11)))
   let q627 := q586 + (HeckeWeil.Money.scale 1240680 q11 + q601) + q625
   have q628 := HeckeWeil.Money.payScale 8862 34 (q617 + q625) q627 q11 q626
   have q630 := HeckeWeil.Money.payLeft _ _ _ q625 _ (@HeckeWeil.Money.payRight 620340 q602 _ q586 q11 (@HeckeWeil.Money.payLeft 620340 q583 _ q601 q11 (@HeckeWeil.Money.payLeaf 620340 620340 q11)))
   have q631 := HeckeWeil.Money.payScale 8862 70 (q603 + q625) q627 q11 q630
   have q632 := HeckeWeil.Money.payLeft _ _ _ q599 _ (@HeckeWeil.Money.payRight 8862 _ _ q622 q350 (@HeckeWeil.Money.payRight 8862 q590 _ q426 q350 (@HeckeWeil.Money.payLeaf 8862 8862 q350)))
   have q634 := HeckeWeil.Money.payRight _ _ _ (q622 + (q426 + HeckeWeil.Money.scale 17724 q350)) _ (@HeckeWeil.Money.payLeft 8862 _ q595 q598 q351 (@HeckeWeil.Money.payLeft 8862 q442 q593 q594 q351 (@HeckeWeil.Money.payLeaf 0 8862 q351)))
   let q635 := q442 + q594
   let q636 := q635 + q598
   have q637 := HeckeWeil.Money.payLeft _ _ _ q636 _ (@HeckeWeil.Money.payRight 8862 _ _ q622 q350 (@HeckeWeil.Money.payRight 8862 q590 _ q426 q350 (@HeckeWeil.Money.payLeaf 8862 8862 q350)))
   have q638 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q603 _ q637)
   have q640 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 5317200 q16)
   have q641 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q640
   have q642 := HeckeWeil.Money.payLeft _ _ _ (q624 + q636) _ (HeckeWeil.Money.payLeft _ _ _ q602 _ q641)
   have q643 := HeckeWeil.Money.payRight _ _ _ q635 _ (@HeckeWeil.Money.payRight 5317200 q597 _ q596 q35 (@HeckeWeil.Money.payLeaf 5317200 5317200 q35))
   let q644 := HeckeWeil.Money.scale 6931 1 + (HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q122) + q602
   have q645 := HeckeWeil.Money.payRight _ _ _ q644 _ (HeckeWeil.Money.payRight _ _ _ q624 _ q643)
   have q648 := HeckeWeil.Money.payRight _ _ _ q442 _ (HeckeWeil.Money.payLeaf 0 8862 q352)
   let q649 := HeckeWeil.Money.scale 10634400 q35
   let q650 := q596 + q649
   have q651 := HeckeWeil.Money.payRight _ _ _ q624 _ (HeckeWeil.Money.payLeft _ _ _ q650 _ q648)
   have q652 := HeckeWeil.Money.payLeft _ _ _ q477 _ (HeckeWeil.Money.payLeaf 0 8862 q351)
   have q653 := HeckeWeil.Money.payRight _ _ _ q624 _ (HeckeWeil.Money.payLeft _ _ _ q650 _ q652)
   have q654 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q644 _ q653) (@HeckeWeil.Money.payRight 8862 _ _ q644 q24 (@HeckeWeil.Money.payLeft 8862 q624 _ _ q24 (HeckeWeil.Money.payRight _ _ _ q622 _ q621)))
   have q656 := HeckeWeil.Money.payLeft _ _ _ q649 _ (HeckeWeil.Money.payLeaf 0 8862 q338)
   let q657 := q593 + q477
   let q658 := q622 + q591
   have q659 := HeckeWeil.Money.payRight _ _ _ q658 _ (HeckeWeil.Money.payRight _ _ _ q657 _ q656)
   have q660 := HeckeWeil.Money.payLeaf 27724 8862 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q661 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q660)
   let q662 := q488 + q649
   have q663 := HeckeWeil.Money.payLeft _ _ _ (q658 + (q657 + q662)) _ (HeckeWeil.Money.payLeft _ _ _ q602 _ q661)
   let q664 := HeckeWeil.Money.scale 36586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q122
   let q665 := HeckeWeil.Money.scale 6931 1 + q664 + q602
   have q666 := HeckeWeil.Money.payRight _ _ _ q665 _ (@HeckeWeil.Money.payRight 8862 _ _ q658 q352 (@HeckeWeil.Money.payLeft 8862 q657 q595 q662 q352 (@HeckeWeil.Money.payRight 8862 q477 q594 q593 q352
     (HeckeWeil.Money.payLeaf 0 8862 q352))))
   have q668 := HeckeWeil.Money.payLeft _ _ _ q664 _ (HeckeWeil.Money.payLeaf 0 6931 1)
   let q669 := q658 + (q595 + q662)
   have q670 := HeckeWeil.Money.payLeft _ _ _ q669 _ (HeckeWeil.Money.payLeft _ _ _ q602 _ q668)
   let q671 := HeckeWeil.Money.scale 0 1 + q664 + q602 + q669
   have q672 := HeckeWeil.Money.payScale 1 6931 q671 (q665 + q669) 1 q670
   have q673 := HeckeWeil.Money.payLeaf 36586 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q674 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q122 _ q673)
   have q675 := HeckeWeil.Money.payLeft _ _ _ q669 _ (HeckeWeil.Money.payLeft _ _ _ q602 _ q674)
   let q676 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 46586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q122)
   let q677 := q676 + q602
   have q678 := HeckeWeil.Money.payScale 1 10000 q671 (q677 + q669) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q675
   have q680 := HeckeWeil.Money.payRight _ _ _ q658 _ (@HeckeWeil.Money.payRight 5317200 _ q662 q595 q35 (@HeckeWeil.Money.payRight 5317200 q597 q649 q488 q35 (@HeckeWeil.Money.payLeaf 5317200 5317200 q35)))
   let q682 := q595 + (q488 + q597)
   let q683 := q658 + q682
   have q684 := HeckeWeil.Money.payLeft _ _ _ q683 _ (@HeckeWeil.Money.payLeft 5317200 q676 _ q604 q16 (@HeckeWeil.Money.payRight 5317200 _ _ _ q16 (@HeckeWeil.Money.payRight 5317200 q122 q584 _ q16
     (HeckeWeil.Money.payLeaf 0 5317200 q16))))
   have q686 := HeckeWeil.Money.payLeft _ _ _ q591 _ (HeckeWeil.Money.payLeaf 8862 8862 q21)
   let q687 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 46586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q584) + q604
   have q688 := HeckeWeil.Money.payRight _ _ _ q687 _ (HeckeWeil.Money.payLeft _ _ _ q682 _ q686)
   have q689 := HeckeWeil.Money.payLeaf 46586 8862 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q690 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q584 _ q689)
   let q691 := q592 + q682
   have q692 := HeckeWeil.Money.payLeft _ _ _ q691 _ (HeckeWeil.Money.payLeft _ _ _ q604 _ q690)
   let q693 := HeckeWeil.Money.scale 0 1 + (HeckeWeil.Money.scale 55448 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q584) + q604
   have q694 := HeckeWeil.Money.payScale 8862 1 (q687 + q691) (q693 + q691) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q692
   have q695 := HeckeWeil.Money.payRight _ _ _ q592 _ (@HeckeWeil.Money.payRight 8862 _ q598 q595 q338 (@HeckeWeil.Money.payLeft 8862 q488 q596 q597 q338 (HeckeWeil.Money.payLeaf 0 8862 q338)))
   have q696 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q694 (HeckeWeil.Money.payRight _ _ _ q693 _ q695)
   have q697 := HeckeWeil.Money.payLeaf 27724 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q698 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 1) _ (HeckeWeil.Money.payLeft _ _ _ q584 _ q697)
   have q699 := HeckeWeil.Money.payLeft _ _ _ q600 _ (HeckeWeil.Money.payLeft _ _ _ q604 _ q698)
   have q700 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + q585 + q604 + q600) (q693 + q600) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q699
   have q707 := fun (q567 : q11 = q346) (q568 : q9 = q347) (q569 : q21 = q348) (q570 : q24 = q349) (q571 : q350 = HeckeWeil.Money.scale 70 q11) (q572 : q351 = -q350) (q573 : q35 = q16) (q574 : q352 = q353) (q575 : q338 = q354)
     (q576 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q577 : q35 ≤ q5) (q578 : 0 < q16) (q579 : q21 < q339) => have q607 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q605 q606
     (HeckeWeil.Money.flipEq _ _ q567) :); have q614 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q610 q613 (HeckeWeil.Money.weakenEq _ _ q568) :); have q619 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q616 q618 (HeckeWeil.Money.flipEq _ _ q569) :);
     have q620 := (HeckeWeil.Money.stepLL _ _ _ q607 (HeckeWeil.Money.stepLL _ _ _ q614 q619) :); have q629 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q617 _ q623) q628 (HeckeWeil.Money.weakenEq _ _ q570) :);
     have q633 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q631 (HeckeWeil.Money.payRight _ _ _ q603 _ q632) (HeckeWeil.Money.flipEq _ _ q571) :); have q639 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q603 _ q634) q638
     (@HeckeWeil.Money.weakenEq q351 _ q572) :); have q646 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q642 q645 (HeckeWeil.Money.flipEq _ _ q573) :); have q647 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q629 q633)
     (HeckeWeil.Money.stepLL _ _ _ q639 q646) :); have q655 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q644 _ q651) q654 (HeckeWeil.Money.weakenEq _ _ q574) :); have q667 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q644 _ q659) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q663 q666) (HeckeWeil.Money.weakenEq _ _ q575) :); have q679 := (HeckeWeil.Money.stepLT _ _ _ q667 (HeckeWeil.Money.payLt _ _ _ _ _ _ q672 q678 q576) :);
     have q681 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q677 _ q680) (@HeckeWeil.Money.payLeft 5317200 q677 _ _ q5 (@HeckeWeil.Money.payRight 5317200 q602 q604 q676 q5
     (HeckeWeil.Money.payRight _ _ _ q583 _ q582))) q577 :); have q685 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payZero 5317200 _) q684 q578 :); have q706 := (fun (q580 : HeckeWeil.Money.scale 4 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q701 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q700 (@HeckeWeil.Money.payLeft 6931 _ _ q600 _ (@HeckeWeil.Money.payLeft 6931 _ q586 q604 _ (@HeckeWeil.Money.payLeft 6931 _ _ q585 _
     (HeckeWeil.Money.payLeaf 0 6931 1)))) q580 :); have q702 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q688 q696 q579) q701 :); have q703 := (HeckeWeil.Money.stepTT _ _ _
     (HeckeWeil.Money.stepLT _ _ _ q681 q685) q702 :); have q704 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q655 q679) q703 :); have q705 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.stepLL _ _ _ q620 q647) q704 :);
     (HeckeWeil.Money.crash _ q705 :) :); (HeckeWeil.Money.refuteLt _ _ q706 :)
   have q708 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q288) (HeckeWeil.Money.DB.evenPos _ 70 q285)
   have q709 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.scaleSame 1 0 q290) (HeckeWeil.Money.DB.mulPP _ _ q708 q284)
   have q710 := HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.DB.mulPP _ _ q708 q284)
   have q711 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q712 := HeckeWeil.Money.protectCut _ q566 (HeckeWeil.Money.protectCut _ q707) (@HeckeWeil.Money.Bridge.tangent _ q16 q38 (@HeckeWeil.Money.Bridge.right q16) 128 q189) (HeckeWeil.Money.DB.mulLogP _ _ q189) q189
     (HeckeWeil.Money.DB.mulLogP _ _ q709) q710 q226 (HeckeWeil.Money.DB.rpLog _ _ _ q125 q126) (@HeckeWeil.Money.DB.logPosLe _ q15 (@exp_pos _) q188) HeckeWeil.Money.LogConst.upper HeckeWeil.Money.LogConst.lower log_one (@log_exp _) q711
     (log_inv q288) (HeckeWeil.Money.DB.powLog q7 70) (HeckeWeil.Money.DB.powLog q7 34) (log_inv q8) (HeckeWeil.Money.DB.powLog q7 30) (HeckeWeil.Money.DB.powLog q4 100) HeckeWeil.Money.DB.onePos
   have q716 := HeckeWeil.Money.payLeft _ _ _ q51 _ (@HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ _ q12 _ q549)
   let q717 := q34 + q250
   have q718 := HeckeWeil.Money.payLeft _ _ _ q717 _ (HeckeWeil.Money.payRight _ _ _ q267 _ q716)
   have q719 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + HeckeWeil.Money.scale 589709341873986357182028194679254310453248
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ (@HeckeWeil.Money.payLeft 1179418683747972714364056389358508620906496 _ _ q17 _ q553)
   have q720 := HeckeWeil.Money.payLeft _ _ _ q717 _ (HeckeWeil.Money.payLeft _ _ _ q52 _ q719)
   have q721 := HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 2 (q267 + q52 + q717) (q53 + q717) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q720
   have q722 := HeckeWeil.Money.payLeft _ _ _ q43 _ (@HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q36 _ q157)
   have q723 := HeckeWeil.Money.payRight _ _ _ q53 _ (HeckeWeil.Money.payRight _ _ _ q34 _ q722)
   let q736 := HeckeWeil.Money.scale 301308 q11
   have q737 := HeckeWeil.Money.payRight _ _ _ q736 _ (HeckeWeil.Money.payLeaf 0 3544800 q5)
   let q738 := HeckeWeil.Money.scale 3544800 q16
   have q739 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q738 _ q737)
   let q740 := q588 + q589
   let q741 := q581 + q740
   let q742 := HeckeWeil.Money.scale 8862 q28
   let q743 := HeckeWeil.Money.scale 3544800 q35
   let q744 := HeckeWeil.Money.scale 8862 q31 + q743
   let q745 := q742 + q744
   let q746 := q741 + q745
   let q747 := q736 + q47
   let q748 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q738 + q747)
   let q749 := q736 + HeckeWeil.Money.scale 3544800 q5
   let q750 := q738 + q749
   have q751 := HeckeWeil.Money.payScale 35448 100 (q748 + q746) (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q750 + q746) q5 (HeckeWeil.Money.payLeft _ _ _ q746 _ q739)
   have q752 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payRight 35448 q747 _ q738 q11
     (@HeckeWeil.Money.payLeft 35448 q736 _ q47 q11 (@HeckeWeil.Money.payLeaf 301308 35448 q11)))
   have q754 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payRight 265860 _ _ q738 q11
     (@HeckeWeil.Money.payLeft 265860 _ _ q47 q11 (@HeckeWeil.Money.payLeaf 336756 265860 q11)))
   let q755 := q63 + q740 + q745
   let q756 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q738 + (HeckeWeil.Money.scale 336756 q11 + q47))
   let q757 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q738 + (HeckeWeil.Money.scale 602616 q11 + q47))
   have q758 := HeckeWeil.Money.payScale 8862 30 (q756 + q755) (q757 + q755) q11 (HeckeWeil.Money.payLeft _ _ _ q755 _ q754)
   have q760 := HeckeWeil.Money.payRight _ _ _ q757 _ (@HeckeWeil.Money.payLeft 8862 _ q741 q745 q9 (@HeckeWeil.Money.payLeft 8862 q63 q581 q740 q9 (HeckeWeil.Money.payLeaf 0 8862 q9)))
   have q761 := HeckeWeil.Money.payRight _ _ _ q757 _ (@HeckeWeil.Money.payLeft 8862 q741 _ q745 q21 (@HeckeWeil.Money.payRight 8862 q740 _ q581 q21 (@HeckeWeil.Money.payLeft 8862 q588 q622 q589 q21
     (HeckeWeil.Money.payLeaf 8862 8862 q21))))
   have q764 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (@HeckeWeil.Money.payRight 301308 q747 _ q738 q11
     (@HeckeWeil.Money.payLeft 301308 q736 _ q47 q11 (@HeckeWeil.Money.payLeaf 301308 301308 q11)))
   let q765 := q581 + (q622 + q589)
   let q766 := q765 + q745
   have q767 := HeckeWeil.Money.payScale 8862 34 (q748 + q766) (q757 + q766) q11 (HeckeWeil.Money.payLeft _ _ _ q766 _ q764)
   have q768 := HeckeWeil.Money.payLeft _ _ _ q745 _ (@HeckeWeil.Money.payRight 8862 _ _ q581 q24 (@HeckeWeil.Money.payRight 8862 q589 _ q622 q24 (@HeckeWeil.Money.payLeaf 8862 8862 q24)))
   have q770 := HeckeWeil.Money.payLeft _ _ _ q744 _ (HeckeWeil.Money.payLeaf 0 8862 q28)
   have q771 := HeckeWeil.Money.payRight _ _ _ (q581 + (q622 + HeckeWeil.Money.scale 17724 q24)) _ q770
   let q772 := q89 + q744
   have q773 := HeckeWeil.Money.payLeft _ _ _ q772 _ (@HeckeWeil.Money.payRight 8862 _ _ q581 q24 (@HeckeWeil.Money.payRight 8862 q589 _ q622 q24 (@HeckeWeil.Money.payLeaf 8862 8862 q24)))
   have q774 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q748 _ q773)
   have q776 := HeckeWeil.Money.payLeft _ _ _ q747 _ (HeckeWeil.Money.payLeaf 0 3544800 q16)
   have q777 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q776
   have q778 := HeckeWeil.Money.payLeft _ _ _ (q765 + q772) _ q777
   have q779 := HeckeWeil.Money.payRight _ _ _ q765 _ (@HeckeWeil.Money.payRight 3544800 q744 _ q89 q35 (@HeckeWeil.Money.payRight 3544800 q743 _ _ q35 (@HeckeWeil.Money.payLeaf 3544800 3544800 q35)))
   let q780 := q122 + q747
   let q781 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q780
   let q784 := HeckeWeil.Money.scale 7089600 q35
   have q785 := HeckeWeil.Money.payLeft _ _ _ q784 _ (HeckeWeil.Money.payLeaf 0 8862 q31)
   have q786 := HeckeWeil.Money.payRight _ _ _ q765 _ (HeckeWeil.Money.payRight _ _ _ q89 _ q785)
   have q787 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ q660
   let q788 := q137 + q784
   have q789 := HeckeWeil.Money.payLeft _ _ _ (q765 + (q89 + q788)) _ (HeckeWeil.Money.payLeft _ _ _ q780 _ q787)
   let q790 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 36586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q780
   have q791 := HeckeWeil.Money.payRight _ _ _ q790 _ (@HeckeWeil.Money.payRight 8862 _ _ q765 q28 (@HeckeWeil.Money.payLeft 8862 q89 q742 q788 q28 (HeckeWeil.Money.payLeaf 0 8862 q28)))
   let q793 := q765 + (q742 + q788)
   let q794 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 36586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q780 + q793
   have q795 := HeckeWeil.Money.payScale 1 6931 q794 (q790 + q793) 1 (@HeckeWeil.Money.payLeft 6931 _ q790 _ _ (@HeckeWeil.Money.payLeft 6931 _ _ q780 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (HeckeWeil.Money.payLeaf 0 6931 1))))
   let q796 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 46586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q780
   have q797 := HeckeWeil.Money.payScale 1 10000 q794 (q796 + q793) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payLeft 10000 _ _ q793 _ (@HeckeWeil.Money.payLeft 10000 _ _ q780 _
     (@HeckeWeil.Money.payRight 10000 _ _ _ _ q673)))
   have q798 := HeckeWeil.Money.payRight _ _ _ q765 _ (@HeckeWeil.Money.payRight 3544800 _ q788 q742 q35 (@HeckeWeil.Money.payRight 3544800 q743 q784 q137 q35 (@HeckeWeil.Money.payLeaf 3544800 3544800 q35)))
   let q801 := q742 + (q137 + q743)
   let q802 := q765 + q801
   have q803 := HeckeWeil.Money.payZero 3544800 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 46586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + (q122 + q749) + q802)
   have q804 := HeckeWeil.Money.payLeft _ _ _ q749 _ (HeckeWeil.Money.payLeaf 0 3544800 q16)
   have q805 := HeckeWeil.Money.payRight 3544800 (q122 + q749) q750 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 46586 (log (HeckeWeil.Money.NormLemma.qp 1 0))) q16 q804
   have q807 := HeckeWeil.Money.payLeft _ _ _ q801 _ (@HeckeWeil.Money.payRight 8862 q740 _ q581 q21 (@HeckeWeil.Money.payLeft 8862 q588 q622 q589 q21 (HeckeWeil.Money.payLeaf 8862 8862 q21)))
   let q808 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 46586 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q750
   let q809 := q741 + q801
   let q810 := HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 55448 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q750
   have q811 := HeckeWeil.Money.payScale 8862 1 (q808 + q809) (q810 + q809) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payLeft 8862 q808 _ _ _ (@HeckeWeil.Money.payLeft 8862 _ _ q750 _
     (@HeckeWeil.Money.payRight 8862 _ _ _ _ q689)))
   have q812 := HeckeWeil.Money.payRight _ _ _ q741 _ (@HeckeWeil.Money.payRight 8862 _ q744 q742 q31 (@HeckeWeil.Money.payLeft 8862 q137 _ q743 q31 (HeckeWeil.Money.payLeaf 0 8862 q31)))
   have q813 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q811 (HeckeWeil.Money.payRight _ _ _ q810 _ q812)
   have q815 := HeckeWeil.Money.payScale 6931 4 (HeckeWeil.Money.scale 0 1 + HeckeWeil.Money.scale 27724 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q750 + q746) (q810 + q746) (log (HeckeWeil.Money.NormLemma.qp 1 0))
     (@HeckeWeil.Money.payLeft 27724 _ q810 q746 _ (@HeckeWeil.Money.payLeft 27724 _ _ q750 _ (@HeckeWeil.Money.payRight 27724 _ _ _ _ q697)))
   have q821 := fun (q724 : q11 = q346) (q725 : q9 = q347) (q726 : q21 = q348) (q727 : q24 = q349) (q728 : q28 = -q24) (q729 : q35 = q16) (q730 : q31 = log (HeckeWeil.Money.NormLemma.qp 1 0) + q28)
     (q731 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q732 : q35 ≤ q5) (q733 : 0 < q16) (q734 : q21 < HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q31) =>
     have q753 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q751 (HeckeWeil.Money.payLeft _ _ _ q746 _ q752) (HeckeWeil.Money.flipEq _ _ q724) :); have q759 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payRight 8862 _ q746 _ q9
     (@HeckeWeil.Money.payLeft 8862 _ q741 q745 q9 (@HeckeWeil.Money.payLeft 8862 q63 q581 q740 q9 (HeckeWeil.Money.payLeaf 0 8862 q9)))) q758 (HeckeWeil.Money.weakenEq _ _ q725) :); have q762 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payNeg _ _ _ _ q760) q761 (HeckeWeil.Money.flipEq _ _ q726) :); have q763 := (HeckeWeil.Money.stepLL _ _ _ q753 (HeckeWeil.Money.stepLL _ _ _ q759 q762) :); have q769 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q767
     (HeckeWeil.Money.payRight _ _ _ q748 _ q768) (HeckeWeil.Money.flipEq _ _ q727) :); have q775 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q748 _ q771) q774 (@HeckeWeil.Money.weakenEq q28 _ q728) :);
     have q782 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q778 (HeckeWeil.Money.payRight _ _ _ q781 _ q779) (HeckeWeil.Money.flipEq _ _ q729) :); have q783 := (HeckeWeil.Money.stepLL _ _ _ q769 (HeckeWeil.Money.stepLL _ _ _ q775 q782) :);
     have q792 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q781 _ q786) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q789 q791) (@HeckeWeil.Money.weakenEq q31 _ q730) :); have q799 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q796 _ q798) (@HeckeWeil.Money.payLeft 3544800 q796 _ _ q5 (@HeckeWeil.Money.payRight 3544800 q780 _ _ q5 (@HeckeWeil.Money.payRight 3544800 q747 q749 q122 q5 q737))) q732 :);
     have q800 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q795 q797 q731) q799 :); have q806 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q803 (HeckeWeil.Money.payLeft _ _ _ q802 _ q805) q733 :);
     have q814 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q808 _ q807) q813 q734 :); have q820 := (fun (q735 : HeckeWeil.Money.scale 4 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
     have q816 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q815 (@HeckeWeil.Money.payLeft 6931 _ _ q746 _ (@HeckeWeil.Money.payLeft 6931 _ _ q750 _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (HeckeWeil.Money.payLeaf 0 6931 1)))) q735 :);
     have q817 := (HeckeWeil.Money.stepTT _ _ _ q806 (HeckeWeil.Money.stepTT _ _ _ q814 q816) :); have q818 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q792 q800) q817 :); have q819 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q763 q783) q818 :); (HeckeWeil.Money.crash _ q819 :) :); (HeckeWeil.Money.refuteLt _ _ q820 :)
   have q828 := fun (q1 : ¬2 * q3 + 2 / q3 * (1 / Param.P p ^ 70) ≤ 1 / Param.P p ^ 30) => have q336 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q335 q1) :); have q713 := (HeckeWeil.Money.protectCut _ q321
     (HeckeWeil.Money.NormLemma.rr q292) q336 (HeckeWeil.Money.protectCut _ q344 q712 q286) :); have q714 := (HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right q20) _ q297 _ (@HeckeWeil.Money.Bridge.dyadic _ q30 q31
     (@HeckeWeil.Money.Bridge.right q30) 1) q286 q713 :); have q715 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q262 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q269 q272) q714 :); have q822 := (HeckeWeil.Money.protectCut _ q821
     (HeckeWeil.Money.DB.powLog q4 100) (HeckeWeil.Money.DB.powLog q7 30) (log_inv q8) (HeckeWeil.Money.DB.powLog q7 34) (log_inv q23) (HeckeWeil.Money.DB.rpLog _ _ _ q125 q126)
     (HeckeWeil.Money.DB.mulLogP _ _ q154) HeckeWeil.Money.LogConst.lower q226 q189 q714 :); have q823 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 4 (log
     (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q558 2) HeckeWeil.Money.DB.onePos q822 :); have q824 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q718 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q721 q723) q823 :);
     have q825 := (HeckeWeil.Money.stepLT _ _ _ q258 (HeckeWeil.Money.stepTL _ _ _ q715 q824) :); have q826 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q227 q235) q825 :); have q827 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q86 q130) (HeckeWeil.Money.stepTT _ _ _ q215 q826) :); (HeckeWeil.Money.crash _ q827 :)
   exact Classical.byContradiction q828)

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
