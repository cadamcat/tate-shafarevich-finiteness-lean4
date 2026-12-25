-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Budget.Minimum

/-!
## Passing the multiscale budget to the tangent

Over the bounded threshold window, convergence of the excess is
uniform and the integral of minimum regret therefore enters the
second-order gain. This gives small total budgets both for guessing and
for regret (at each dyadic scale and each probe).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal.Frame
open MeasureTheory
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L} (r : Frame D) (n : ℕ)

/-- Integrated regret on the window. -/
def bill (c : ℝ) := ∫ z in Set.Icc (-(2*M p)) (2*M p), r.q n c z

lemma bill_nn {c} (hc : 0 < c) : 0 ≤ r.bill n c :=
  integral_nonneg (r.q_nn n hc)

lemma lim_gain {c} (hc : 0 < c) :
    Tendsto (fun b => b.gain n (b.t*c)) r.u (𝓝 (r.baseline + K p * r.bill n c)) := by
  refine (r.lim_free hc).add (Tendsto.const_mul _ ?_)
  let s := Set.Icc (-(2*M p)) (2*M p)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let d := ε / (volume.real s + 1)
  have dp : 0 < d := by unfold d; positivity
  have h : ∀ᶠ b in r.u, ∀ z ∈ s, dist (b.excess n (b.t*c) z) (r.q n c z) < d := by
    refine ultra_uniform isCompact_Icc fun _ _ z _ hz => ?_
    have e := (r.lim_excess n hc hz).dist (((r.q_cont n hc).tendsto _).comp hz)
    rw [dist_self] at e
    exact e.eventually (gt_mem_nhds dp)
  filter_upwards [h] with b hb
  rw [bill, dist_eq_norm, ← integral_sub
    (b.excess_int n (mul_pos b.pos hc)).integrableOn
    ((r.q_cont n hc).continuousOn.integrableOn_compact isCompact_Icc)]
  refine (norm_setIntegral_le_of_norm_le_const (C := d)
    (s := s) isCompact_Icc.measure_lt_top (fun z hz => ?_)).trans_lt ?_
  · rw [← dist_eq_norm]
    exact (hb z hz).le
  · refine (mul_lt_mul_of_pos_left (lt_add_of_pos_right _ zero_lt_one) dp).trans_eq ?_
    exact div_mul_cancel₀ _ (by positivity)

theorem bill_budget :
    ∀ᶠ b in r.u,
      K p * (𝔼 k : Scales p, r.bill n (scale k)) + b.aux b.I ≤ 5 * δ p := by
  have step (c) (hc : 0 < c) :
      ∀ᶠ b in r.u, (1/2 - 2*δ p) + K p * r.bill n c ≤
        ((b.test n (b.t*c)).value b.I - b.X.game.value b.I) / (b.t*c)^2 := by
    have h : Tendsto (fun b => b.t^3) r.u (𝓝 0) := by simpa using r.lim.pow 3
    filter_upwards [
      (r.lim_gain n hc).eventually (le_mem_nhds (add_lt_add_left
        (show 1/2 - 2*δ p < r.baseline by linarith [r.baseline_ge, δ_pos p]) _)),
      h.eventually (ge_mem_nhds (mul_pos hc (M_pos p)))]
      with b hb ht
    refine hb.trans (b.gain_le n (mul_pos b.pos hc) ?_)
    rw [mul_assoc, show b.t^4 = b.t * b.t^3 by ring]
    exact mul_le_mul_of_nonneg_left ht b.pos.le
  filter_upwards [eventually_all.mpr (fun k : Scales p => step _ (scale_pos k))]
    with b hb
  have e := (add_le_add_left (avg_le hb) (b.aux b.I)).trans_lt (b.pays n)
  have := δ_pos p
  replace e := e.trans_le (mul_le_of_le_one_right (by positivity) b.value_le)
  rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect] at e
  linarith

lemma aux_small : ∀ᶠ b in r.u, b.aux b.I ≤ 5 * δ p :=
  (r.bill_budget 0).mono fun _ hb => le_of_add_le_of_nonneg_right hb
    (mul_nonneg (K_pos p).le (avg_nn fun k => r.bill_nn _ (scale_pos k)))

lemma bill_small (k : Scales p) : r.bill n (scale k) ≤ 1 / p.P^850 := by
  obtain ⟨b,hb⟩ := (r.bill_budget n).exists
  have h := (le_div_iff₀' (K_pos p)).mpr
    (le_of_add_le_of_nonneg_left hb (b.budget.nn _))
  refine (single_le_avg (fun i : Scales p => r.bill_nn n (scale_pos i)) k).trans
    ((mul_le_mul_of_nonneg_left h (N_pos _).le).trans ?_)
  simp only [N, Scales, Fintype.card_fin, Nat.cast_add, Nat.cast_one]
  (set_option backward.isDefEq.respectTransparency false in
   have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 3)
   let q3 := (Nat.cast (steps p) + 1) * (5 * δ p / K p)
   let q4 : ℝ := Nat.cast p.t
   let q5 := log (HeckeWeil.Money.NormLemma.qp 1 0) * q4
   let q6 := log q5
   let q7 := HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000 q6
   let q8 := HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q7
   let q9 := log q4
   let q10 := HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000 q9
   let q11 := q10 + HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000 (log (rexp (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q12 := q8 + q11
   let q13 : ℝ := Nat.cast (Param.r p)
   let q14 := q13 ^ 100
   let q15 := q14 ^ 110
   let q16 := -q15
   let q17 : ℝ := Int.cast ⌊q16⌋
   let q18 := -q17
   let q19 := max q18 0
   let q20 := q19 + 1
   let q21 := log q20
   let q22 := HeckeWeil.Money.scale 10000 q21
   let q23 := log (HeckeWeil.Money.NormLemma.qp 1 0 ^ q4)
   let q24 := q22 + HeckeWeil.Money.scale 110000000 q23
   let q25 := log q13
   let q26 := log q15
   let q27 := HeckeWeil.Money.scale 10000 q26
   have q28 := HeckeWeil.Money.payLeft _ _ _ q27 _ (HeckeWeil.Money.payLeaf 0 110000000 q25)
   have q29 := HeckeWeil.Money.payLeft _ _ _ q12 _ (HeckeWeil.Money.payLeft _ _ _ q24 _ q28)
   let q30 := HeckeWeil.Money.scale 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136 (ρ p)
   let q31 := HeckeWeil.Money.scale 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999996727671896245859898596750380635541540387684345068 1 + q30 + (HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136
     (HeckeWeil.Money.NormLemma.qp 0 1))
   let q32 := HeckeWeil.Money.scale 110000000 q5
   let q33 := log q14
   let q34 := HeckeWeil.Money.scale 1100000 q33
   let q35 := HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000 (log 1) + q34
   let q36 := HeckeWeil.Money.scale 4828606786608116796545285679456790920560640020000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q32 + q35
   let q37 := q31 + q36
   let q38 := HeckeWeil.Money.scale 0 q25
   let q39 := q38 + q27 + q24 + q12
   let q40 := HeckeWeil.Money.scale 110000000 q25 + q27 + q24 + q12
   let q41 := q37 + q40
   have q42 := HeckeWeil.Money.payScale 1100000 100 (q37 + q39) q41 q25 (HeckeWeil.Money.payRight _ _ _ q37 _ q29)
   have q43 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000 (log 1)) _ (HeckeWeil.Money.payLeaf 1100000 1100000 q33)
   have q44 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4828606786608116796545285679456790920560640020000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q32) _ q43
   have q45 := HeckeWeil.Money.payLeft _ _ _ q39 _ (HeckeWeil.Money.payRight _ _ _ q31 _ q44)
   have q46 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q13 100)
   have q47 := HeckeWeil.Money.payLeft _ _ _ q12 _ (@HeckeWeil.Money.payLeft 10000 _ _ q24 q26 (@HeckeWeil.Money.payRight 10000 q27 _ q38 q26 (@HeckeWeil.Money.payLeaf 10000 10000 q26)))
   have q48 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.powLog q14 110)
   have q49 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payScale 10000 110 _ _ q33 q45) (HeckeWeil.Money.payRight _ _ _ q37 _ q47) q48
   have q50 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q42 q45 q46) q49
   have q51 := HeckeWeil.Money.payLeaf 374310603613032309809712068174945032601599999999999999999999999999999999999999999999999999999999996727671896245859898596750380635541540387684345068 374310603613032309809712068174945032601600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q52 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136
     (HeckeWeil.Money.NormLemma.qp 0 1)) _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q51)
   let q53 := HeckeWeil.Money.scale 20000 q26
   let q54 := q38 + q53
   let q55 := q54 + q24
   let q56 := q55 + q12
   have q57 := HeckeWeil.Money.payLeft _ _ _ q56 _ (HeckeWeil.Money.payLeft _ _ _ q36 _ q52)
   let q58 := HeckeWeil.Money.scale 374310603613032309809712068174945032601599999999999999999999999999999999999999999999999999999999996727671896245859898596750380635541540387684345068 1 + q30
   let q59 := q58 + (HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136
     (HeckeWeil.Money.NormLemma.qp 0 1)) + q36
   let q60 := q59 + q56
   have q61 := HeckeWeil.Money.payScale 37431060361303230980971206817494503260160000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q60 (q37 + q56) 1 q57
   have q62 := HeckeWeil.Money.payLeaf 37431060361303230980971206817494503260160000000 37431060361303230980971206817494503260160000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q63 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136
     (HeckeWeil.Money.NormLemma.qp 0 1)) _ q62
   have q64 := HeckeWeil.Money.payLeft _ _ _ q36 _ (HeckeWeil.Money.payRight _ _ _ q58 _ q63)
   have q65 := HeckeWeil.Money.payScale 37431060361303230980971206817494503260160000000 1 q60 (q58 + (HeckeWeil.Money.scale 74862120722606461961942413634989006520320000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136
     (HeckeWeil.Money.NormLemma.qp 0 1)) + q36 + q56) (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q56 _ q64)
   have q66 := HeckeWeil.Money.payLe _ _ _ _ _ _ q61 q65 (@HeckeWeil.Money.flipEq _ _ (@HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
   have q67 := HeckeWeil.Money.payRight _ _ _ q55 _ (@HeckeWeil.Money.payRight 37431060361303230980971206817494503260160000000 q11 _ q8 _ (@HeckeWeil.Money.payRight 37431060361303230980971206817494503260160000000 _ _ q10 _
     (@HeckeWeil.Money.payLeaf 37431060361303230980971206817494503260160000000 37431060361303230980971206817494503260160000000 _)))
   have q68 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q56 _ q64) (HeckeWeil.Money.payRight _ _ _ q59 _ q67) (@HeckeWeil.Money.flipEq _ _ (@log_exp _))
   have q69 := HeckeWeil.Money.stepLL _ _ _ q50 (HeckeWeil.Money.stepLL _ _ _ q66 q68)
   have q70 := HeckeWeil.Money.payLeaf 37431060361303230980971206817494503260160000000 374310603613032309809712068174945032601599999999999999999999999999999999999999999999999999999999996690240835884556667615779173818047037127524345068 1
   have q71 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136
     (HeckeWeil.Money.NormLemma.qp 0 1)) _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q70)
   let q72 := q8 + (q10 + HeckeWeil.Money.scale 74862120722606461961942413634989006520320000000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q73 := q55 + q72
   have q74 := HeckeWeil.Money.payLeft _ _ _ q73 _ (HeckeWeil.Money.payLeft _ _ _ q36 _ q71)
   let q75 := HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000 1 + q30
   let q76 := q75 + (HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136
     (HeckeWeil.Money.NormLemma.qp 0 1)) + q36 + q73
   have q77 := HeckeWeil.Money.payScale 374310603613032309809712068174945032601599999999999999999999999999999999999999999999999999999999996690240835884556667615779173818047037127524345068 1 q76 (q59 + q73) 1 q74
   have q78 := HeckeWeil.Money.payLeaf 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136
     (HeckeWeil.Money.NormLemma.qp 0 1)
   have q79 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q78
   have q80 := HeckeWeil.Money.payLeft _ _ _ q36 _ (HeckeWeil.Money.payRight _ _ _ q75 _ q79)
   let q81 := q75 + (HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1497242414452129239238848272699780130406399999999999999999999999999999999999999999999999999999999986760963343538226670463116695272188148510097380272
     (HeckeWeil.Money.NormLemma.qp 0 1))
   have q82 := HeckeWeil.Money.payScale 374310603613032309809712068174945032601599999999999999999999999999999999999999999999999999999999996690240835884556667615779173818047037127524345068 2 q76 (q81 + q36 + q73)
     (HeckeWeil.Money.NormLemma.qp 0 1) (HeckeWeil.Money.payLeft _ _ _ q73 _ q80)
   have q83 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.qVal 0 1)
   have q84 := HeckeWeil.Money.payLeaf 37431060361303230980971206817494503260160000000 37431060361303230980971206817494503260159990000 (log 1)
   have q85 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4828606786608116796545285679456790920560640020000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q32) _ (HeckeWeil.Money.payLeft _ _ _ q34 _ q84)
   have q86 := HeckeWeil.Money.payLeft _ _ _ q73 _ (HeckeWeil.Money.payRight _ _ _ q81 _ q85)
   have q87 := HeckeWeil.Money.payLe _ _ _ _ _ _ (@HeckeWeil.Money.payZero 37431060361303230980971206817494503260159990000 _) q86 (HeckeWeil.Money.flipEq _ _ log_one)
   have q88 := HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q77 q82 q83) q87
   let q89 := HeckeWeil.Money.scale 74862120722606461961942413634989006520319990000 (log 1) + q34
   have q90 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4828606786608116796545285679456790920560640020000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payLeaf 0 110000000 q5)
   have q91 := HeckeWeil.Money.payRight _ _ _ q81 _ (HeckeWeil.Money.payLeft _ _ _ q89 _ q90)
   have q92 := HeckeWeil.Money.payLeft _ _ _ q72 _ (@HeckeWeil.Money.payRight 110000000 q24 _ q54 q23 (@HeckeWeil.Money.payRight 110000000 _ _ q22 q23 (@HeckeWeil.Money.payLeaf 110000000 110000000 q23)))
   let q93 := HeckeWeil.Money.scale 0 q5
   let q94 := HeckeWeil.Money.scale 4828606786608116796545285679456790920560640020000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q93 + q89
   let q95 := q81 + q94
   have q96 := HeckeWeil.Money.NormLemma.ticomm q4 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q97 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q98 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.rpLog _ _ _ q96 q97)
   have q99 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q73 _ q91) (HeckeWeil.Money.payRight _ _ _ q95 _ q92) q98
   let q100 := q54 + (q22 + HeckeWeil.Money.scale 220000000 q23)
   let q101 := HeckeWeil.Money.scale 0 q9
   have q102 := HeckeWeil.Money.payLeaf 0 37431060361303230980971206817494503260160000000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q103 := HeckeWeil.Money.payLeft _ _ _ (q101 + HeckeWeil.Money.scale 74862120722606461961942413634989006520320000000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeft _ _ _ q7 _ q102)
   have q104 := HeckeWeil.Money.payRight _ _ _ q95 _ (HeckeWeil.Money.payRight _ _ _ q100 _ q103)
   have q105 := HeckeWeil.Money.payLeaf 0 37431060361303230980971206817494503260160000000 q9
   have q106 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 74862120722606461961942413634989006520320000000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q105
   have q107 := HeckeWeil.Money.payRight _ _ _ q100 _ (HeckeWeil.Money.payRight _ _ _ q8 _ q106)
   have q108 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q104 (HeckeWeil.Money.payRight _ _ _ q95 _ q107)
   have q109 := HeckeWeil.Money.payLeaf 37431060361303230980971206817494503260160000000 37431060361303230980971206817494503260160000000 q6
   have q110 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q109
   have q111 := HeckeWeil.Money.payLeft _ _ _ (q101 + HeckeWeil.Money.scale 74862120722606461961942413634989006520320000000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q110
   have q112 := HeckeWeil.Money.payRight _ _ _ q95 _ (HeckeWeil.Money.payRight _ _ _ q100 _ q111)
   let q118 := HeckeWeil.Money.scale 6931 1 + HeckeWeil.Money.scale 13862 (ρ p)
   let q119 := q118 + (HeckeWeil.Money.scale 13862 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q120 := HeckeWeil.Money.scale 13862 1 + HeckeWeil.Money.scale 13862 (ρ p)
   let q121 := q120 + (HeckeWeil.Money.scale 13862 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q122 := HeckeWeil.Money.payScale 6931 1 q119 q121 1 (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 6931 6931 _)))
   have q123 := HeckeWeil.Money.payScale 6931 2 q119 (q118 + (HeckeWeil.Money.scale 27724 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))) (HeckeWeil.Money.NormLemma.qp 0 1)
     (@HeckeWeil.Money.payRight 13862 _ _ q118 _ (@HeckeWeil.Money.payLeft 13862 _ _ _ _ (@HeckeWeil.Money.payLeaf 13862 13862 _)))
   have q125 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeaf 0 13862 (ρ p))
   have q126 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27724 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q125
   have q127 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (ρ p)) _ (HeckeWeil.Money.payLeaf 6931 13862 1)
   have q128 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 27724 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q127
   have q130 := HeckeWeil.Money.payLeaf 13862 13862 (HeckeWeil.Money.NormLemma.qp 0 1)
   have q131 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q130
   have q132 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20793 1 + HeckeWeil.Money.scale 0 (ρ p)) _ q131
   have q133 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 20793 1) _ (HeckeWeil.Money.payLeaf 0 13862 (ρ p))
   have q134 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 13862 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q133
   have q135 := HeckeWeil.Money.payScale 1 6931 q121 (HeckeWeil.Money.scale 20793 1 + HeckeWeil.Money.scale 13862 (ρ p) + (HeckeWeil.Money.scale 13862 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log
     (HeckeWeil.Money.NormLemma.qp 1 0)))) 1 (@HeckeWeil.Money.payLeft 6931 q120 _ _ _ (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeaf 13862 6931 _)))
   have q136 := HeckeWeil.Money.payScale 1 10000 q121 (q120 + (HeckeWeil.Money.scale 13862 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 20000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))) (log (HeckeWeil.Money.NormLemma.qp 1 0))
     (@HeckeWeil.Money.payRight 10000 _ _ q120 _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 10000 _)))
   have q142 := fun (q113 : HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1) = HeckeWeil.Money.scale 1 1) (q114 : ρ p < 1) (q115 : HeckeWeil.Money.NormLemma.qp 0 1 < ρ p)
     (q116 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) => have q124 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q122 q123 (HeckeWeil.Money.flipEq _ _ q113) :);
     have q129 := (HeckeWeil.Money.stepLT _ _ _ q124 (HeckeWeil.Money.payLt _ _ _ _ _ _ q126 q128 q114) :); have q141 := (fun (q117 : log (HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q137 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payRight 10000 _ _ q120 _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 10000 _))) (HeckeWeil.Money.payZero 10000 q121) q117 :); have q138 := (HeckeWeil.Money.stepTL _ _ _
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q135 q136 q116) q137 :); have q139 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q132 q134 q115) q138 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q129 q139) :) :);
     (HeckeWeil.Money.refuteLe _ _ q141 :)
   have q143 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
   have q144 := HeckeWeil.Money.NormLemma.co Inv.inv _ _ (HeckeWeil.Money.NormLemma.qp_nat 1)
   have q145 := HeckeWeil.Money.NormLemma.tr _ _ _ q144 (HeckeWeil.Money.NormLemma.qp_inv 1 0)
   have q146 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) q145
   have q147 := HeckeWeil.Money.NormLemma.ti1' (HeckeWeil.Money.NormLemma.qp 0 1)
   have q148 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rdiv 1 2) (HeckeWeil.Money.NormLemma.tr _ _ _ q146 q147)
   have q149 := HeckeWeil.Money.Translate.r_lt _ _ _ _ q148 (HeckeWeil.Money.NormLemma.rr (ρ p))
   have q150 := HeckeWeil.Money.Translate.yes _ _ q149 (ρ_half p)
   have q151 := HeckeWeil.Money.protectCut _ q142 (HeckeWeil.Money.DB.qVal 0 1) (ρ_lt_one p) q150 HeckeWeil.Money.LogConst.lower
   have q152 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
   have q153 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN 10 100) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.qp_nat 9)
     (@HeckeWeil.Money.NormLemma.qp_nat 99)) (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.rpnat _ 99)
     (@HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
   have q154 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ (HeckeWeil.Money.NormLemma.qp_nat 0) q153
   have q155 := HeckeWeil.Money.NormLemma.tr _ _ _ q154 (@HeckeWeil.Money.NormLemma.ti1' _)
   have q156 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.sciF 1 100) q155
   have q157 := HeckeWeil.Money.Translate.r_le _ _ _ _ (HeckeWeil.Money.NormLemma.co rexp _ _ q156) (HeckeWeil.Money.NormLemma.rr q4)
   have q158 := HeckeWeil.Money.Translate.yes _ _ q157 (Param.t_big p)
   have q159 := HeckeWeil.Money.DB.mulPP _ _ q151 (HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q158)
   have q160 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.DB.mulLogP _ _ q159)
   have q161 := HeckeWeil.Money.stepLL _ _ _ q99 (HeckeWeil.Money.payLe _ _ _ _ _ _ q108 q112 q160)
   have q162 := HeckeWeil.Money.stepLL _ _ _ q69 (HeckeWeil.Money.stepLL _ _ _ q88 q161)
   have q163 := HeckeWeil.Money.payLeaf 0 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136 (ρ p)
   have q164 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000 1) _ q163
   have q165 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1497242414452129239238848272699780130406399999999999999999999999999999999999999999999999999999999986760963343538226670463116695272188148510097380272
     (HeckeWeil.Money.NormLemma.qp 0 1)) _ q164
   let q166 := HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + HeckeWeil.Money.scale 74862120722606461961942413634989006520320000000 q6
   let q167 := q100 + (q166 + (q101 + HeckeWeil.Money.scale 74862120722606461961942413634989006520320000000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
   have q168 := HeckeWeil.Money.payLeft _ _ _ q167 _ (HeckeWeil.Money.payLeft _ _ _ q94 _ q165)
   have q169 := HeckeWeil.Money.payLeaf 37431060361303230980971206817494503260160000000 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136 1
   have q170 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (ρ p)) _ q169
   have q171 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 1497242414452129239238848272699780130406399999999999999999999999999999999999999999999999999999999986760963343538226670463116695272188148510097380272
     (HeckeWeil.Money.NormLemma.qp 0 1)) _ q170
   have q172 := HeckeWeil.Money.payLeft _ _ _ q167 _ (HeckeWeil.Money.payLeft _ _ _ q94 _ q171)
   have q173 := HeckeWeil.Money.payLt _ _ _ _ _ _ q168 q172 (ρ_lt_one p)
   have q174 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993417912732130416566212529554453588577515208690136 1) _ q163
   have q175 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136
     (HeckeWeil.Money.NormLemma.qp 0 1)) _ q174
   have q176 := HeckeWeil.Money.payLeft _ _ _ q167 _ (HeckeWeil.Money.payLeft _ _ _ q94 _ q175)
   have q177 := HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136 _ _ q167 _
     (@HeckeWeil.Money.payLeft 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136 _ _ q94 _
     (@HeckeWeil.Money.payRight 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136 _ _ _ _ q79))) q176 q150
   have q178 := HeckeWeil.Money.payLeaf 37431060361303230980971206817494503260160000000 37431060361303230980971206817494503260160000000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   have q179 := HeckeWeil.Money.payRight _ _ _ q166 _ (HeckeWeil.Money.payRight _ _ _ q101 _ q178)
   let q180 := HeckeWeil.Money.scale 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993417912732130416566212529554453588577515208690136 1 + q30 + (HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136
     (HeckeWeil.Money.NormLemma.qp 0 1))
   let q181 := q180 + q94
   have q182 := HeckeWeil.Money.payRight _ _ _ q181 _ (HeckeWeil.Money.payRight _ _ _ q100 _ q179)
   have q183 := HeckeWeil.Money.payRight _ _ _ q181 _ (@HeckeWeil.Money.payRight 37431060361303230980971206817494503260160000000 _ _ q100 q9 (@HeckeWeil.Money.payRight 37431060361303230980971206817494503260160000000 _ q11 q166 q9
     (@HeckeWeil.Money.payLeft 37431060361303230980971206817494503260160000000 q101 q10 _ q9 q105)))
   have q184 := HeckeWeil.Money.payLe _ _ _ _ _ _ q182 q183 (@HeckeWeil.Money.DB.logPosLe _ q4 (@exp_pos _) q158)
   let q185 := q166 + q11
   have q186 := HeckeWeil.Money.payLeft _ _ _ q185 _ (@HeckeWeil.Money.payRight 110000000 q24 _ q54 q23 (@HeckeWeil.Money.payRight 110000000 _ _ q22 q23 (@HeckeWeil.Money.payLeaf 110000000 110000000 q23)))
   have q187 := HeckeWeil.Money.payRight _ _ _ q181 _ (@HeckeWeil.Money.payLeft 110000000 q55 _ q185 q25 (@HeckeWeil.Money.payLeft 110000000 q54 _ q24 q25 (@HeckeWeil.Money.payLeft 110000000 q38 _ q53 q25
     (HeckeWeil.Money.payLeaf 0 110000000 q25))))
   have q188 := HeckeWeil.Money.DB.rpPos _ q4 (HeckeWeil.Money.NormLemma.qp_pos 1 0)
   have q189 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 1) (HeckeWeil.Money.NormLemma.rr q4)
   have q190 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.rpowN (Nat.cast 2) p.t) q189
   have q191 := HeckeWeil.Money.NormLemma.tr _ _ _ (HeckeWeil.Money.Translate.npow 2 p.t) q190
   have q192 := HeckeWeil.Money.Translate.n_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr q13) q191
   have q193 := HeckeWeil.Money.Translate.yes _ _ q192 (Param.r_eq p)
   have q194 := HeckeWeil.Money.DB.logPosLe _ _ q188 (HeckeWeil.Money.flipEq _ _ q193)
   have q195 := HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q181 _ q186) q187 q194
   have q196 := HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTT _ _ _ q173 q177) (HeckeWeil.Money.stepLL _ _ _ q184 q195)
   let q197 := HeckeWeil.Money.scale 9619782512854930362109600152096087337861120020000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q93 + q89
   have q198 := HeckeWeil.Money.payLeaf 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136 37431060361303230980971206817494503260160000000 1
   have q199 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136
     (HeckeWeil.Money.NormLemma.qp 0 1)) _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q198)
   let q200 := HeckeWeil.Money.scale 110000000 q25 + q53 + q24
   let q201 := q200 + q185
   have q202 := HeckeWeil.Money.payLeft _ _ _ q201 _ (HeckeWeil.Money.payLeft _ _ _ q197 _ q199)
   have q203 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (@HeckeWeil.Money.payRight 37431060361303230980971206817494503260160000000 _ _ _ q6 (@HeckeWeil.Money.payRight 37431060361303230980971206817494503260160000000 _ q185 _ q6
     (@HeckeWeil.Money.payLeft 37431060361303230980971206817494503260160000000 _ q166 q11 q6 q110))) q202
   have q204 := HeckeWeil.Money.payLeaf 4828606786608116796545285679456790920560640020000 4791175726246813565564314472639296417300480000000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q205 := HeckeWeil.Money.payLeft _ _ _ q89 _ (HeckeWeil.Money.payLeft _ _ _ q93 _ q204)
   have q206 := HeckeWeil.Money.payLeft _ _ _ q201 _ (HeckeWeil.Money.payRight _ _ _ q180 _ q205)
   let q207 := q181 + q201
   have q208 := HeckeWeil.Money.payScale 37431060361303230980971206817494503260160000000 128 q207 (q180 + q197 + q201) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q206
   have q209 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q203 (HeckeWeil.Money.payNeg _ _ _ _ q208)
   let q210 := HeckeWeil.Money.scale 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136 1 + q30 + (HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136
     (HeckeWeil.Money.NormLemma.qp 0 1))
   let q211 := q210 + q197
   let q212 := q200 + (HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))) + q7 + q11)
   let q213 := q6 + 1 + -HeckeWeil.Money.scale 128 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q214 := HeckeWeil.Money.payScale 110000000 340282366920938463463374607431768211456 (q211 + q212) q207 q213 q209
   have q215 := HeckeWeil.Money.payLeft _ _ _ q212 _ (@HeckeWeil.Money.payRight 110000000 q197 _ q210 q5 (@HeckeWeil.Money.payLeft 110000000 _ _ q89 q5 (@HeckeWeil.Money.payRight 110000000 q93 q32 _ q5
     (HeckeWeil.Money.payLeaf 0 110000000 q5))))
   have q216 := HeckeWeil.Money.payLe _ _ _ _ _ _ q214 q215 (@HeckeWeil.Money.Bridge.tangent _ q5 q6 (@HeckeWeil.Money.Bridge.right q5) 128 q159)
   have q217 := HeckeWeil.Money.payLeaf 37431060361303230980971206817494503260159990000 37431060361303230980971206817494503260160000000 (log 1)
   have q218 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 9619782512854930362109600152096087337861120020000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q32) _ (HeckeWeil.Money.payLeft _ _ _ q34 _ q217)
   have q219 := HeckeWeil.Money.payLeft _ _ _ q212 _ (HeckeWeil.Money.payRight _ _ _ q210 _ q218)
   let q220 := HeckeWeil.Money.scale 37431060361303230980971206817494503260159990000 (log 1) + q34
   have q221 := HeckeWeil.Money.payLeaf 9619782512854930362109600152096087337861120020000 37431060361303230980971206817494503260160000000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q222 := HeckeWeil.Money.payLeft _ _ _ q220 _ (HeckeWeil.Money.payLeft _ _ _ q32 _ q221)
   have q223 := HeckeWeil.Money.payLeft _ _ _ q212 _ (HeckeWeil.Money.payRight _ _ _ q210 _ q222)
   let q224 := q210 + (HeckeWeil.Money.scale 9657213573216233593090571358913581841121280020000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q32 + q220)
   have q225 := HeckeWeil.Money.payScale 37431060361303230980971206817494503260160000000 1 (q210 + (HeckeWeil.Money.scale 9619782512854930362109600152096087337861120020000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q32 + q220) + q212)
     (q224 + q212) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q223
   have q226 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q225 (@HeckeWeil.Money.payRight 37431060361303230980971206817494503260160000000 q212 _ q224 _ (@HeckeWeil.Money.payRight 37431060361303230980971206817494503260160000000 _ q12 q200 _
     (@HeckeWeil.Money.payLeft 37431060361303230980971206817494503260160000000 _ q8 q11 _ (HeckeWeil.Money.payLeft _ _ _ q7 _ q102))))
   have q227 := HeckeWeil.Money.Bridge.right (log (HeckeWeil.Money.NormLemma.qp 1 0))
   let q233 := HeckeWeil.Money.scale 3862 (ρ p)
   let q234 := HeckeWeil.Money.scale 6931 1 + q233
   let q235 := q234 + (HeckeWeil.Money.scale 3862 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q236 := HeckeWeil.Money.payScale 1931 1 q235 (HeckeWeil.Money.scale 8862 1 + q233 + (HeckeWeil.Money.scale 3862 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))) 1
     (@HeckeWeil.Money.payLeft 1931 _ _ _ _ (@HeckeWeil.Money.payLeft 1931 _ _ _ _ (@HeckeWeil.Money.payLeaf 6931 1931 _)))
   have q237 := HeckeWeil.Money.payScale 1931 2 q235 (q234 + (HeckeWeil.Money.scale 7724 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))) (HeckeWeil.Money.NormLemma.qp 0 1)
     (@HeckeWeil.Money.payRight 3862 _ _ q234 _ (@HeckeWeil.Money.payLeft 3862 _ _ _ _ (@HeckeWeil.Money.payLeaf 3862 3862 _)))
   have q239 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6931 1) _ (HeckeWeil.Money.payLeaf 0 3862 (ρ p))
   have q240 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7724 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q239
   have q241 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (ρ p)) _ (HeckeWeil.Money.payLeaf 6931 3862 1)
   have q242 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 7724 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q241
   have q244 := HeckeWeil.Money.payLeaf 3862 3862 (HeckeWeil.Money.NormLemma.qp 0 1)
   have q245 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q244
   have q246 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10793 1 + HeckeWeil.Money.scale 0 (ρ p)) _ q245
   have q247 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 10793 1) _ (HeckeWeil.Money.payLeaf 0 3862 (ρ p))
   have q248 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 3862 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q247
   let q249 := HeckeWeil.Money.scale 3862 1 + q233
   let q250 := q249 + (HeckeWeil.Money.scale 3862 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q251 := HeckeWeil.Money.payScale 1 6931 q250 (HeckeWeil.Money.scale 10793 1 + q233 + (HeckeWeil.Money.scale 3862 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))) 1
     (@HeckeWeil.Money.payLeft 6931 _ _ _ _ (@HeckeWeil.Money.payLeft 6931 _ _ q233 _ (@HeckeWeil.Money.payLeaf 3862 6931 _)))
   let q252 := q249 + (HeckeWeil.Money.scale 3862 (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 20000 (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q253 := HeckeWeil.Money.payScale 1 10000 q250 q252 (log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payRight 10000 _ _ q249 _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 10000 _)))
   have q254 := HeckeWeil.Money.payScale 5000 2 q250 q252 (log (HeckeWeil.Money.NormLemma.qp 1 0)) (@HeckeWeil.Money.payRight 10000 _ _ q249 _ (@HeckeWeil.Money.payRight 10000 _ _ _ _ (@HeckeWeil.Money.payLeaf 10000 10000 _)))
   have q260 := fun (q228 : HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1) = HeckeWeil.Money.scale 1 1) (q229 : ρ p < 1) (q230 : HeckeWeil.Money.NormLemma.qp 0 1 < ρ p)
     (q231 : HeckeWeil.Money.scale 6931 1 < HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) => have q238 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q236 q237 (HeckeWeil.Money.flipEq _ _ q228) :);
     have q243 := (HeckeWeil.Money.stepLT _ _ _ q238 (HeckeWeil.Money.payLt _ _ _ _ _ _ q240 q242 q229) :); have q259 := (fun (q232 : HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
     have q255 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q254 (@HeckeWeil.Money.payLeft 5000 q249 _ _ _ (@HeckeWeil.Money.payLeft 5000 _ _ q233 _ (@HeckeWeil.Money.payLeaf 3862 5000 _))) q232 :); have q256 := (HeckeWeil.Money.stepTL _ _ _
     (HeckeWeil.Money.payLt _ _ _ _ _ _ q251 q253 q231) q255 :); have q257 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q246 q248 q230) q256 :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepTT _ _ _ q243 q257) :) :);
     (HeckeWeil.Money.refuteLe _ _ q259 :)
   have q261 := HeckeWeil.Money.protectCut _ q260 (HeckeWeil.Money.DB.qVal 0 1) (ρ_lt_one p) q150 HeckeWeil.Money.LogConst.lower
   have q262 := HeckeWeil.Money.Bridge.cmpLt _ _ _ (HeckeWeil.Money.Bridge.right 1) _ (HeckeWeil.Money.scale 2 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.Bridge.dyadic _ _ _ q227 1) HeckeWeil.Money.DB.onePos q261
   have q263 := HeckeWeil.Money.stepLT _ _ _ q216 (HeckeWeil.Money.payLt _ _ _ _ _ _ q219 q226 q262)
   have q264 := HeckeWeil.Money.payLeaf 9657213573216233593090571358913581841121280010000 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q265 := HeckeWeil.Money.payLeft _ _ _ q220 _ (HeckeWeil.Money.payLeft _ _ _ q32 _ q264)
   have q266 := HeckeWeil.Money.payLeft _ _ _ q40 _ (HeckeWeil.Money.payRight _ _ _ q210 _ q265)
   let q267 := q210 + (HeckeWeil.Money.scale 9657213573216233593090571358913581841121280010000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q32 + q220)
   let q268 := q267 + q40
   have q269 := HeckeWeil.Money.payScale 10000 1 q268 (q224 + q40) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q266
   have q270 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 110000000 q25) _ (HeckeWeil.Money.payLeaf 10000 10000 q26)
   have q271 := HeckeWeil.Money.payLeft _ _ _ q12 _ (HeckeWeil.Money.payLeft _ _ _ q24 _ q270)
   have q272 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q269 (HeckeWeil.Money.payRight _ _ _ q224 _ q271)
   have q273 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 110000000 q23) _ (HeckeWeil.Money.payLeaf 10000 10000 q21)
   have q274 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 110000000 q25 + q27) _ q273
   have q275 := HeckeWeil.Money.payRight _ _ _ q267 _ (HeckeWeil.Money.payLeft _ _ _ q12 _ q274)
   let q280 := q14 ^ 80
   let q281 := q280⁻¹
   let q282 := q281 * ρ p
   let q283 := log q282
   let q284 := log q281
   let q285 := log (ρ p)
   let q287 := q14 ^ 850
   let q288 := log q287⁻¹
   let q289 := (K p)⁻¹
   let q290 := q14 ^ 1000
   let q291 := q290⁻¹
   let q292 := q291 * q20
   let q293 := q289 * q292
   let q294 := HeckeWeil.Money.NormLemma.qp 4 0 * q293
   let q295 := log q294
   let q297 := q282⁻¹
   let q298 := log q297
   let q299 := log (K p)
   let q301 := log q292
   let q302 := log q291
   let q304 := log q293
   let q305 := log q289
   let q321 := log q280
   let q324 := log q290
   let q328 := log q287
   let q333 := HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q26
   let q334 := HeckeWeil.Money.scale 40960000 q324
   let q335 := HeckeWeil.Money.scale 40960000 q288 + HeckeWeil.Money.scale 40960000 q305 + (HeckeWeil.Money.scale 40960000 q299 + q334)
   let q336 := HeckeWeil.Money.scale 40960000 q328
   let q337 := HeckeWeil.Money.scale 40960000 q26 + q336
   have q338 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 44236800000 q33) _ (HeckeWeil.Money.payLeaf 0 491520000000 q25)
   have q339 := HeckeWeil.Money.payLeft _ _ _ q335 _ (HeckeWeil.Money.payLeft _ _ _ q337 _ q338)
   let q340 := HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552 (ρ p)
   let q341 := q340 + HeckeWeil.Money.scale 167255588988979673561517887044862711294853120000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   let q342 := HeckeWeil.Money.scale 491520000000 q5 + HeckeWeil.Money.scale 167255588988979673561517887044862711294853120000000 (log 1)
   let q343 := HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552
     (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 21575970979578377889435807428787289757036052616070000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q342
   let q344 := HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999985378048094934227794166134064454376163012314566540276 1 + q341 + q343
   let q345 := HeckeWeil.Money.scale 40960000 q301
   let q346 := HeckeWeil.Money.scale 40960000 q302 + q345
   let q347 := HeckeWeil.Money.scale 40960000 q304
   let q348 := HeckeWeil.Money.scale 40960000 q21 + q347
   let q349 := HeckeWeil.Money.scale 40960000 q295 + HeckeWeil.Money.scale 40960000 (log (HeckeWeil.Money.NormLemma.qp 4 0))
   let q350 := HeckeWeil.Money.scale 491520000000 q23
   let q351 := q349 + (q350 + HeckeWeil.Money.scale 167255588988979673561517887044862711294853120000000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))))
   let q352 := HeckeWeil.Money.scale 167255588988979673561517887044862711294853120000000 q6
   let q353 := HeckeWeil.Money.scale 167255588988979673561517887044862711294853120000000 q9
   let q354 := q352 + q353
   let q355 := HeckeWeil.Money.scale 40960000 q321
   let q356 := q355 + HeckeWeil.Money.scale 40960000 q284
   let q357 := q354 + q356
   let q358 := HeckeWeil.Money.scale 40960000 q283
   let q359 := q358 + HeckeWeil.Money.scale 40960000 q285
   let q360 := q359 + (HeckeWeil.Money.scale 40960000 q298 + HeckeWeil.Money.scale 167255588988979673561517887044862711294853120000000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
   let q361 := q357 + q360
   let q362 := q346 + q348 + q351 + q361
   have q363 := HeckeWeil.Money.payLeft _ _ _ q362 _ (HeckeWeil.Money.payRight _ _ _ q344 _ q339)
   let q364 := HeckeWeil.Money.scale 44236800000 q33 + q38
   let q365 := HeckeWeil.Money.scale 44236800000 q33 + HeckeWeil.Money.scale 491520000000 q25
   let q366 := q365 + q337 + q335
   let q367 := q344 + q366 + q362
   have q368 := HeckeWeil.Money.payScale 4915200000 100 (q344 + (q364 + q337 + q335) + q362) q367 q25 q363
   have q369 := HeckeWeil.Money.payLeft _ _ _ q335 _ (@HeckeWeil.Money.payLeft 4915200000 q364 _ q337 q33 (@HeckeWeil.Money.payLeft 4915200000 _ _ q38 q33 (@HeckeWeil.Money.payLeaf 44236800000 4915200000 q33)))
   have q370 := HeckeWeil.Money.payLeft _ _ _ q362 _ (HeckeWeil.Money.payRight _ _ _ q344 _ q369)
   have q372 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 49152000000 q33 + q38) _ (@HeckeWeil.Money.payLeft 40960000 _ _ q336 q26 (@HeckeWeil.Money.payLeaf 0 40960000 q26))
   have q373 := HeckeWeil.Money.payRight _ _ _ q344 _ (HeckeWeil.Money.payLeft _ _ _ q335 _ q372)
   let q374 := HeckeWeil.Money.scale 0 q26
   let q375 := q374 + q336
   have q376 := HeckeWeil.Money.payLeft _ _ _ q375 _ (@HeckeWeil.Money.payLeft 4505600000 _ _ q38 q33 (@HeckeWeil.Money.payLeaf 49152000000 4505600000 q33))
   have q377 := HeckeWeil.Money.payRight _ _ _ q344 _ (HeckeWeil.Money.payLeft _ _ _ q335 _ q376)
   let q378 := HeckeWeil.Money.scale 53657600000 q33 + q38
   have q379 := HeckeWeil.Money.payScale 40960000 110 (q344 + (HeckeWeil.Money.scale 49152000000 q33 + q38 + q375 + q335) + q362) (q344 + (q378 + q375 + q335) + q362) q33 (HeckeWeil.Money.payLeft _ _ _ q362 _ q377)
   have q381 := HeckeWeil.Money.payLeft _ _ _ q335 _ (@HeckeWeil.Money.payRight 40960000 _ q375 q378 q328 (@HeckeWeil.Money.payRight 40960000 _ q336 q374 q328 (@HeckeWeil.Money.payLeaf 0 40960000 q328)))
   have q382 := HeckeWeil.Money.payLeft _ _ _ q362 _ (HeckeWeil.Money.payRight _ _ _ q344 _ q381)
   let q383 := q374 + HeckeWeil.Money.scale 0 q328
   have q384 := HeckeWeil.Money.payLeft _ _ _ q383 _ (@HeckeWeil.Money.payLeft 34816000000 _ _ q38 q33 (@HeckeWeil.Money.payLeaf 53657600000 34816000000 q33))
   have q385 := HeckeWeil.Money.payRight _ _ _ q344 _ (HeckeWeil.Money.payLeft _ _ _ q335 _ q384)
   let q386 := HeckeWeil.Money.scale 88473600000 q33 + q38
   have q387 := HeckeWeil.Money.payScale 40960000 850 (q344 + (q378 + q383 + q335) + q362) (q344 + (q386 + q383 + q335) + q362) q33 (HeckeWeil.Money.payLeft _ _ _ q362 _ q385)
   have q389 := HeckeWeil.Money.payRight _ _ _ q386 _ (@HeckeWeil.Money.payRight 40960000 _ q336 q374 q328 (@HeckeWeil.Money.payLeaf 0 40960000 q328))
   have q390 := HeckeWeil.Money.payRight _ _ _ q344 _ (HeckeWeil.Money.payLeft _ _ _ q335 _ q389)
   have q391 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q362 _ q390)
   let q392 := q386 + q375
   have q393 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 q305) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q288)
   have q394 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 q299 + q334) _ q393
   have q395 := HeckeWeil.Money.payRight _ _ _ q344 _ (HeckeWeil.Money.payRight _ _ _ q392 _ q394)
   let q398 := HeckeWeil.Money.scale 81920000 q288
   have q399 := HeckeWeil.Money.payRight _ _ _ q398 _ (HeckeWeil.Money.payLeaf 0 40960000 q305)
   have q400 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 q299 + q334) _ q399
   have q401 := HeckeWeil.Money.payRight _ _ _ q344 _ (HeckeWeil.Money.payRight _ _ _ q392 _ q400)
   have q402 := HeckeWeil.Money.payLeft _ _ _ q334 _ (HeckeWeil.Money.payLeaf 0 40960000 q299)
   let q403 := q398 + HeckeWeil.Money.scale 0 q305
   have q404 := HeckeWeil.Money.payRight _ _ _ q392 _ (HeckeWeil.Money.payRight _ _ _ q403 _ q402)
   have q405 := HeckeWeil.Money.payLeft _ _ _ q362 _ (HeckeWeil.Money.payRight _ _ _ q344 _ q404)
   let q407 := HeckeWeil.Money.scale 0 q299 + q334
   let q408 := q403 + q407
   have q409 := HeckeWeil.Money.payLeft _ _ _ q408 _ (@HeckeWeil.Money.payLeft 40960000000 _ q386 q375 q33 (@HeckeWeil.Money.payLeft 40960000000 _ _ q38 q33 (@HeckeWeil.Money.payLeaf 47513600000 40960000000 q33)))
   have q410 := HeckeWeil.Money.payLeft _ _ _ q362 _ (HeckeWeil.Money.payRight _ _ _ q344 _ q409)
   let q411 := HeckeWeil.Money.scale 47513600000 q33 + q38 + q375
   let q412 := q344 + (q411 + q408)
   have q413 := HeckeWeil.Money.payScale 40960000 1000 (q412 + q362) (q344 + (q392 + q408) + q362) q33 q410
   have q414 := HeckeWeil.Money.payRight _ _ _ q411 _ (@HeckeWeil.Money.payRight 40960000 q407 _ q403 q324 (@HeckeWeil.Money.payRight 40960000 q334 _ _ q324 (@HeckeWeil.Money.payLeaf 40960000 40960000 q324)))
   have q415 := HeckeWeil.Money.payLeft _ _ _ q362 _ (HeckeWeil.Money.payRight _ _ _ q344 _ q414)
   have q417 := HeckeWeil.Money.payLeft _ _ _ q351 _ (@HeckeWeil.Money.payLeft 40960000 _ q346 q348 q302 (@HeckeWeil.Money.payLeft 40960000 _ _ q345 q302 (@HeckeWeil.Money.payLeaf 0 40960000 q302)))
   have q418 := HeckeWeil.Money.payRight _ _ _ (q344 + (q411 + (q403 + (HeckeWeil.Money.scale 0 q299 + HeckeWeil.Money.scale 81920000 q324)))) _ (HeckeWeil.Money.payLeft _ _ _ q361 _ q417)
   have q420 := HeckeWeil.Money.payLeft _ _ _ q408 _ (@HeckeWeil.Money.payLeft 3276800000 q364 _ q375 q33 (@HeckeWeil.Money.payLeft 3276800000 _ _ q38 q33 (@HeckeWeil.Money.payLeaf 44236800000 3276800000 q33)))
   let q421 := HeckeWeil.Money.scale 0 q302 + q345 + q348
   let q422 := q421 + q351
   let q423 := q422 + q361
   have q424 := HeckeWeil.Money.payLeft _ _ _ q423 _ (HeckeWeil.Money.payRight _ _ _ q344 _ q420)
   let q425 := q364 + q375
   let q426 := q425 + q408
   let q427 := q344 + q426
   have q428 := HeckeWeil.Money.payScale 40960000 80 (q427 + q423) (q412 + q423) q33 q424
   have q429 := HeckeWeil.Money.payLeft _ _ _ q360 _ (@HeckeWeil.Money.payRight 40960000 q356 _ q354 q321 (@HeckeWeil.Money.payLeft 40960000 q355 _ _ q321 (@HeckeWeil.Money.payLeaf 40960000 40960000 q321)))
   have q430 := HeckeWeil.Money.payRight _ _ _ q427 _ (HeckeWeil.Money.payRight _ _ _ q422 _ q429)
   have q433 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 81920000 q321) _ (HeckeWeil.Money.payLeaf 0 40960000 q284)
   have q434 := HeckeWeil.Money.payLeft _ _ _ q360 _ (HeckeWeil.Money.payRight _ _ _ q354 _ q433)
   have q435 := HeckeWeil.Money.payRight _ _ _ q427 _ (HeckeWeil.Money.payRight _ _ _ q422 _ q434)
   have q436 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q284) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q321)
   have q437 := HeckeWeil.Money.payLeft _ _ _ q360 _ (HeckeWeil.Money.payRight _ _ _ q354 _ q436)
   have q438 := HeckeWeil.Money.payRight _ _ _ q427 _ (HeckeWeil.Money.payRight _ _ _ q422 _ q437)
   let q440 := q354 + (q355 + HeckeWeil.Money.scale 0 q284)
   have q441 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 q285) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q283)
   have q442 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 q298 + HeckeWeil.Money.scale 167255588988979673561517887044862711294853120000000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q441
   have q443 := HeckeWeil.Money.payRight _ _ _ q422 _ (HeckeWeil.Money.payRight _ _ _ q440 _ q442)
   have q444 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q427 _ q443)
   let q445 := HeckeWeil.Money.scale 81920000 q283 + HeckeWeil.Money.scale 40960000 q285
   have q446 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 167255588988979673561517887044862711294853120000000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q298)
   have q447 := HeckeWeil.Money.payRight _ _ _ q440 _ (HeckeWeil.Money.payRight _ _ _ q445 _ q446)
   have q448 := HeckeWeil.Money.payRight _ _ _ q427 _ (HeckeWeil.Money.payRight _ _ _ q422 _ q447)
   have q450 := HeckeWeil.Money.payLeaf 1672555889889796735615178870448627112948531199999999999999999999999999999999999999999999999999999985378048094934227794166134064454376163012314566540276 1672555889889796735615178870448627112948531200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
   have q451 := HeckeWeil.Money.payLeft _ _ _ q343 _ (HeckeWeil.Money.payLeft _ _ _ q341 _ q450)
   let q452 := HeckeWeil.Money.scale 81920000 q298
   let q453 := q452 + HeckeWeil.Money.scale 167255588988979673561517887044862711294853120000000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q454 := q422 + (q440 + (q445 + q453))
   have q455 := HeckeWeil.Money.payLeft _ _ _ q454 _ (HeckeWeil.Money.payLeft _ _ _ q426 _ q451)
   let q456 := HeckeWeil.Money.scale 1672555889889796735615178870448627112948531199999999999999999999999999999999999999999999999999999985378048094934227794166134064454376163012314566540276 1 + q341 + q343 + q426
   let q457 := q456 + q454
   have q458 := HeckeWeil.Money.payScale 167255588988979673561517887044862711294853120000000 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q457 (q427 + q454) 1 q455
   have q459 := HeckeWeil.Money.payLeaf 167255588988979673561517887044862711294853120000000 167255588988979673561517887044862711294853120000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
   have q460 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1672555889889796735615178870448627112948531199999999999999999999999999999999999999999999999999999985378048094934227794166134064454376163012314566540276 1) _
     (HeckeWeil.Money.payRight _ _ _ q340 _ q459)
   have q461 := HeckeWeil.Money.payLeft _ _ _ q426 _ (HeckeWeil.Money.payLeft _ _ _ q343 _ q460)
   have q462 := HeckeWeil.Money.payScale 167255588988979673561517887044862711294853120000000 1 q457
     (HeckeWeil.Money.scale 1672555889889796735615178870448627112948531199999999999999999999999999999999999999999999999999999985378048094934227794166134064454376163012314566540276 1 + (q340 + HeckeWeil.Money.scale 334511177977959347123035774089725422589706240000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) + q343 + q426 + q454)
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) (HeckeWeil.Money.payLeft _ _ _ q454 _ q461)
   have q464 := HeckeWeil.Money.payRight _ _ _ q440 _ (@HeckeWeil.Money.payRight 167255588988979673561517887044862711294853120000000 q453 _ q445 _ (@HeckeWeil.Money.payRight 167255588988979673561517887044862711294853120000000 _ _ q452 _
     (@HeckeWeil.Money.payLeaf 167255588988979673561517887044862711294853120000000 167255588988979673561517887044862711294853120000000 _)))
   have q465 := HeckeWeil.Money.payRight _ _ _ q456 _ (HeckeWeil.Money.payRight _ _ _ q422 _ q464)
   have q468 := HeckeWeil.Money.payLeaf 167255588988979673561517887044862711294853120000000 1672555889889796735615178870448627112948531199999999999999999999999999999999999999999999999999999985210792505945248120604616177409513451717461446540276 1
   have q469 := HeckeWeil.Money.payLeft _ _ _ q343 _ (HeckeWeil.Money.payLeft _ _ _ q341 _ q468)
   let q470 := q452 + HeckeWeil.Money.scale 334511177977959347123035774089725422589706240000000 (log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
   let q471 := q440 + (q445 + q470)
   let q472 := q422 + q471
   have q473 := HeckeWeil.Money.payLeft _ _ _ q472 _ (HeckeWeil.Money.payLeft _ _ _ q426 _ q469)
   let q474 := HeckeWeil.Money.scale 167255588988979673561517887044862711294853120000000 1 + q341
   let q475 := q474 + q343 + q426 + q472
   have q476 := HeckeWeil.Money.payScale 1672555889889796735615178870448627112948531199999999999999999999999999999999999999999999999999999985210792505945248120604616177409513451717461446540276 1 q475 (q456 + q472) 1 q473
   have q477 := HeckeWeil.Money.payLeaf 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552
     (HeckeWeil.Money.NormLemma.qp 0 1)
   have q478 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 21575970979578377889435807428787289757036052616070000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q477
   have q479 := HeckeWeil.Money.payRight _ _ _ q474 _ (HeckeWeil.Money.payLeft _ _ _ q342 _ q478)
   have q480 := HeckeWeil.Money.payLeft _ _ _ q472 _ (HeckeWeil.Money.payLeft _ _ _ q426 _ q479)
   have q481 := HeckeWeil.Money.payScale 1672555889889796735615178870448627112948531199999999999999999999999999999999999999999999999999999985210792505945248120604616177409513451717461446540276 2 q475
     (q474 + (HeckeWeil.Money.scale 6690223559559186942460715481794508451794124799999999999999999999999999999999999999999999999999999940843170023780992482418464709638053806869845786161104
     (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 21575970979578377889435807428787289757036052616070000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q342) + q426 + q472) (HeckeWeil.Money.NormLemma.qp 0 1) q480
   have q483 := HeckeWeil.Money.payLeaf 167255588988979673561517887044862711294853120000000 167255588988979673561517887044862711294853079040000 (log 1)
   have q484 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 491520000000 q5) _ q483
   have q485 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6690223559559186942460715481794508451794124799999999999999999999999999999999999999999999999999999940843170023780992482418464709638053806869845786161104
     (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 21575970979578377889435807428787289757036052616070000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q484
   have q486 := HeckeWeil.Money.payLeft _ _ _ q426 _ (HeckeWeil.Money.payRight _ _ _ q474 _ q485)
   have q488 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 334511177977959347123035774089725422589706199040000 (log 1)) _ (HeckeWeil.Money.payLeaf 0 491520000000 q5)
   have q489 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 6690223559559186942460715481794508451794124799999999999999999999999999999999999999999999999999999940843170023780992482418464709638053806869845786161104
     (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 21575970979578377889435807428787289757036052616070000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q488
   have q490 := HeckeWeil.Money.payLeft _ _ _ q426 _ (HeckeWeil.Money.payRight _ _ _ q474 _ q489)
   have q491 := HeckeWeil.Money.payLeaf 491520000000 491520000000 q23
   have q492 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 167255588988979673561517887044862711294853120000000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q491
   have q493 := HeckeWeil.Money.payRight _ _ _ q421 _ (HeckeWeil.Money.payRight _ _ _ q349 _ q492)
   let q494 := q93 + HeckeWeil.Money.scale 334511177977959347123035774089725422589706199040000 (log 1)
   let q495 := HeckeWeil.Money.scale 6690223559559186942460715481794508451794124799999999999999999999999999999999999999999999999999999940843170023780992482418464709638053806869845786161104
     (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 21575970979578377889435807428787289757036052616070000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q494
   let q496 := q474 + q495
   let q497 := q496 + q426
   have q498 := HeckeWeil.Money.payRight _ _ _ q497 _ (HeckeWeil.Money.payLeft _ _ _ q471 _ q493)
   let q500 := HeckeWeil.Money.scale 983040000000 q23
   have q501 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 40960000 (log (HeckeWeil.Money.NormLemma.qp 4 0))) _ (HeckeWeil.Money.payLeaf 0 40960000 q295)
   have q502 := HeckeWeil.Money.payLeft _ _ _ (q500 + HeckeWeil.Money.scale 167255588988979673561517887044862711294853120000000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ q501
   have q503 := HeckeWeil.Money.payLeft _ _ _ q471 _ (HeckeWeil.Money.payRight _ _ _ q421 _ q502)
   have q504 := HeckeWeil.Money.payLeaf 40960000 40960000 (log (HeckeWeil.Money.NormLemma.qp 4 0))
   let q505 := HeckeWeil.Money.scale 0 q295
   have q506 := HeckeWeil.Money.payLeft _ _ _ (q500 + HeckeWeil.Money.scale 167255588988979673561517887044862711294853120000000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))) _ (HeckeWeil.Money.payRight _ _ _ q505 _ q504)
   have q507 := HeckeWeil.Money.payLeft _ _ _ q471 _ (HeckeWeil.Money.payRight _ _ _ q421 _ q506)
   let q508 := q505 + HeckeWeil.Money.scale 81920000 (log (HeckeWeil.Money.NormLemma.qp 4 0))
   let q509 := q508 + (q500 + HeckeWeil.Money.scale 167255588988979673561517887044862711294853120000000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0))))
   have q510 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 40960000 q21) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q304)
   have q511 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q302 + q345) _ q510
   have q512 := HeckeWeil.Money.payLeft _ _ _ q471 _ (HeckeWeil.Money.payLeft _ _ _ q509 _ q511)
   have q513 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q497 _ q507) (HeckeWeil.Money.payRight _ _ _ q497 _ q512)
   have q517 := HeckeWeil.Money.payLeft _ _ _ (q421 + q509 + q471) _ (@HeckeWeil.Money.payRight 40960000 q426 _ q496 q305 (@HeckeWeil.Money.payRight 40960000 q408 _ q425 q305 (@HeckeWeil.Money.payLeft 40960000 q403 _ q407 q305 q399)))
   have q518 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q302) _ (HeckeWeil.Money.payLeaf 40960000 40960000 q301)
   have q519 := HeckeWeil.Money.payLeft _ _ _ q509 _ (HeckeWeil.Money.payLeft _ _ _ q348 _ q518)
   let q520 := q398 + HeckeWeil.Money.scale 40960000 q305 + q407
   let q521 := q425 + q520
   let q522 := q496 + q521
   have q523 := HeckeWeil.Money.payRight _ _ _ q522 _ (HeckeWeil.Money.payLeft _ _ _ q471 _ q519)
   have q525 := HeckeWeil.Money.payLeft _ _ _ q509 _ (@HeckeWeil.Money.payLeft 40960000 _ q346 q348 q302 (@HeckeWeil.Money.payLeft 40960000 _ _ q345 q302 (@HeckeWeil.Money.payLeaf 0 40960000 q302)))
   have q526 := HeckeWeil.Money.payRight _ _ _ q522 _ (HeckeWeil.Money.payLeft _ _ _ q471 _ q525)
   have q527 := HeckeWeil.Money.payLeft _ _ _ q509 _ (@HeckeWeil.Money.payRight 40960000 q348 _ q346 q21 (@HeckeWeil.Money.payLeft 40960000 _ _ q347 q21 (@HeckeWeil.Money.payLeaf 40960000 40960000 q21)))
   have q528 := HeckeWeil.Money.payRight _ _ _ q522 _ (HeckeWeil.Money.payLeft _ _ _ q471 _ q527)
   let q530 := q346 + (HeckeWeil.Money.scale 81920000 q21 + q347)
   let q531 := q530 + q509
   have q532 := HeckeWeil.Money.payRight _ _ _ q531 _ (@HeckeWeil.Money.payRight 40960000 _ _ q440 q283 (@HeckeWeil.Money.payLeft 40960000 q359 q445 q470 q283 q441))
   have q533 := HeckeWeil.Money.payLeft _ _ _ (q359 + q470) _ (@HeckeWeil.Money.payRight 40960000 _ q356 q354 q284 (@HeckeWeil.Money.payRight 40960000 _ _ q355 q284 (HeckeWeil.Money.payLeaf 0 40960000 q284)))
   have q534 := HeckeWeil.Money.payRight _ _ _ q522 _ (HeckeWeil.Money.payRight _ _ _ q531 _ q533)
   have q535 := HeckeWeil.Money.payRight _ _ _ q357 _ (@HeckeWeil.Money.payLeft 40960000 q359 _ q470 q285 (@HeckeWeil.Money.payRight 40960000 _ _ q358 q285 (@HeckeWeil.Money.payLeaf 40960000 40960000 q285)))
   have q536 := HeckeWeil.Money.payRight _ _ _ q522 _ (HeckeWeil.Money.payRight _ _ _ q531 _ q535)
   have q538 := HeckeWeil.Money.payLeaf 0 167255588988979673561517887044862711294853120000000 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   have q539 := HeckeWeil.Money.payRight _ _ _ q508 _ (HeckeWeil.Money.payRight _ _ _ q500 _ q538)
   let q540 := q358 + HeckeWeil.Money.scale 81920000 q285
   let q541 := q540 + q470
   have q542 := HeckeWeil.Money.payLeft _ _ _ (q352 + q101 + q356 + q541) _ (HeckeWeil.Money.payRight _ _ _ q530 _ q539)
   have q543 := HeckeWeil.Money.payLeft _ _ _ q541 _ (@HeckeWeil.Money.payLeft 167255588988979673561517887044862711294853120000000 _ q354 q356 q9
     (@HeckeWeil.Money.payRight 167255588988979673561517887044862711294853120000000 q101 q353 q352 q9 (@HeckeWeil.Money.payLeaf 0 167255588988979673561517887044862711294853120000000 q9)))
   have q544 := HeckeWeil.Money.payRight _ _ _ q522 _ (HeckeWeil.Money.payRight _ _ _ q531 _ q543)
   have q545 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q522 _ q542) q544
   have q546 := HeckeWeil.Money.payLeft _ _ _ q541 _ (@HeckeWeil.Money.payLeft 167255588988979673561517887044862711294853120000000 _ _ q356 q6 (@HeckeWeil.Money.payLeft 167255588988979673561517887044862711294853120000000 q352 _ q101 q6
     (@HeckeWeil.Money.payLeaf 167255588988979673561517887044862711294853120000000 167255588988979673561517887044862711294853120000000 q6)))
   let q547 := q500 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q548 := q530 + (q508 + q547)
   have q549 := HeckeWeil.Money.payRight _ _ _ q522 _ (HeckeWeil.Money.payRight _ _ _ q548 _ q546)
   have q552 := HeckeWeil.Money.payLeaf 0 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552 (ρ p)
   have q553 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 167255588988979673561517887044862711294853120000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q552
   have q554 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 167255588988979673561517887044862711294853120000000 1) _ q553
   have q555 := HeckeWeil.Money.payLeft _ _ _ q521 _ (HeckeWeil.Money.payLeft _ _ _ q495 _ q554)
   let q556 := HeckeWeil.Money.scale 334511177977959347123035774089725422589706240000000 q6
   let q557 := q556 + q101 + q356
   let q558 := q557 + q541
   let q559 := q548 + q558
   have q560 := HeckeWeil.Money.payLeaf 167255588988979673561517887044862711294853120000000 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552 1
   have q561 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 (ρ p) + HeckeWeil.Money.scale 167255588988979673561517887044862711294853120000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q560
   have q562 := HeckeWeil.Money.payLeft _ _ _ q521 _ (HeckeWeil.Money.payLeft _ _ _ q495 _ q561)
   have q564 := HeckeWeil.Money.payRight _ _ _
     (HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970588840600879475914770750241863889614729776013080552 1 + (HeckeWeil.Money.scale 0
     (ρ p) + HeckeWeil.Money.scale 167255588988979673561517887044862711294853120000000 (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) _
     (@HeckeWeil.Money.payLeft 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552 _ _ q494 _ q478)
   have q565 := HeckeWeil.Money.payLeft _ _ _ q559 _ (HeckeWeil.Money.payLeft _ _ _ q521 _ q564)
   let q566 := HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552
     (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 21575970979578377889435807428787289757036052616070000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q494
   have q567 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970588840600879475914770750241863889614729776013080552 1) _ q553
   have q568 := HeckeWeil.Money.payLeft _ _ _ q521 _ (HeckeWeil.Money.payLeft _ _ _ q566 _ q567)
   let q570 := HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970588840600879475914770750241863889614729776013080552 1 + q341
   let q571 := q570 + q566 + q521
   have q572 := HeckeWeil.Money.payRight _ _ _ q571 _ (@HeckeWeil.Money.payLeft 40960000 _ q548 q558 _ (@HeckeWeil.Money.payRight 40960000 _ _ q530 _ (@HeckeWeil.Money.payLeft 40960000 _ q508 q547 _
     (HeckeWeil.Money.payRight _ _ _ q505 _ q504))))
   let q573 := q505 + HeckeWeil.Money.scale 40960000 (log (HeckeWeil.Money.NormLemma.qp 4 0))
   let q574 := q530 + (q573 + q547)
   let q575 := q574 + q558
   let q576 := q571 + q575
   have q577 := HeckeWeil.Money.payScale 10000 4096 q576 (q571 + q559) (log (HeckeWeil.Money.NormLemma.qp 4 0)) q572
   have q578 := HeckeWeil.Money.payLeaf 21575970979578377889435807428787289757036052616070000 95110000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q579 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552
     (HeckeWeil.Money.NormLemma.qp 0 1)) _ q578
   have q580 := HeckeWeil.Money.payRight _ _ _ q570 _ (HeckeWeil.Money.payLeft _ _ _ q494 _ q579)
   have q581 := HeckeWeil.Money.payLeft _ _ _ q575 _ (HeckeWeil.Money.payLeft _ _ _ q521 _ q580)
   let q582 := q570 + (HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552
     (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 21575970979578377889435807428787289757036052711180000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q494)
   let q583 := q582 + q521
   have q584 := HeckeWeil.Money.payScale 10000 9511 q576 (q583 + q575) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q581
   have q585 := HeckeWeil.Money.payRight _ _ _ q557 _ (@HeckeWeil.Money.payRight 167255588988979673561517887044862711294853120000000 q453 q470 q540 _ (@HeckeWeil.Money.payRight 167255588988979673561517887044862711294853120000000 _ _ q452 _
     (@HeckeWeil.Money.payLeaf 167255588988979673561517887044862711294853120000000 167255588988979673561517887044862711294853120000000 _)))
   have q586 := HeckeWeil.Money.payRight _ _ _ q583 _ (HeckeWeil.Money.payRight _ _ _ q574 _ q585)
   let q587 := q540 + q453
   have q588 := HeckeWeil.Money.payLeft _ _ _ q587 _ (@HeckeWeil.Money.payLeft 167255588988979673561517887044862711294853120000000 _ _ q356 q9 (@HeckeWeil.Money.payRight 167255588988979673561517887044862711294853120000000 q101 q353 q556 q9
     (@HeckeWeil.Money.payLeaf 0 167255588988979673561517887044862711294853120000000 q9)))
   have q589 := HeckeWeil.Money.payRight _ _ _ q583 _ (HeckeWeil.Money.payRight _ _ _ q574 _ q588)
   let q592 := q556 + q353 + q356
   let q593 := q592 + q587
   have q594 := HeckeWeil.Money.payLeft _ _ _ q593 _ (@HeckeWeil.Money.payRight 491520000000 _ _ q530 q23 (@HeckeWeil.Money.payRight 491520000000 _ q547 q573 q23 (@HeckeWeil.Money.payLeft 491520000000 q350 q500 _ q23 q491)))
   let q595 := q350 + HeckeWeil.Money.scale 0 (log (log (HeckeWeil.Money.NormLemma.qp 1 0)))
   let q596 := q530 + (q573 + q595)
   have q597 := HeckeWeil.Money.payLeft _ _ _ (q596 + q593) _ (@HeckeWeil.Money.payRight 491520000000 q521 _ q582 q25 (@HeckeWeil.Money.payLeft 491520000000 q425 _ q520 q25 (@HeckeWeil.Money.payLeft 491520000000 q364 q365 q375 q25 q338)))
   have q599 := HeckeWeil.Money.payRight _ _ _ q358 _ (HeckeWeil.Money.payLeaf 40960000 40960000 q285)
   have q600 := HeckeWeil.Money.payRight _ _ _ q592 _ (HeckeWeil.Money.payLeft _ _ _ q453 _ q599)
   let q601 := q365 + q375
   let q602 := q601 + q520
   have q603 := HeckeWeil.Money.payRight _ _ _ (q582 + q602) _ (HeckeWeil.Money.payRight _ _ _ q596 _ q600)
   have q604 := HeckeWeil.Money.payLeaf 334511177977959347123035774089725422589706199040000 40960000 (log 1)
   have q605 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552
     (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 21575970979578377889435807428787289757036052711180000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ (HeckeWeil.Money.payRight _ _ _ q93 _ q604)
   have q606 := HeckeWeil.Money.payLeft _ _ _ q602 _ (HeckeWeil.Money.payRight _ _ _ q570 _ q605)
   have q607 := HeckeWeil.Money.payLeft _ _ _ (q596 + (q592 + (q359 + q453))) _ q606
   let q609 := q93 + HeckeWeil.Money.scale 334511177977959347123035774089725422589706240000000 (log 1)
   let q610 := q570 + (HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552
     (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 21575970979578377889435807428787289757036052711180000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q609)
   have q611 := HeckeWeil.Money.payRight _ _ _ (q610 + q602) _ (@HeckeWeil.Money.payRight 40960000 _ _ q596 q298 (@HeckeWeil.Money.payRight 40960000 q360 _ q592 q298 (@HeckeWeil.Money.payRight 40960000 _ q453 q359 q298 q446)))
   let q612 := q592 + q360
   let q613 := q596 + q612
   have q614 := HeckeWeil.Money.payLeft _ _ _ q613 _ (@HeckeWeil.Money.payRight 40960000 q602 _ q610 q299 (@HeckeWeil.Money.payRight 40960000 q520 _ q601 q299 (@HeckeWeil.Money.payRight 40960000 q407 _ _ q299 q402)))
   let q615 := q601 + q335
   let q616 := q610 + q615
   have q617 := HeckeWeil.Money.payRight _ _ _ q616 _ (@HeckeWeil.Money.payLeft 40960000 q596 _ q612 q295 (@HeckeWeil.Money.payRight 40960000 _ _ q530 q295 (@HeckeWeil.Money.payLeft 40960000 q573 q349 q595 q295 q501)))
   have q620 := HeckeWeil.Money.payLeft _ _ _ q360 _ (@HeckeWeil.Money.payLeft 167255588988979673561517887044862711294853120000000 q354 _ q356 q6
     (@HeckeWeil.Money.payLeft 167255588988979673561517887044862711294853120000000 q352 q556 q353 q6 (@HeckeWeil.Money.payLeaf 167255588988979673561517887044862711294853120000000 167255588988979673561517887044862711294853120000000 q6)))
   let q621 := q530 + (q349 + q595)
   let q622 := HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552 1 + q341
   let q623 := HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552
     (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 42984686370167776105310096970529716802777252071180000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q609
   let q624 := q622 + q623 + q615
   have q625 := HeckeWeil.Money.payRight _ _ _ q624 _ (HeckeWeil.Money.payRight _ _ _ q621 _ q620)
   have q626 := HeckeWeil.Money.payLeaf 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552 167255588988979673561517887044862711294853120000000 1
   have q627 := HeckeWeil.Money.payLeft _ _ _ q623 _ (HeckeWeil.Money.payLeft _ _ _ q341 _ q626)
   let q628 := q621 + q612
   have q629 := HeckeWeil.Money.payLeft _ _ _ q628 _ (HeckeWeil.Money.payLeft _ _ _ q615 _ q627)
   have q630 := HeckeWeil.Money.payLeaf 21575970979578377889435807428787289757036052711180000 21408715390589398215874289541742427045741199360000000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q631 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552
     (HeckeWeil.Money.NormLemma.qp 0 1)) _ q630
   have q632 := HeckeWeil.Money.payRight _ _ _ q570 _ (HeckeWeil.Money.payLeft _ _ _ q609 _ q631)
   have q633 := HeckeWeil.Money.payLeft _ _ _ q628 _ (HeckeWeil.Money.payLeft _ _ _ q615 _ q632)
   let q634 := q616 + q628
   have q635 := HeckeWeil.Money.payScale 167255588988979673561517887044862711294853120000000 128 q634 (q570 + q623 + q615 + q628) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q633
   have q636 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payPlus _ _ _ _ _ _ q625 q629) (HeckeWeil.Money.payNeg _ _ _ _ q635)
   let q637 := q621 + q361
   have q638 := HeckeWeil.Money.payScale 491520000000 340282366920938463463374607431768211456 (q624 + q637) q634 q213 q636
   have q639 := HeckeWeil.Money.payLeft _ _ _ q615 _ (@HeckeWeil.Money.payRight 491520000000 q623 _ q622 q5 (@HeckeWeil.Money.payRight 491520000000 q609 _ _ q5 (@HeckeWeil.Money.payLeft 491520000000 q93 _ _ q5
     (HeckeWeil.Money.payLeaf 0 491520000000 q5))))
   have q641 := HeckeWeil.Money.payLeaf 167255588988979673561517887044862711294853120000000 167255588988979673561517887044862711294853120000000 (log 1)
   have q642 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 491520000000 q5) _ q641
   have q643 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552
     (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 42984686370167776105310096970529716802777252071180000 (log (HeckeWeil.Money.NormLemma.qp 1 0))) _ q642
   have q644 := HeckeWeil.Money.payLeft _ _ _ q615 _ (HeckeWeil.Money.payRight _ _ _ q622 _ q643)
   have q645 := HeckeWeil.Money.payLeaf 42984686370167776105310096970529716802777252071180000 167255588988979673561517887044862711294853120000000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q646 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552
     (HeckeWeil.Money.NormLemma.qp 0 1)) _ q645
   have q647 := HeckeWeil.Money.payRight _ _ _ q622 _ (HeckeWeil.Money.payLeft _ _ _ q342 _ q646)
   have q648 := HeckeWeil.Money.payLeft _ _ _ q637 _ (HeckeWeil.Money.payLeft _ _ _ q615 _ q647)
   let q649 := q622 + (HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552
     (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 43151941959156755778871614857574579514072105191180000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q342) + q615
   have q650 := HeckeWeil.Money.payScale 167255588988979673561517887044862711294853120000000 1
     (q622 + (HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552
     (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 42984686370167776105310096970529716802777252071180000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q342) + q615 + q637) (q649 + q637) (log
     (HeckeWeil.Money.NormLemma.qp 1 0)) q648
   have q651 := HeckeWeil.Money.payLeft _ _ _ q361 _ (@HeckeWeil.Money.payRight 167255588988979673561517887044862711294853120000000 _ q351 q530 _ (@HeckeWeil.Money.payRight 167255588988979673561517887044862711294853120000000 q595 _ q349 _
     (@HeckeWeil.Money.payRight 167255588988979673561517887044862711294853120000000 _ _ q350 _ q538)))
   have q652 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q650 (HeckeWeil.Money.payRight _ _ _ q649 _ q651)
   have q654 := HeckeWeil.Money.payLeft _ _ _ q351 _ (@HeckeWeil.Money.payRight 40960000 q348 _ q346 q21 (@HeckeWeil.Money.payLeft 40960000 _ _ q347 q21 (@HeckeWeil.Money.payLeaf 40960000 40960000 q21)))
   have q655 := HeckeWeil.Money.payRight _ _ _ q649 _ (HeckeWeil.Money.payLeft _ _ _ q361 _ q654)
   have q656 := HeckeWeil.Money.payLeaf 43151941959156755778871614857574579514072105191180000 40960000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q657 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552
     (HeckeWeil.Money.NormLemma.qp 0 1)) _ q656
   have q658 := HeckeWeil.Money.payRight _ _ _ q622 _ (HeckeWeil.Money.payLeft _ _ _ q342 _ q657)
   have q659 := HeckeWeil.Money.payLeft _ _ _ q362 _ (HeckeWeil.Money.payLeft _ _ _ q615 _ q658)
   let q660 := q622 + (HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552
     (HeckeWeil.Money.NormLemma.qp 0 1) + HeckeWeil.Money.scale 43151941959156755778871614857574579514072105232140000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q342)
   have q661 := HeckeWeil.Money.payScale 40960000 1 (q649 + q362) (q660 + q615 + q362) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q659
   have q662 := HeckeWeil.Money.payRight _ _ _ q365 _ (@HeckeWeil.Money.payLeft 40960000 q374 _ q336 q26 (@HeckeWeil.Money.payLeaf 0 40960000 q26))
   have q663 := HeckeWeil.Money.payRight _ _ _ q660 _ (HeckeWeil.Money.payLeft _ _ _ q335 _ q662)
   have q664 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q661 (HeckeWeil.Money.payLeft _ _ _ q362 _ q663)
   have q665 := HeckeWeil.Money.payLeaf 21575970979578377889435807428787289757036052616070000 21575970979578377889435807428787289757036052616070000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q666 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552
     (HeckeWeil.Money.NormLemma.qp 0 1)) _ q665
   have q667 := HeckeWeil.Money.payRight _ _ _ q622 _ (HeckeWeil.Money.payLeft _ _ _ q342 _ q666)
   have q668 := HeckeWeil.Money.payLeft _ _ _ q362 _ (HeckeWeil.Money.payLeft _ _ _ q366 _ q667)
   let q669 := q622 + q343 + q366 + q362
   have q670 := HeckeWeil.Money.payScale 2157597097957837788943580742878728975703605261607 10000 q669 (q660 + q366 + q362) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q668
   have q671 := HeckeWeil.Money.payLeft _ _ _ q366 _ (@HeckeWeil.Money.payLeft 14956463083043731552956901709635349259577391673459724 q622 _ q343 _ (@HeckeWeil.Money.payLeft 14956463083043731552956901709635349259577391673459724 _ _ q341 _
     (@HeckeWeil.Money.payLeaf 3345111779779593471230357740897254225897062399999999999999999999999999999999999999999999999999999970421585011890496241209232354819026903434922893080552 14956463083043731552956901709635349259577391673459724 _)))
   have q672 := HeckeWeil.Money.payScale 2157597097957837788943580742878728975703605261607 6932 q669 q367 1 (HeckeWeil.Money.payLeft _ _ _ q362 _ q671)
   have q679 := fun (q276 : log 1 < HeckeWeil.Money.scale 1 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + log (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q277 : HeckeWeil.Money.scale 340282366920938463463374607431768211456 q213 ≤ q5)
     (q278 : q6 = log (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q9) (q279 : q283 = q284 + q285) (q286 : q288 < q295) (q296 : q298 ≤ q299) (q300 : q301 = q302 + q21) (q303 : q304 = q305 + q301) (q306 : q285 < log 1) (q307 : q295 = log
     (HeckeWeil.Money.NormLemma.qp 4 0) + q304) (q308 : q23 ≤ q25) (q309 : q23 = q5) (q310 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q9) (q311 : HeckeWeil.Money.scale 4096 (log
     (HeckeWeil.Money.NormLemma.qp 4 0)) ≤ HeckeWeil.Money.scale 9511 (log (HeckeWeil.Money.NormLemma.qp 1 0))) (q312 : HeckeWeil.Money.scale 10000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) < HeckeWeil.Money.scale 6932 1) (q313 : log 1 = 0)
     (q314 : HeckeWeil.Money.NormLemma.qp 0 1 < ρ p) (q315 : ρ p < 1) (q316 : HeckeWeil.Money.scale 2 (HeckeWeil.Money.NormLemma.qp 0 1) = HeckeWeil.Money.scale 1 1) (q317 : log (rexp
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     (q318 : HeckeWeil.Money.scale 1
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
     (q319 : q298 = -q283) (q320 : q284 = -q321) (q322 : q321 = HeckeWeil.Money.scale 80 q33) (q323 : q302 = -q324) (q325 : q324 = HeckeWeil.Money.scale 1000 q33) (q326 : q305 = -q299) (q327 : q288 = -q328)
     (q329 : q328 = HeckeWeil.Money.scale 850 q33) (q330 : q26 = HeckeWeil.Money.scale 110 q33) (q331 : q33 = HeckeWeil.Money.scale 100 q25) => have q371 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q368 q370 (HeckeWeil.Money.flipEq _ _ q331) :);
     have q380 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q362 _ q373) q379 (HeckeWeil.Money.weakenEq _ _ q330) :); have q388 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q382 q387 (HeckeWeil.Money.weakenEq _ _ q329) :);
     have q396 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q391 (HeckeWeil.Money.payLeft _ _ _ q362 _ q395) (@HeckeWeil.Money.flipEq q288 _ q327) :); have q397 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q371 q380)
     (HeckeWeil.Money.stepLL _ _ _ q388 q396) :); have q406 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q362 _ q401) (HeckeWeil.Money.payNeg _ _ _ _ q405) (HeckeWeil.Money.weakenEq _ _ q326) :);
     have q416 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q413 q415 (HeckeWeil.Money.flipEq _ _ q325) :); have q419 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q418 (@HeckeWeil.Money.payNeg 40960000 _ _ q324
     (@HeckeWeil.Money.payLeft 40960000 q412 _ _ q324 (HeckeWeil.Money.payRight _ _ _ q344 _ q414))) (@HeckeWeil.Money.weakenEq q302 _ q323) :); have q431 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q428 q430 (HeckeWeil.Money.flipEq _ _ q322) :);
     have q432 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q406 q416) (HeckeWeil.Money.stepLL _ _ _ q419 q431) :); have q439 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q435 (HeckeWeil.Money.payNeg _ _ _ _ q438)
     (@HeckeWeil.Money.weakenEq q284 _ q320) :); have q449 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q444 q448 (@HeckeWeil.Money.flipEq q298 _ q319) :); have q463 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q458 q462
     (@HeckeWeil.Money.flipEq _ _ q318) :); have q466 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q454 _ q461) q465 (@HeckeWeil.Money.flipEq _ _ q317) :); have q467 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.stepLL _ _ _ q439 q449) (HeckeWeil.Money.stepLL _ _ _ q463 q466) :); have q482 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q476 q481 (HeckeWeil.Money.flipEq _ _ q316) :); have q487 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (@HeckeWeil.Money.payZero 167255588988979673561517887044862711294853079040000 _) (HeckeWeil.Money.payLeft _ _ _ q472 _ q486) (HeckeWeil.Money.flipEq _ _ q313) :); have q499 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payLeft _ _ _ q472 _ q490) q498 (HeckeWeil.Money.flipEq _ _ q309) :); have q514 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q497 _ q503) q513 (@HeckeWeil.Money.weakenEq q295 _ q307) :);
     have q515 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q482 q487) (HeckeWeil.Money.stepLL _ _ _ q499 q514) :); have q516 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q397 q432)
     (HeckeWeil.Money.stepLL _ _ _ q467 q515) :); have q524 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q497 _ q512) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q517 q523) (@HeckeWeil.Money.weakenEq q304 _ q303) :);
     have q529 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q523 (HeckeWeil.Money.payPlus _ _ _ _ _ _ q526 q528) (@HeckeWeil.Money.weakenEq q301 _ q300) :); have q537 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q522 _ q532) (HeckeWeil.Money.payPlus _ _ _ _ _ _ q534 q536) (@HeckeWeil.Money.weakenEq q283 _ q279) :); have q550 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q545 q549 (@HeckeWeil.Money.flipEq q6 _ q278) :);
     have q551 := (HeckeWeil.Money.stepLL _ _ _ (HeckeWeil.Money.stepLL _ _ _ q524 q529) (HeckeWeil.Money.stepLL _ _ _ q537 q550) :); have q563 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q559 _ q555)
     (HeckeWeil.Money.payLeft _ _ _ q559 _ q562) q315 :); have q569 := (HeckeWeil.Money.payLt _ _ _ _ _ _ q565 (HeckeWeil.Money.payLeft _ _ _ q559 _ q568) q314 :); have q590 := (HeckeWeil.Money.stepLL _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q577 q584 q311) (HeckeWeil.Money.payLe _ _ _ _ _ _ q586 q589 q310) :); have q591 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.stepTT _ _ _ q563 q569) q590 :);
     have q598 := (HeckeWeil.Money.payLe _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q583 _ q594) q597 q308 :); have q608 := (HeckeWeil.Money.stepLT _ _ _ q598 (HeckeWeil.Money.payLt _ _ _ _ _ _ q603 q607 q306) :);
     have q618 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 40960000 _ _ q613 q288 (@HeckeWeil.Money.payRight 40960000 _ _ q610 q288 (@HeckeWeil.Money.payRight 40960000 q335 _ q601 q288 q394))) q617 q286 :);
     have q619 := (HeckeWeil.Money.stepLT _ _ _ (HeckeWeil.Money.payLe _ _ _ _ _ _ q611 q614 q296) q618 :); have q640 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q638 (HeckeWeil.Money.payLeft _ _ _ q637 _ q639) q277 :);
     have q653 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q637 _ q644) q652 q276 :); have q678 := (fun (q332 : q21 ≤ q333) => have q673 := (HeckeWeil.Money.stepLT _ _ _
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q655 q664 q332) (HeckeWeil.Money.payLt _ _ _ _ _ _ q670 q672 q312) :); have q674 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q640 q653) q673 :);
     have q675 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepTT _ _ _ q608 q619) q674 :); have q676 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.stepLT _ _ _ q551 q591) q675 :); (HeckeWeil.Money.crash _
     (HeckeWeil.Money.stepLT _ _ _ q516 q676) :) :); (HeckeWeil.Money.refuteLe _ _ q678 :)
   have q684 := fun (q680 : 0 < q297) => have q683 := (fun (q681 : q282 ≤ 0) => have q682 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame q282) q681 :); (HeckeWeil.Money.absurdLe _ _ q682 q680 :) :);
     (HeckeWeil.Money.refuteLe _ _ q683 :)
   have q689 := fun (q685 : 0 < q289) => have q688 := (fun (q686 : K p ≤ 0) => have q687 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.invSame (K p)) q686 :); (HeckeWeil.Money.absurdLe _ _ q687 q685 :) :);
     (HeckeWeil.Money.refuteLe _ _ q688 :)
   have q695 := fun (q690 : 0 < q293) (q691 : 0 ≤ q292) => have q694 := (fun (q692 : q289 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulBN _ _ q692 q691) q690 :); (HeckeWeil.Money.refuteLe _ _ q694 :)
   have q700 := fun (q696 : 0 < q294) => have q699 := (fun (q697 : q293 ≤ 0) => have q698 := (HeckeWeil.Money.DB.Same.np (HeckeWeil.Money.DB.scaleSame 4 0 q293) q697 :); (HeckeWeil.Money.absurdLe _ _ q698 q696 :) :);
     (HeckeWeil.Money.refuteLe _ _ q699 :)
   have q701 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q287) (HeckeWeil.Money.DB.evenNN q14 425)
   have q702 := HeckeWeil.Money.Translate.nceil (Param.P p ^ 110 :)
   have q703 := HeckeWeil.Money.Translate.zceil (Param.P p ^ 110 :)
   have q704 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ (HeckeWeil.Money.NormLemma.rr q13) (HeckeWeil.Money.NormLemma.qp_nat 99)
   have q705 := HeckeWeil.Money.NormLemma.tr _ _ _ q704 (HeckeWeil.Money.NormLemma.rpnat q13 99)
   have q706 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q13 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ (HeckeWeil.Money.Translate.rpowN (Param.X p) 100) q705
   have q707 := HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q706 (HeckeWeil.Money.NormLemma.qp_nat 109)
   have q708 := HeckeWeil.Money.NormLemma.tr _ _ _ q707 (HeckeWeil.Money.NormLemma.rpnat q14 109)
   let q709 := Param.X p ^ 100
   have q710 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q709 (Nat.cast (OfNat.ofNat (nat_lit 110)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 110) q708
   have q711 := HeckeWeil.Money.NormLemma.co (fun x => Int.cast ⌊x⌋) _ _ (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q710)
   have q712 := HeckeWeil.Money.NormLemma.tr _ _ _ q703 (HeckeWeil.Money.NormLemma.co Neg.neg _ _ q711)
   have q713 := HeckeWeil.Money.NormLemma.co₂ max _ _ _ _ q712 (HeckeWeil.Money.NormLemma.rr 0)
   have q714 := HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q702 q713) (HeckeWeil.Money.NormLemma.rr 1)
   have q715 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 1000 :)
   have q716 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q709 (Nat.cast (OfNat.ofNat (nat_lit 1000)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 1000) (@HeckeWeil.Money.NormLemma.tr _ _ q290
     (@HeckeWeil.Money.NormLemma.co₂ _ q709 q14 _ _ q706 (@HeckeWeil.Money.NormLemma.qp_nat 999)) (@HeckeWeil.Money.NormLemma.rpnat q14 999))
   have q717 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q716)
   have q718 := HeckeWeil.Money.NormLemma.tr _ _ _ q717 (HeckeWeil.Money.NormLemma.ti1' q291)
   have q719 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.qp_nat 4) (HeckeWeil.Money.NormLemma.tr _ _ _ q715 q718)
   have q720 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q719 (HeckeWeil.Money.NormLemma.rr q289)
   have q721 := HeckeWeil.Money.NormLemma.tr _ _ _ q720 (@HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.tiass _ q291 q289) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@HeckeWeil.Money.NormLemma.rr _)
     (@HeckeWeil.Money.NormLemma.ticomm q291 q289)))
   have q722 := HeckeWeil.Money.NormLemma.tr _ (5 * (1 / Param.P p ^ 1000) * q289 :) _ (HeckeWeil.Money.Translate.rdiv (5 * δ p) (K p)) q721
   have q723 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q714 q722
   have q724 := HeckeWeil.Money.NormLemma.tr _ _ _ (@HeckeWeil.Money.NormLemma.ticomm q20 _) (@HeckeWeil.Money.NormLemma.tr _ _ q294 (@HeckeWeil.Money.NormLemma.tiass _ _ q20) (@HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q293
     (@HeckeWeil.Money.NormLemma.rr _) (@HeckeWeil.Money.NormLemma.tiass q289 q291 q20)))
   have q725 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 850 :)
   have q726 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q709 (Nat.cast (OfNat.ofNat (nat_lit 850)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 850) (@HeckeWeil.Money.NormLemma.tr _ _ q287
     (@HeckeWeil.Money.NormLemma.co₂ _ q709 q14 _ _ q706 (@HeckeWeil.Money.NormLemma.qp_nat 849)) (@HeckeWeil.Money.NormLemma.rpnat q14 849))
   have q727 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q726)
   have q728 := HeckeWeil.Money.NormLemma.tr _ _ _ q727 (HeckeWeil.Money.NormLemma.ti1' (q287⁻¹))
   have q729 := HeckeWeil.Money.Translate.r_le q3 _ _ _ (HeckeWeil.Money.NormLemma.tr _ _ _ q723 q724) (HeckeWeil.Money.NormLemma.tr _ _ _ q725 q728)
   have q732 := HeckeWeil.Money.DB.Same.nn (HeckeWeil.Money.DB.invSame q290) (HeckeWeil.Money.DB.evenNN q14 500)
   have q733 := HeckeWeil.Money.relax _ _ HeckeWeil.Money.DB.onePos
   have q734 := HeckeWeil.Money.DB.addNN _ _ (HeckeWeil.Money.DB.maxB q18 0) q733
   have q736 := HeckeWeil.Money.Translate.rdiv 1 (Param.P p ^ 80 :)
   have q737 := HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q709 (Nat.cast (OfNat.ofNat (nat_lit 80)))) _ (HeckeWeil.Money.Translate.rpowN (Param.P p) 80) (@HeckeWeil.Money.NormLemma.tr _ _ q280
     (@HeckeWeil.Money.NormLemma.co₂ _ q709 q14 _ _ q706 (@HeckeWeil.Money.NormLemma.qp_nat 79)) (@HeckeWeil.Money.NormLemma.rpnat q14 79))
   have q738 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q737)
   have q739 := HeckeWeil.Money.NormLemma.tr _ _ _ q738 (HeckeWeil.Money.NormLemma.ti1' q281)
   have q740 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr (ρ p)) (HeckeWeil.Money.NormLemma.tr _ _ _ q736 q739)
   have q741 := HeckeWeil.Money.NormLemma.tr _ _ _ q740 (HeckeWeil.Money.NormLemma.ticomm (ρ p) q281)
   have q742 := HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (HeckeWeil.Money.NormLemma.rr 1) (HeckeWeil.Money.NormLemma.co Inv.inv _ _ q741)
   have q743 := HeckeWeil.Money.NormLemma.tr _ _ _ q742 (HeckeWeil.Money.NormLemma.ti1' q297)
   have q744 := HeckeWeil.Money.NormLemma.tr _ (1 * (ρ p * (1 / Param.P p ^ 80))⁻¹ :) _ (HeckeWeil.Money.Translate.rdiv 1 (ρ p * θ p)) q743
   have q745 := HeckeWeil.Money.Translate.r_eq _ _ _ _ (HeckeWeil.Money.NormLemma.rr (K p)) q744
   have q746 := HeckeWeil.Money.weakenEq _ _ (HeckeWeil.Money.Translate.yes _ _ q745 (K_eq p))
   have q749 := HeckeWeil.Money.stepTL _ _ _ q188 (HeckeWeil.Money.flipEq _ _ q193)
   have q750 := HeckeWeil.Money.DB.evenPos _ 850 (HeckeWeil.Money.DB.evenPos _ 100 q749)
   have q751 := HeckeWeil.Money.DB.Same.pos (HeckeWeil.Money.DB.invSame q287) q750
   have q752 := HeckeWeil.Money.flipEq _ _ (HeckeWeil.Money.Translate.yes _ _ q745 (K_eq p))
   have q758 := fun (q753 : 0 < q293) (q754 : 0 ≤ q289) => have q757 := (fun (q755 : q292 ≤ 0) => HeckeWeil.Money.absurdLe _ _ (HeckeWeil.Money.DB.mulNB _ _ q754 q755) q753 :); (HeckeWeil.Money.refuteLe _ _ q757 :)
   have q760 := HeckeWeil.Money.relax _ _ (HeckeWeil.Money.NormLemma.qp_pos 0 1)
   have q761 := HeckeWeil.Money.DB.logPosLt _ _ (HeckeWeil.Money.stepLT _ _ _ q760 q150) (ρ_lt_one p)
   have q763 := HeckeWeil.Money.LogConst.powBound 4 1 4096 9511 rfl
   have q764 := HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
   have q766 := HeckeWeil.Money.payLeaf 9657213573216233593090571358913581841121280010000 20000 (log (HeckeWeil.Money.NormLemma.qp 1 0))
   have q767 := HeckeWeil.Money.payLeft _ _ _ q220 _ (HeckeWeil.Money.payLeft _ _ _ q32 _ q766)
   have q768 := HeckeWeil.Money.payLeft _ _ _ q40 _ (HeckeWeil.Money.payRight _ _ _ q210 _ q767)
   let q769 := HeckeWeil.Money.scale 9657213573216233593090571358913581841121280030000 (log (HeckeWeil.Money.NormLemma.qp 1 0)) + q32
   have q770 := HeckeWeil.Money.payScale 10000 2 q268 (q210 + (q769 + q220) + q40) (log (HeckeWeil.Money.NormLemma.qp 1 0)) q768
   have q771 := HeckeWeil.Money.payLeaf 37431060361303230980971206817494503260159990000 10000 (log 1)
   have q772 := HeckeWeil.Money.payRight _ _ _ q769 _ (HeckeWeil.Money.payLeft _ _ _ q34 _ q771)
   have q773 := HeckeWeil.Money.payLeft _ _ _ q40 _ (HeckeWeil.Money.payRight _ _ _ q210 _ q772)
   have q774 := HeckeWeil.Money.Bridge.dyadic _ _ _ (HeckeWeil.Money.Bridge.right 1) 2
   have q775 := HeckeWeil.Money.DB.addNP _ _ (HeckeWeil.Money.DB.maxB q18 0) HeckeWeil.Money.DB.onePos
   let q781 := HeckeWeil.Money.scale 2 q15
   let q784 := HeckeWeil.Money.scale 2 q18
   let q785 := HeckeWeil.Money.scale 2 q19
   let q786 := q785 + HeckeWeil.Money.scale 2 q20
   let q787 := HeckeWeil.Money.scale 2 q17 + q784 + q786
   have q788 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 2 q16) _ (HeckeWeil.Money.payLeaf 2 2 q15)
   have q789 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 1) _ q788
   have q790 := HeckeWeil.Money.payNeg _ _ _ _ (HeckeWeil.Money.payLeft _ _ _ q787 _ q789)
   have q791 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 q15) _ (HeckeWeil.Money.payLeaf 2 2 q16)
   have q792 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 4 1) _ q791
   let q794 := HeckeWeil.Money.scale 4 q16
   let q795 := HeckeWeil.Money.scale 4 q15 + q794
   let q796 := HeckeWeil.Money.scale 4 1 + q795
   have q797 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 q17) _ (HeckeWeil.Money.payLeaf 0 2 q18)
   have q798 := HeckeWeil.Money.payRight _ _ _ q796 _ (HeckeWeil.Money.payLeft _ _ _ q786 _ q797)
   have q799 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q18) _ (HeckeWeil.Money.payLeaf 0 2 q17)
   have q800 := HeckeWeil.Money.payRight _ _ _ q796 _ (HeckeWeil.Money.payLeft _ _ _ q786 _ q799)
   have q802 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q17 + HeckeWeil.Money.scale 0 q18) _ (@HeckeWeil.Money.payRight 2 _ _ q785 q20 (@HeckeWeil.Money.payLeaf 0 2 q20))
   have q803 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q20) _ (HeckeWeil.Money.payLeaf 2 2 q19)
   have q804 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q17 + HeckeWeil.Money.scale 0 q18) _ q803
   have q805 := HeckeWeil.Money.payPlus _ _ _ _ _ _ (HeckeWeil.Money.payRight _ _ _ q796 _ q804) (@HeckeWeil.Money.payLeft 2 q796 _ _ _ (@HeckeWeil.Money.payLeft 2 _ _ q795 _ (@HeckeWeil.Money.payLeaf 4 2 _)))
   let q808 := HeckeWeil.Money.scale 6 1 + q795
   have q809 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q17) _ (HeckeWeil.Money.payLeaf 0 2 q18)
   have q810 := HeckeWeil.Money.payLeft _ _ _ (q785 + HeckeWeil.Money.scale 0 q20) _ q809
   let q812 := q781 + q794
   let q813 := HeckeWeil.Money.scale 6 1 + q812
   let q814 := HeckeWeil.Money.scale 0 q17 + q784
   let q815 := q814 + (q785 + HeckeWeil.Money.scale 0 q20)
   have q816 := HeckeWeil.Money.payScale 1 2 (q813 + q815) (q808 + q815) q15 (@HeckeWeil.Money.payLeft 2 _ q808 _ q15 (@HeckeWeil.Money.payRight 2 _ q795 _ q15 (@HeckeWeil.Money.payLeft 2 q781 _ q794 q15 (HeckeWeil.Money.payLeaf 2 2 q15))))
   have q817 := HeckeWeil.Money.payRight _ _ _ q813 _ (@HeckeWeil.Money.payRight 1 _ _ q814 q20 (@HeckeWeil.Money.payRight 1 _ _ q785 q20 (@HeckeWeil.Money.payLeaf 0 1 q20)))
   let q819 := HeckeWeil.Money.scale 2 1 + q812
   let q820 := q814 + (q785 + HeckeWeil.Money.scale 1 q20)
   have q821 := HeckeWeil.Money.payScale 1 4 (q819 + q820) (q813 + q820) 1 (@HeckeWeil.Money.payLeft 4 _ q813 _ _ (@HeckeWeil.Money.payLeft 4 _ _ q812 _ (@HeckeWeil.Money.payLeaf 2 4 _)))
   have q822 := HeckeWeil.Money.payRight _ _ _ q819 _ (@HeckeWeil.Money.payRight 1 _ q786 q814 q20 (@HeckeWeil.Money.payRight 1 _ _ q785 q20 (@HeckeWeil.Money.payLeaf 1 1 q20)))
   have q823 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 2 1 + (q781 + HeckeWeil.Money.scale 2 q16)) _ (@HeckeWeil.Money.payLeft 2 q814 _ q786 q17 (@HeckeWeil.Money.payLeft 2 _ _ q784 q17 (HeckeWeil.Money.payLeaf 0 2 q17)))
   have q824 := HeckeWeil.Money.payLeft _ _ _ (q781 + HeckeWeil.Money.scale 2 q16) _ (HeckeWeil.Money.payLeaf 2 2 1)
   have q825 := HeckeWeil.Money.payPlus _ _ _ _ _ _ q823 (HeckeWeil.Money.payLeft _ _ _ q787 _ q824)
   have q830 := fun (q776 : q16 = q16) (q777 : q18 = q18) (q778 : q20 = q20) (q779 : q19 = q18) (q780 : q781 < q20) (q782 : q16 < q17 + 1) => have q793 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q790 (HeckeWeil.Money.payLeft _ _ _ q787 _ q792)
     (HeckeWeil.Money.flipEq _ _ q776) :); have q801 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q798 (HeckeWeil.Money.payNeg _ _ _ _ q800) (HeckeWeil.Money.weakenEq _ _ q777) :); have q806 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q796 _ q802) q805 (HeckeWeil.Money.weakenEq _ _ q778) :); have q807 := (HeckeWeil.Money.stepLL _ _ _ q793 (HeckeWeil.Money.stepLL _ _ _ q801 q806) :); have q811 := (HeckeWeil.Money.payLe _ _ _ _ _ _
     (HeckeWeil.Money.payRight _ _ _ q808 _ q804) (HeckeWeil.Money.payRight _ _ _ q808 _ q810) (HeckeWeil.Money.weakenEq _ _ q779) :); have q818 := (HeckeWeil.Money.stepLT _ _ _ q811 (HeckeWeil.Money.payLt _ _ _ _ _ _ q816 q817 q780) :);
     have q826 := (HeckeWeil.Money.payLt _ _ _ _ _ _ (@HeckeWeil.Money.payLeft 2 _ q819 _ q16 (@HeckeWeil.Money.payRight 2 _ q812 _ q16 (@HeckeWeil.Money.payRight 2 _ q794 q781 q16 (HeckeWeil.Money.payLeaf 2 2 q16)))) q825 q782 :);
     have q829 := (fun (q783 : HeckeWeil.Money.scale 4 1 < q20) => have q827 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q821 q822 q783) q826 :); have q828 := (HeckeWeil.Money.stepLT _ _ _ q807
     (HeckeWeil.Money.stepTT _ _ _ q818 q827) :); (HeckeWeil.Money.crash _ q828 :) :); (HeckeWeil.Money.refuteLt _ _ q829 :)
   have q835 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q17) _ (HeckeWeil.Money.payLeaf 0 1 q16)
   have q836 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q15) _ q835
   have q837 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q16 + HeckeWeil.Money.scale 1 q17) _ (HeckeWeil.Money.payLeaf 0 1 q15)
   have q839 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q16) _ (HeckeWeil.Money.payLeaf 0 1 q17)
   have q840 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q15) _ q839
   have q841 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 0 q17) _ (HeckeWeil.Money.payLeaf 0 1 q16)
   have q842 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 0 q15) _ q841
   have q844 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 0 q15 + (HeckeWeil.Money.scale 1 q16 + HeckeWeil.Money.scale 0 q17))
   have q845 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 1 q16 + HeckeWeil.Money.scale 0 q17) _ (HeckeWeil.Money.payLeaf 0 1 q15)
   have q846 := HeckeWeil.Money.payZero 1 (HeckeWeil.Money.scale 1 q15 + (HeckeWeil.Money.scale 1 q16 + HeckeWeil.Money.scale 0 q17))
   have q847 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q16) _ (HeckeWeil.Money.payLeaf 0 1 q17)
   have q848 := HeckeWeil.Money.payRight _ _ _ (HeckeWeil.Money.scale 1 q15) _ q847
   have q852 := fun (q831 : q16 = q16) (q832 : q17 ≤ q16) (q833 : 0 < q15) => have q838 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q836 (HeckeWeil.Money.payNeg _ _ _ _ q837) (HeckeWeil.Money.weakenEq _ _ q831) :);
     have q843 := (HeckeWeil.Money.stepLL _ _ _ q838 (HeckeWeil.Money.payLe _ _ _ _ _ _ q840 q842 q832) :); have q851 := (fun (q834 : 0 ≤ q17) => have q849 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q844 q845 q833)
     (HeckeWeil.Money.payLe _ _ _ _ _ _ q846 q848 q834) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q843 q849) :) :); (HeckeWeil.Money.refuteLe _ _ q851 :)
   have q853 := HeckeWeil.Money.DB.evenPos _ 110 (HeckeWeil.Money.DB.evenPos _ 100 q749)
   have q854 := HeckeWeil.Money.protectCut _ q852 (HeckeWeil.Money.NormLemma.rr q16) (HeckeWeil.Money.DB.floorA q16) q853
   have q855 := HeckeWeil.Money.DB.negLe _ (HeckeWeil.Money.relax _ _ q854)
   have q861 := fun (q856 : q333 < q21) (q857 : 0 < q20) => have q860 := (fun (q858 : q20 ≤ q781) => HeckeWeil.Money.absurdLe _ _ (@HeckeWeil.Money.Bridge.cmpLe _ q20 q21 (HeckeWeil.Money.Bridge.right q20) _ q781 q333
     (@HeckeWeil.Money.Bridge.dyadic _ q15 q26 (@HeckeWeil.Money.Bridge.right q15) 1) q857 q858) q856 :); (HeckeWeil.Money.refuteLe _ _ q860 :)
   have q865 := HeckeWeil.Money.payRight _ _ _ q210 _ (@HeckeWeil.Money.payLeft 4828606786608116796545285679456790920560640010000 _ q769 q35 _ (@HeckeWeil.Money.payLeft 4828606786608116796545285679456790920560640010000 _ _ q32 _
     (@HeckeWeil.Money.payLeaf 4828606786608116796545285679456790920560640020000 4828606786608116796545285679456790920560640010000 _)))
   let q866 := q210 + q36 + q40
   have q867 := HeckeWeil.Money.payScale 482860678660811679654528567945679092056064001 10000 q866 (q210 + (q769 + q35) + q40) (log (HeckeWeil.Money.NormLemma.qp 1 0)) (HeckeWeil.Money.payLeft _ _ _ q40 _ q865)
   have q868 := HeckeWeil.Money.payLeaf 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136 3347190224476746563365192032999447466132635654932 1
   have q869 := HeckeWeil.Money.payLeft _ _ _ (HeckeWeil.Money.scale 37431060361303230980971206817494503260160000000
     (HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + HeckeWeil.Money.scale 748621207226064619619424136349890065203199999999999999999999999999999999999999999999999999999999993380481671769113335231558347636094074255048690136
     (HeckeWeil.Money.NormLemma.qp 0 1)) _ (HeckeWeil.Money.payLeft _ _ _ q30 _ q868)
   have q870 := HeckeWeil.Money.payLeft _ _ _ q40 _ (HeckeWeil.Money.payLeft _ _ _ q36 _ q869)
   have q871 := HeckeWeil.Money.payScale 482860678660811679654528567945679092056064001 6932 q866 q41 1 q870
   have q872 := HeckeWeil.Money.payLt _ _ _ _ _ _ q867 q871 HeckeWeil.Money.LogConst.upper
   have q876 := fun (q1 : (¬q3 ≤ 1 / Param.P p ^ 850 :)) => have q730 := (HeckeWeil.Money.refuteLe _ _ (HeckeWeil.Money.Translate.no _ _ q729 q1) :); have q731 := (HeckeWeil.Money.protectCut _ q700
     (HeckeWeil.Money.stepLT _ _ _ q701 q730) :); have q735 := (HeckeWeil.Money.protectCut _ q695 q731 (HeckeWeil.Money.DB.mulNN _ _ q732 q734) :); have q747 := (HeckeWeil.Money.stepTL _ _ _ (HeckeWeil.Money.protectCut _ q689 q735) q746 :);
     have q748 := (HeckeWeil.Money.DB.mulLogP _ _ (HeckeWeil.Money.protectCut _ q684 q747) :); have q759 := (HeckeWeil.Money.protectCut _ q758 q731 (HeckeWeil.Money.relax _ _ q735) :); have q762 := (HeckeWeil.Money.DB.mulLogP _ _
     (HeckeWeil.Money.stepLT _ _ _ q701 q730) :); have q765 := (HeckeWeil.Money.protectCut _ q679 q262 (@HeckeWeil.Money.Bridge.tangent _ q5 q6 (@HeckeWeil.Money.Bridge.right q5) 128 q159) (HeckeWeil.Money.DB.mulLogP _ _ q159) q748
     (HeckeWeil.Money.DB.logPosLt _ _ q751 q730) (HeckeWeil.Money.DB.logPosLe _ _ q747 q752) (HeckeWeil.Money.DB.mulLogP _ _ q759) (HeckeWeil.Money.DB.mulLogP _ _ q731) q761 q762 q194 (HeckeWeil.Money.DB.rpLog _ _ _ q96 q97)
     (@HeckeWeil.Money.DB.logPosLe _ q4 (@exp_pos _) q158) q763 HeckeWeil.Money.LogConst.upper log_one q150 (ρ_lt_one p) (HeckeWeil.Money.DB.qVal 0 1) (@log_exp _) q764 (log_inv q282) (log_inv q280) (HeckeWeil.Money.DB.powLog q14 80)
     (log_inv q290) (HeckeWeil.Money.DB.powLog q14 1000) (log_inv (K p)) (log_inv q287) (HeckeWeil.Money.DB.powLog q14 850) (HeckeWeil.Money.DB.powLog q14 110) (HeckeWeil.Money.DB.powLog q13 100) :);
     have q862 := (HeckeWeil.Money.protectCut _ q830 (HeckeWeil.Money.NormLemma.rr q16) (HeckeWeil.Money.NormLemma.rr q18) (HeckeWeil.Money.NormLemma.rr q20) (HeckeWeil.Money.DB.maxL _ _ q855) (HeckeWeil.Money.protectCut _ q861 q765 q775)
     (HeckeWeil.Money.DB.floorB q16) :); have q863 := (HeckeWeil.Money.Bridge.cmpLe _ _ _ (HeckeWeil.Money.Bridge.right q20) _ (HeckeWeil.Money.scale 4 1) _ q774 q775 q862 :); have q864 := (HeckeWeil.Money.payLe _ _ _ _ _ _ q275
     (HeckeWeil.Money.payPlus _ _ _ _ _ _ q770 q773) q863 :); have q873 := (HeckeWeil.Money.stepTT _ _ _ (HeckeWeil.Money.payLt _ _ _ _ _ _ q272 q275 q765) (HeckeWeil.Money.stepLT _ _ _ q864 q872) :);
     have q874 := (HeckeWeil.Money.stepTT _ _ _ q196 (HeckeWeil.Money.stepTT _ _ _ q263 q873) :); (HeckeWeil.Money.crash _ (HeckeWeil.Money.stepLT _ _ _ q162 q874) :)
   exact Classical.byContradiction q876)

end OAI.NumberTheory.ShaFiniteness.Thermal.Frame
