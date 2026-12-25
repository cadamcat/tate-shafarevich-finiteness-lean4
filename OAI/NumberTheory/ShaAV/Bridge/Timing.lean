-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module

public import OAI.NumberTheory.ShaAV.SF.Base
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.Bertrand

/-!
# Synchronizing parameters and periods

Adapted from `ShaFiniteness.Spec.{Timing,Cube}`, with dimension factor and
slightly stronger lower bound.
-/

@[expose] public section
noncomputable section

namespace SAV.Bridge

open OAI.NumberTheory.ShaFiniteness

open Real Filter

structure Timing (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes) (m : ℕ) : Prop where
  clean : p ∉ S
  low : u.P ≤ log p.val
  high : log p.val ≤ 2 * u.P
  ple : p.val ≤ m
  lo : 2 * u.P ^ 101 ≤ log m
  hi : log m ≤ u.P ^ 103

variable {g : ℕ}

set_option maxHeartbeats 4000000 in
private lemma dyadic (hg : 0 < g) {P : ParamV → Prop} (h : ∀ᶠ u in largeV g, P u) :
    ∀ᶠ m : ℕ in atTop, ∃ u, P u ∧ 2 * u.P ^ 101 ≤ log m ∧ log m ≤ u.P ^ 103 := by
  let D := 10200 * log 2 * g * (1 + g)
  let f (m : ℕ) := log (log m) / D
  have hlog : Tendsto (fun m : ℕ => log m) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hf : Tendsto f atTop atTop :=
    (tendsto_log_atTop.comp hlog).atTop_div_const (by unfold D; positivity)
  filter_upwards [
    (tendsto_nat_floor_atTop.comp hf).eventually (ParamV.realize hg h),
    hf.eventually (eventually_ge_atTop 0),
    hlog.eventually (eventually_gt_atTop 0)
  ] with m hm h0 hpos
  obtain ⟨u, hui, hud, hu⟩ := hm
  have hlo : (u.i : ℝ) ≤ f m := hui.symm ▸ Nat.floor_le h0
  have hhi : f m < (u.i : ℝ) + 1 := hui.symm ▸ Nat.lt_floor_add_one _
  have lp : log u.P = (u.i : ℝ) * D / 102 := by
    rw [u.P_eq, Real.log_pow]
    change _ * log (u.r : ℝ) = _
    rw [u.r_eq, Nat.cast_pow, Real.log_pow, u.t_eq, hud]
    unfold D
    push_cast
    ring
  have dp : 0 < D := by unfold D; positivity
  have low : log u.P * 102 ≤ log (log m) := by
    rw [lp, div_mul_cancel₀ _ (by norm_num)]
    exact (le_div_iff₀ dp).mp hlo
  have high : log (log m) ≤ log u.P * 102 + D := by
    rw [lp, div_mul_cancel₀ _ (by norm_num), ← add_one_mul]
    exact (div_le_iff₀ dp).mp hhi.le
  (suffices q0 : D ≤ log (ParamV.P u) → ∃ u, P u ∧ 2 * ParamV.P u ^ 101 ≤ log (Nat.cast m) ∧ log (Nat.cast m) ≤ ParamV.P u ^ 103 from (by
      set_option backward.isDefEq.respectTransparency false in
      have q1 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10198)
      have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
      let q3 := log (ParamV.P u)
      have q4 := @congrArg _ Prop _ _ (fun _a => 10200 * log 2 * Nat.cast _a * (1 + Nat.cast _a) ≤ q3) (Eq.symm hud)
      let q6 : ℝ := Nat.cast u.dim
      let q7 := 1 + q6
      have q8 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1774335964513279999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 255999994880000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1
      have q9 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524500381250000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q8
      let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log q3)
      let q11 := OAI.NumberTheory.HeckeWeil.Money.scale 25599999488 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q10
      have q12 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q9
      let q13 := q6 * log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
      let q14 := log q13
      let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 q14
      let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q15
      let q17 := log q6
      let q18 := q7 * q13
      let q19 := log q18
      let q20 := OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 q19
      let q21 := log q7
      let q22 := q20 + OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 q21
      let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 q17 + q22
      let q24 := q16 + q23
      have q25 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ q12
      let q26 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 10199 0 * q18)
      let q27 := OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 q26
      let q28 := q27 + OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 10199 0))
      let q29 : ℝ := Nat.cast (Param.r u.base)
      let q30 := log q29
      let q31 := OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log q30)
      let q32 : ℝ := Nat.cast u.base.t
      let q33 := q32 ^ OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999
      let q34 := log q33
      let q35 := log q32
      let q36 := OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 q35
      let q37 := q31 + (OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 q34 + q36)
      let q38 := q28 + q37
      let q39 := q32 * log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)
      let q40 := log q39
      let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 q40
      let q42 := OAI.NumberTheory.HeckeWeil.Money.scale 25599999488 (log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q41
      let q43 := q38 + (q42 + (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 407 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 0)))))
      have q44 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q25
      let q45 := OAI.NumberTheory.HeckeWeil.Money.scale 1774335964513279999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524500381250000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q11 + q24
      let q46 := q45 + q43
      let q47 := OAI.NumberTheory.HeckeWeil.Money.scale 1774591964508159999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524500381250000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q11 + q24 + q43
      have q48 := OAI.NumberTheory.HeckeWeil.Money.payScale 25599999488 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q46 q47 1 q44
      have q49 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25599999488 25599999488 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
      have q50 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q10 _ q49
      have q51 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 1774335964513279999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524500381250000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q50
      have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ q51
      have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q52
      have q54 := OAI.NumberTheory.HeckeWeil.Money.payScale 25599999488 1 q46
        (OAI.NumberTheory.HeckeWeil.Money.scale 1774335964513279999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524500381250000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 51199998976
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + q10) + q24 + q43)
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q53
      have q55 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q48 q54 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
        (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
      have q56 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25599999488 25599999488 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
      have q57 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q41 _ q56
      have q58 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 407 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 0)))) _ q57
      have q59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ q58
      have q60 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q45 _ q59
      have q61 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q53 q60 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
      have q62 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q55 q61
      let q63 := OAI.NumberTheory.HeckeWeil.Money.scale 51199998976 (log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q41
      let q64 := q63 + (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 407 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 0))))
      have q65 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q64 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25600000000 _ q28 q37 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25600000000 _ _ q27 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 25600000000 _)))
      have q66 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q45 _ q65
      have q67 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25600000000 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))
      have q68 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 407 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 0))) _ q67
      have q69 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q63 _ q68
      let q70 := q27 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 10199 0))
      let q71 := q70 + q37
      have q72 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ q69
      have q73 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q45 _ q72
      let q74 := q71 + (q63 + (OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 407 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 0)))))
      let q75 := q45 + q74
      have q76 := OAI.NumberTheory.HeckeWeil.Money.payScale 25600000000 1 (q45 + (q71 + q64)) q75 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q73
      have q77 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25600000000 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 407 0))
      have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 0))) _ q77
      have q79 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q78
      have q80 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q63 _ q79
      have q81 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ q80
      have q82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q45 _ q81
      have q83 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q76 q82
      have q84 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q66 q83 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 10199 24 1 407 rfl))
      have q85 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524500381250000 76800000000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q86 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1774335964513279999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 1) _ q85
      have q87 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q86
      have q88 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ q87
      have q89 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q74 _ q88
      let q90 := OAI.NumberTheory.HeckeWeil.Money.scale 1774335964513279999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524577181250000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q11
      let q91 := q90 + q24
      have q92 := OAI.NumberTheory.HeckeWeil.Money.payScale 25600000000 3 q75 (q91 + q74) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q89
      have q93 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25600000000 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 0))
      have q94 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 407 0))) _ q93
      have q95 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0))) _ q94
      have q96 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q63 _ q95
      have q97 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q71 _ q96
      have q98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q91 _ q97
      have q99 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q92 q98
      have q100 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q82 q99 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 407 1 3 50 rfl))
      have q101 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q84 q100
      have q102 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q62 q101
      have q103 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 51200000000 q34
      have q104 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q36 _ q103
      have q105 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q104
      have q106 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q70 _ q105
      let q107 := q63 + (OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 407 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 0))))
      have q108 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q107 _ q106
      have q109 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q91 _ q108
      let q110 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q34
      let q111 := q110 + q36
      let q112 := q31 + q111
      let q113 := q91 + (q70 + q112 + q107)
      have q114 := OAI.NumberTheory.HeckeWeil.Money.payScale 512 100000000 q113 (q91 + (q71 + q107)) q34 q109
      have q115 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q70 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 512 q111 _ q31 q35 (@OAI.NumberTheory.HeckeWeil.Money.payRight 512 q36 _ q110 q35
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25600000000 512 q35)))
      have q116 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q107 _ q115
      have q117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q91 _ q116
      let q118 := q70 + (q31 + (q110 + OAI.NumberTheory.HeckeWeil.Money.scale 25600000512 q35)) + q107
      have q119 := OAI.NumberTheory.HeckeWeil.Money.payScale 512 1 q113 (q91 + q118) q35 q117
      have q120 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q32
      have q121 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ q120
      have q122 := OAI.NumberTheory.HeckeWeil.Money.DB.rpQ _ 0 99999999 q121
      have q123 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q122
      have q124 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q114 q119 q123
      have q125 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 25600000000 q14
      let q126 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q14
      have q127 := OAI.NumberTheory.HeckeWeil.Money.payRight 25600000000 q126 q15 (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) q14 q125
      have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q127
      have q129 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q90 _ q128
      have q130 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q118 _ q129
      have q131 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51200000000 25600000000 q17
      have q132 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ q131
      let q133 := OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q126
      have q134 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q133 _ q132
      have q135 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q90 _ q134
      have q136 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q118 _ q135
      have q137 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25600000000 25600000000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
      have q138 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q126 _ q137
      let q139 := OAI.NumberTheory.HeckeWeil.Money.scale 76800000000 q17
      let q140 := q139 + q22
      have q141 := OAI.NumberTheory.HeckeWeil.Money.payLeft 25600000000 q133 (OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q126) q140 (log (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q138
      have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q90 _ q141
      have q143 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q118 _ q142
      have q144 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q136 q143
      have q145 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
      have q146 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ 1 _ q145 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q6)
      have q147 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q146 (And.left (ParamV.dim_bounds u))
      have q148 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q147
      have q158 := fun (q149 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q150 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q152 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q149 :); have q153 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
        (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q150 :); have q156 := (fun (q151 : log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q154 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q153 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q151) :);
        have q155 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q152 q154 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q155 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q156 :)
      have q159 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q158 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
      have q160 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q148 q159
      have q161 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q160
      have q162 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q161
      have q163 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q130 q144 q162
      have q164 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q124 q163
      have q165 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q70 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25600000000 _ _ q31 q35 (@OAI.NumberTheory.HeckeWeil.Money.payRight 25600000000 _ _ q110 q35
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 512 25600000000 q35)))
      have q166 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q107 _ q165
      let q167 := q90 + (q133 + q140)
      have q168 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q167 _ q166
      have q169 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q168 q143
      have q170 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25600000000 25600000000 q40
      have q171 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51199998976 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q170
      have q172 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 407 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 0)))) _ q171
      let q173 := q31 + (q110 + OAI.NumberTheory.HeckeWeil.Money.scale 512 q35)
      let q174 := q70 + q173
      have q175 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q174 _ q172
      have q176 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q167 _ q175
      have q177 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
      have q178 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
      have q179 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
      have q180 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q179 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
      have q181 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q145 q180
      have q182 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q181 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
      have q183 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q177 q182
      have q184 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q183
      have q185 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q184 q120
      have q186 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q185 (Param.t_big u.base)
      have q187 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q186
      have q188 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q187 q159
      have q189 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q188
      have q190 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q169 q176 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q189)
      have q191 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q133 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25600000000 _ q22 q139 q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25600000000 _ q20 _ q19
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 25600000000 q19)))
      have q192 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q90 _ q191
      let q193 := OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 q40
      let q194 := OAI.NumberTheory.HeckeWeil.Money.scale 51199998976 (log (rexp (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q193
      let q195 := q194 + (OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 407 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 0))))
      let q196 := q174 + q195
      have q197 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q196 _ q192
      have q198 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25600000000 25600000000 q21
      let q199 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q19
      have q200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q199 _ q198
      have q201 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q139 _ q200
      have q202 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q133 _ q201
      have q203 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q90 _ q202
      have q204 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q196 _ q203
      have q205 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q204 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25600000000 _ _ q196 q14 (@OAI.NumberTheory.HeckeWeil.Money.payRight 25600000000 _ _ q90 q14
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25600000000 q133 q16 _ q14 q127)))
      have q206 := OAI.NumberTheory.HeckeWeil.Money.Translate.nn _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q6)
      have q207 := OAI.NumberTheory.HeckeWeil.Money.DB.addPN _ _ OAI.NumberTheory.HeckeWeil.Money.DB.onePos q206
      have q208 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q207 q160
      have q209 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q208
      have q210 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q209
      have q211 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q197 q205 q210
      have q212 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q195 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25600000000 _ q70 q173 q26 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25600000000 _ q27 _ q26
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 25600000000 q26)))
      let q213 := OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 q21
      let q214 := q90 + (q16 + (q139 + (q199 + q213)))
      have q215 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q214 _ q212
      have q216 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 10199 0))
      let q217 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q26
      have q218 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q217 _ q216
      have q219 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q173 _ q218
      have q220 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q195 _ q219
      have q221 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q214 _ q220
      have q222 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25600000000 _ _ q139 q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25600000000 q199 q20 q213 q19
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 25600000000 q19)))
      have q223 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q90 _ q222
      let q224 := q217 + OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 10199 0))
      let q225 := q224 + q173
      let q226 := q225 + q195
      have q227 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q226 _ q223
      have q228 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q221 q227
      have q229 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ (@OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q18 _ (@OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 10199 0 q18) q208)
      have q230 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q229
      have q231 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q215 q228 q230
      have q232 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q211 q231
      have q233 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q190 q232
      have q234 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q164 q233
      have q235 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q102 q234
      have q236 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1774335964513279999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 1
      have q237 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524577181250000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q236
      have q238 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q237
      let q239 := q16 + (q139 + (q20 + q213))
      have q240 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q239 _ q238
      have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q226 _ q240
      let q242 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524577181250000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q11 + q239 + q226
      have q243 := OAI.NumberTheory.HeckeWeil.Money.payScale 255999994879999999999999999999999999999999999999999999999999999999999999999999999999999999999999999852413387500 6931 q242 (q90 + q239 + q226) 1 q241
      have q244 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524577181250000 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524133875000000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q245 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q244
      have q246 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q245
      have q247 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q239 _ q246
      have q248 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q226 _ q247
      let q249 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 5119999897599999999999999999999999999999999999999999999999999999999999999999999999999999999999999997048711056250000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q11 + q239 + q226
      have q250 := OAI.NumberTheory.HeckeWeil.Money.payScale 255999994879999999999999999999999999999999999999999999999999999999999999999999999999999999999999999852413387500 10000 q242 q249 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q248
      have q251 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q243 q250 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower
      have q252 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524364275000000 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524346781250000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q253 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q252
      have q254 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q253
      have q255 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q239 _ q254
      have q256 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q226 _ q255
      let q257 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524364275000000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q11 + q239 + q226
      have q258 := OAI.NumberTheory.HeckeWeil.Money.payScale 255999994879999999999999999999999999999999999999999999999999999999999999999999999999999999999999999852434678125 10000 q257 q249 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q256
      have q259 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1774591964508159999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 1
      have q260 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524364275000000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q259
      have q261 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q260
      have q262 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q239 _ q261
      have q263 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q226 _ q262
      let q264 := OAI.NumberTheory.HeckeWeil.Money.scale 1774591964508159999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524364275000000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q11 + q239
      let q265 := q264 + q226
      have q266 := OAI.NumberTheory.HeckeWeil.Money.payScale 255999994879999999999999999999999999999999999999999999999999999999999999999999999999999999999999999852434678125 6932 q257 q265 1 q263
      have q267 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q258 q266 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
      have q268 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q251 q267
      have q269 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q264 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25600000000 _ q195 q225 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25600000000 _ _ q194 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25600000000 _ _ _ _ q67)))
      let q270 := q225 + (q194 + (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 407 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 0)))))
      let q271 := q264 + q270
      have q272 := OAI.NumberTheory.HeckeWeil.Money.payScale 6250000 4096 q271 q265 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) q269
      have q273 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524364275000000 118887500000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q274 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1774591964508159999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 1) _ q273
      have q275 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q274
      have q276 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q239 _ q275
      have q277 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q270 _ q276
      let q278 := OAI.NumberTheory.HeckeWeil.Money.scale 1774591964508159999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524483162500000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q11 + q239
      have q279 := OAI.NumberTheory.HeckeWeil.Money.payScale 6250000 19022 q271 (q278 + q270) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q277
      have q280 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 24 1 4096 19022 rfl
      have q281 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q272 q279 q280
      have q282 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 407 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 0)))) _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25599999488 _ _ q193 _ q56)
      have q283 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q225 _ q282
      have q284 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q278 _ q283
      have q285 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q224 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25599999488 _ q111 q31 q35 (@OAI.NumberTheory.HeckeWeil.Money.payRight 25599999488 _ q36 q110 q35
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 512 25599999488 q35)))
      have q286 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25599999488 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + q193 + (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 407 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 0))))) _ q285
      have q287 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q278 _ q286
      have q288 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q284 q287 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q32 (@exp_pos _) q186)
      have q289 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25599999488 (log (rexp
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q170
      have q290 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 407 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 0)))) _ q289
      have q291 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q224 + q112) _ q290
      have q292 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q278 _ q291
      let q293 := q42 + (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 24 0)) + (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 407 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 0))))
      have q294 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q293 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25600000000 q112 _ q224 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25600000000 q31 _ q111 _
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25600000000 25600000000 _)))
      have q295 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q278 _ q294
      have q296 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q39
      have q297 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q30
      let q299 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q32)
      have q302 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q299) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q39)
      have q303 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q30) _ q302
      have q304 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q299
      let q305 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q39
      have q306 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q305 _ q304
      have q307 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q30) _ q306
      have q313 := fun (q298 : q299 = q39) (q300 : q299 ≤ q30) => have q308 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q303 q307 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q298) :); have q311 := (fun (q301 : q30 < q39) =>
        have q309 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q299 q30 q307 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q30
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q30)) q300) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q30 q39 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q30
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q30)) q303 q301) :); have q310 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q308 q309 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q310 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q311 :)
      have q314 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q39
      have q315 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
      have q316 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q314 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q315)
      have q317 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q32 q315
      have q318 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q29
      have q319 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
      have q320 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q319 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q32 q32 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q120))
      have q321 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q318 q320
      have q322 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q321 (Param.r_eq u.base)
      have q323 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q317 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q322)
      have q324 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q313 q316 q323
      have q325 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q296 _ _ _ q297 q188 q324
      have q326 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q292 q295 q325
      have q327 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q288 q326
      have q328 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q281 q327
      have q329 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q268 q328
      have q330 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 25600000000 (log q3)
      have q331 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25599999488
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q330
      have q332 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.scale 1774591964508159999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524483162500000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q331
      have q333 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q239 _ q332
      let q334 := OAI.NumberTheory.HeckeWeil.Money.scale 51200000000 (log q30) + q111
      have q335 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q224 + q334 + q293) _ q333
      have q336 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 25600000000 q26
      have q337 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25600000000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 10199 0))) _ q336
      have q338 := OAI.NumberTheory.HeckeWeil.Money.payLeft 25600000000 q224 q28 q334 q26 q337
      have q339 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q293 _ q338
      let q340 := OAI.NumberTheory.HeckeWeil.Money.scale 25599999488
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q3)
      let q341 := OAI.NumberTheory.HeckeWeil.Money.scale 1774591964508159999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524483162500000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q340
      have q342 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q341 + q239) _ q339
      let q344 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q30
      have q346 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q30
      have q351 := fun (q343 : 0 < q344) => have q349 := (fun (q345 : q30 ≤ 0) => have q347 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q346 q345 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q347 q343 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q349 :)
      let q353 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q344
      let q354 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q30
      let q359 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q30
      let q360 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q299
      let q361 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q39 + q360
      let q362 := q359 + q353 + q361
      let q363 := q354 + q353
      have q364 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q362 (q363 + q361) q30 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q30 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q354 q353 q30
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q30)))
      let q365 := q359 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q344
      have q366 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q362 (q365 + q361) q344 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q361 q344 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q353 _ q359 q344
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q344)))
      have q368 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q39
      have q369 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q360 _ q368
      have q370 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q365 _ q369
      have q371 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q365 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q360 _ q305 q299 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q299))
      let q375 := q305 + q360
      have q376 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q375 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q353 _ q354 q344 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q344))
      have q377 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q363 + q375)
      have q384 := fun (q352 : q353 = q354) (q355 : q299 = q39) (q356 : q299 ≤ q30) (q357 : 0 < q39) => have q367 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q364 q366 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q352) :);
        have q372 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q370 q371 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q355) :); have q373 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q367 q372 :);
        have q374 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q371 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q365 _ _ q30 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q359 q354 _ q30
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q30))) q356 :); have q382 := (fun (q358 : q344 ≤ 0) => have q378 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q376 q377 q358 :);
        have q379 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q378 (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q39 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q375 q361 q363 q39 q369) q357) :); have q380 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q374 q379 :); have q381 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q373 q380 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ q381 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q382 :)
      have q385 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q30
      have q386 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q384 q385 q316 q323 q188
      have q387 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q351 q386
      let q389 := log (q29 ^ 100)
      let q395 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q3
      let q396 := q395 + q359
      let q397 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q39
      let q398 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q389
      let q399 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q299
      let q400 := q398 + q399
      let q401 := q397 + q400
      let q402 := q395 + q354
      have q403 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q396 + q401) (q402 + q401) q30 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q30 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q359 q354 _ q30
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q30)))
      have q404 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q389
      have q405 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q399 _ q404
      have q406 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q397 _ q405
      have q407 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q396 _ q406
      have q409 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 q299
      let q410 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q389
      have q411 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q410 _ q409
      have q412 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q305 _ q411
      have q413 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q396 _ q412
      let q418 := q395 + OAI.NumberTheory.HeckeWeil.Money.scale 68 q30
      have q419 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q418 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q400 _ q305 q389 q405)
      have q420 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 68 q30) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)
      let q421 := q305 + q400
      have q422 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q421 _ q420
      have q424 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 q30
      have q425 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q395 _ q424
      have q426 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q421 _ q425
      have q427 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (q418 + q421) (q402 + q421) q30 q426
      have q429 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q39
      have q430 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q400 _ q429
      have q431 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q402 _ q430
      have q438 := fun (q388 : q389 = q354) (q390 : q299 = q39) (q391 : q299 ≤ q30) (q392 : q389 ≤ q3) (q393 : 0 ≤ q39) => have q408 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q403 q407
        (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q388) :); have q414 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q396 q39
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q305 q397 _ q39 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q39))) q413 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q390) :);
        have q415 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q413 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q396 _ _ q30 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 q359 _ q395 q30
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q30))) q391 :); have q416 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q414 q415 :); have q417 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q408 q416 :);
        have q423 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q419 q422 q392 :); have q432 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 68 _) q431 q393 :); have q436 := (fun
        (q394 : q3 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q30) => have q428 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q422 q427 q394 :); have q433 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q428 q432 :);
        have q434 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q423 q433 :); have q435 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q417 q434 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q435 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q436 :)
      have q439 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q29 100
      have q440 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q317 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q322)
      have q441 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q440
      have q442 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
      have q443 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q29 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q442 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q29 q29 _ _ q318 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q29 99))
      have q444 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
      have q445 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q443 q444
      have q446 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q445 (@And.left _ _ (@ParamV.P_bounds u))
      have q447 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q441 q446
      have q448 := OAI.NumberTheory.HeckeWeil.Money.DB.mulNN _ _ q121 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q159)
      have q449 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q438 q439 q316 q323 q447 q448
      have q450 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q30) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q30 _ q297 5) _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) q387 q449
      have q451 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 10199
      have q452 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
      have q453 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co log _ _ q452
      have q454 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q451 q453
      have q455 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q454 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q6)
      have q456 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q455 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ _ q6)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q13 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm _ q6)))
      have q457 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q456 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7)
      have q458 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q457 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tiass _ q13 q7)
        (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ q18 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q13 q7)))
      have q459 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q458 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q3)
      have q464 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q341 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25600000000 q140 _ q16 q21 (@OAI.NumberTheory.HeckeWeil.Money.payRight 25600000000 q22 _ q139 q21
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 25600000000 _ q213 q20 q21 q198)))
      let q465 := q28 + q334 + q293
      have q466 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q465 _ q464
      have q467 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524483162500000 25600000000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q468 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1774591964508159999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 1) _ q467
      have q469 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q340 _ q468
      let q470 := q16 + q140
      have q471 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q470 _ q469
      have q472 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q465 _ q471
      let q473 := OAI.NumberTheory.HeckeWeil.Money.scale 1774591964508159999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524508762500000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q340
      have q474 := OAI.NumberTheory.HeckeWeil.Money.payScale 25600000000 1 (q341 + q470 + q465) (q473 + q470 + q465) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q472
      have q475 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q473 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25600000000 q140 _ q16 q17 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25600000000 q139 _ q22 q17
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 76800000000 25600000000 q17)))
      have q476 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q465 _ q475
      have q477 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q474 q476
      have q478 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q6) 1
      let q482 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q6
      let q483 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q7
      let q484 := q482 + q483
      have q485 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 1)
      have q486 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q483 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 q6)
      let q487 := OAI.NumberTheory.HeckeWeil.Money.scale 3 q6 + q483
      have q488 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q484 q487 (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) q6 q486
      have q489 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q485 q488
      have q492 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q487 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 1)
      have q493 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q483 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 1 q6)
      let q494 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q6 + q483
      have q495 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q487 q494 (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) q6 q493
      have q497 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q483 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q6)
      have q498 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 1) _ q497
      have q499 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + q484) (OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + q494) q6 q498
      have q505 := fun (q479 : q7 = q7) (q480 : 1 ≤ q6) => have q490 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q479 :); have q491 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q7 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q482 q7 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q7))) q489 q490 :);
        have q496 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q492 q495 q480 :); have q503 := (fun (q481 : q482 < q7) => have q500 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q499
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q484 _ _ q7 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q483 _ q482 q7 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q7))) q481 :);
        have q501 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q496 q500 :); have q502 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q491 q501 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q502 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q503 :)
      have q506 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q505 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) q147
      have q507 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q7) _ q482 _ q478 q207 q506
      have q508 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q466 q477 q507
      have q510 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524355162500000 153600000000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q511 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1774591964508159999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 1) _ q510
      have q512 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q340 _ q511
      let q513 := q16 + (OAI.NumberTheory.HeckeWeil.Money.scale 102400000000 q17 + q22)
      have q514 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q513 _ q512
      let q515 := q28 + q112 + q293
      have q516 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q515 _ q514
      let q517 := q473 + q513
      have q518 := OAI.NumberTheory.HeckeWeil.Money.payScale 25600000000 6
        (OAI.NumberTheory.HeckeWeil.Money.scale 1774591964508159999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524355162500000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q340 + q513 + q515) (q517 + q515) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q516
      have q519 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25600000000 q31 _ q111 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25600000000 25600000000 _))
      have q520 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q293 _ q519
      have q521 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q517 _ q520
      have q522 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q518 q521
      let q529 := q398 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q299
      let q530 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q39 + q529
      have q531 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q396 + q530) (q402 + q530) q30 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q396 q402 _ q30 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q359 q354 q395 q30
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q30)))
      have q533 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 36 q299
      have q534 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q410 _ q533
      have q535 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q305 _ q534
      have q536 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q396 _ q535
      let q541 := q395 + OAI.NumberTheory.HeckeWeil.Money.scale 36 q30
      have q542 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q541 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q529 _ q305 q389 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q398 q410 _ q389 q404))
      have q543 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 36 q30) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q3)
      let q544 := q305 + q529
      have q545 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q544 _ q543
      have q547 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 64 q30
      have q548 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q395 _ q547
      have q549 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q544 _ q548
      have q550 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 (q541 + q544) (q402 + q544) q30 q549
      have q552 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q402 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q305 _ q529 q39 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q39))
      have q559 := fun (q523 : q389 = q354) (q524 : q299 = q39) (q525 : q299 ≤ q30) (q526 : q389 ≤ q3) (q527 : 0 < q39) => have q532 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q531
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q530 _ q396 q389 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q529 _ _ q389 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q398 q410 _ q389 q404)))
        (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q523) :); have q537 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ q396 q39
        (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q305 _ _ q39 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q39))) q536 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q524) :);
        have q538 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q536 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q396 _ _ q30 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 q359 _ q395 q30
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q30))) q525 :); have q539 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q537 q538 :); have q540 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q532 q539 :);
        have q546 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q542 q545 q526 :); have q553 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 36 _) q552 q527 :); have q557 := (fun
        (q528 : q3 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 q30) => have q551 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q545 q550 q528 :); have q554 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q551 q553 :);
        have q555 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q546 q554 :); have q556 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q540 q555 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q556 :) :);
        (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q557 :)
      have q560 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q559 q439 q316 q323 q447 q188
      have q561 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 q30) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q30 _ q297 6) _ _ _
        (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q3) q387 q560
      have q562 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q522 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25600000000 _ _ q515 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25600000000 _ _ q513 _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 25600000000 q340 q11 _ _ q331))) q561
      have q563 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 51200000000 51200000000 q17
      have q564 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ q563
      have q565 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ q564
      let q566 := OAI.NumberTheory.HeckeWeil.Money.scale 1774591964508159999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524355162500000
        (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q11
      have q567 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q566 _ q565
      have q568 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q515 _ q567
      have q569 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q33
      let q571 : ℝ := Nat.cast u.Y
      let q574 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q33
      let q575 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q571 + q574
      have q576 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q575 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q6)
      have q577 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q571
      have q578 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q574 _ q577
      have q579 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q575 (OAI.NumberTheory.HeckeWeil.Money.scale 2 q571 + q574) (OAI.NumberTheory.HeckeWeil.Money.scale 0 q6) q571 q578
      have q587 := fun (q570 : q6 ≤ q571) (q572 : q571 ≤ q33) => have q580 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q576 q579 q570 :); have q581 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q579
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q575 _ _ q33 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q574 _ _ q33 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q33))) q572 :); have q585 := (fun (q573 : q33 < q6) =>
        have q582 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q575 _ _ q33 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q574 _ _ q33
        (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q33))) q576 q573 :); have q583 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q581 q582 :); have q584 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q580 q583 :);
        (OAI.NumberTheory.HeckeWeil.Money.crash _ q584 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q585 :)
      have q588 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q571
      have q589 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q6) q588
      have q590 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q589 (And.right (ParamV.dim_bounds u))
      have q591 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciT 1 8
      have q592 := (by norm_num : (@Eq ℝ (Nat.cast 1 / 10 ^ 8) (Nat.cast 1 * (10 ^ 8)⁻¹) :))
      have q593 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 8
      have q594 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9
      have q595 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 7
      have q596 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q594 q595
      have q597 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9 0) 7
      have q598 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 8 99999999 0 rfl
      have q599 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q597 q598
      have q600 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q596 q599
      have q601 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q593 q600
      have q602 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co Inv.inv _ _ q601
      have q603 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_inv 99999999 0
      have q604 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q602 q603
      have q605 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q145 q604
      have q606 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 0 99999999)
      have q607 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q605 q606
      have q608 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q592 q607
      have q609 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q591 q608
      have q610 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q120 q609
      have q611 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q588 q610
      have q612 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q611 (ParamV.y_small u)
      have q613 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q587 q590 q612
      have q614 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q6) _ _ _ q569 q148 q613
      have q615 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q568 (@OAI.NumberTheory.HeckeWeil.Money.payRight 51200000000 q515 _ _ q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 51200000000 _ q38 q293 q34
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 51200000000 q112 q37 q28 q34 q105))) q614
      let q616 := q566 + q24
      have q617 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q616 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25600000000 _ q293 q38 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25600000000 _ _ q42 _
        (@OAI.NumberTheory.HeckeWeil.Money.payRight 25600000000 _ _ _ _ q94)))
      let q618 := q616 + q43
      have q619 := OAI.NumberTheory.HeckeWeil.Money.payScale 6250000 4096 q618 (q616 + (q38 + q293)) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 50 0)) q617
      have q620 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2559999948799999999999999999999999999999999999999999999999999999999999999999999999999999999999999998524355162500000 145218750000 (log
        (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
      have q621 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1774591964508159999999999999999999999999999999999999999999999999999999999999999999999999999999999998977077188762500 1) _ q620
      have q622 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q11 _ q621
      have q623 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q24 _ q622
      have q624 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q623
      have q625 := OAI.NumberTheory.HeckeWeil.Money.payScale 6250000 23235 q618 q47 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q624
      have q626 := OAI.NumberTheory.HeckeWeil.Money.LogConst.powBound 50 1 4096 23235 rfl
      have q627 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q619 q625 q626
      have q628 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q615 q627
      have q629 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q562 q628
      have q633 := fun (q5 : ¬10200 * log 2 * q6 * q7 ≤ q3) => have q460 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q459 q5 :); have q461 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q460 :);
        have q462 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q450 q461 :); have q463 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q335 q342 q462 :);
        have q509 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q463 q508 :); have q630 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q509 q629 :); have q631 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q329 q630 :);
        have q632 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q235 q631 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q632 :)
      have q634 := id (Eq.mpr (id q4) (Classical.byContradiction q633))
      exact q0 q634); intro tiny)
  refine ⟨u, hu, ?_, ?_⟩
  · (set_option backward.isDefEq.respectTransparency false in
     have q2 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q4 : ℝ := Nat.cast (Param.r u.base)
     let q5 := log q4
     let q7 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q5
     have q10 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q5
     have q15 := fun (q8 : q7 ≤ 0) => have q13 := (fun (q9 : 0 < q5) => have q11 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q10 q9 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q11 q8 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q13 :)
     have q20 := fun (q3 : 0 < q5) => have q18 := (fun (q6 : q7 ≤ 0) => have q16 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q15 q6 :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q3 q16 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q18 :)
     have q30 := fun (q21 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q22 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q24 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q21 :); have q25 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q22 :); have q28 := (fun (q23 : log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q26 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q25 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q23) :);
       have q27 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q24 q26 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q27 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q28 :)
     have q31 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q30 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q32 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
     have q33 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
     have q34 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q35 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
     have q36 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q35 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q37 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q33 q36
     have q38 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q37 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
     have q39 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q32 q38
     have q40 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q39
     let q41 : ℝ := Nat.cast u.base.t
     have q42 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q41
     have q43 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q40 q42
     have q44 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q43 (Param.t_big u.base)
     have q45 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q44
     have q46 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q31 q45
     let q48 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q41)
     let q49 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q41
     have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q48) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q49)
     have q53 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q5) _ q52
     let q54 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q49
     have q55 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q54 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q48)
     have q56 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q5) _ q55
     have q62 := fun (q47 : q48 = q49) (q50 : q48 ≤ q5) => have q57 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q53 q56 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q47) :); have q60 := (fun (q51 : q5 < q49) =>
       have q58 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q48 q5 q56 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)) q50)
       (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q5 q49 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)) q53 q51) :);
       have q59 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q57 q58 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q59 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q60 :)
     have q63 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q41 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q64 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
     have q65 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q63 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q64)
     have q66 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q41 q64
     have q67 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
     have q68 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q67 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q41 q41 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q42))
     have q69 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) q68
     have q70 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q69 (Param.r_eq u.base)
     have q71 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q66 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q70)
     have q72 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q62 q65 q71
     have q73 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q5) q46 q72
     have q74 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q20 q73
     let q76 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q7
     let q77 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q5
     let q80 := log (q4 ^ 100)
     let q81 := log (ParamV.P u)
     let q83 := log q81 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     let q88 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * ParamV.P u ^ 101)
     let q89 := log (ParamV.P u ^ 101)
     let q92 := log (log (Nat.cast m))
     let q94 := log q41
     let q100 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 101 0 * q81
     let q106 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q100
     let q107 := OAI.NumberTheory.HeckeWeil.Money.scale 102 q81
     have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q89
     let q112 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q88
     have q113 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q112 _ q111
     let q114 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log q81)
     let q115 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032435515 q80
     let q116 := q114 + q115
     have q117 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q116 _ q113
     let q118 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log q5)
     let q119 := q118 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q120 := log q49
     let q121 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q120
     let q122 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 q94
     let q123 := q122 + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let q124 := q121 + q123
     let q125 := q119 + q124
     have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q125 _ q117
     let q127 := OAI.NumberTheory.HeckeWeil.Money.scale 867720035648393081831605248951008939212799999999999999999999999999999999999999999999999999999999992628128247542659862544867918591892375308599296 q81
     let q128 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q100
     let q129 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q92
     let q130 := q128 + q129
     let q131 := OAI.NumberTheory.HeckeWeil.Money.scale 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992772674752492803786808694037835188603243551500 q5
     let q132 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032435515 q7
     let q133 := q131 + q132
     let q134 := q133 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)))
     let q135 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q127 + q130 + q134
     have q136 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q135 _ q126
     have q137 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 867720035648393081831605248951008939212799999999999999999999999999999999999999999999999999999999992628128247542659862544867918591892375308599296 859212976475369620245020883765214733926399999999999999999999999999999999999999999999999999999999992700401500017731824676780978213540489276162048 q81
     have q138 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q137
     have q139 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q130 _ q138
     have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q134 _ q139
     let q141 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q89 + q112
     let q142 := q141 + q116 + q125
     have q143 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q142 _ q140
     let q144 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1726933012123762702076626132716223673139199999999999999999999999999999999999999999999999999999999985328529747560391687221648896805432864584761344 q81 + q130 + q134 + q142
     have q145 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 101 (q135 + q142) q144 q81 q143
     have q148 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 859212976475369620245020883765214733926399999999999999999999999999999999999999999999999999999999992700401500017731824676780978213540489276162048 867720035648393081831605248951008939212799999999999999999999999999999999999999999999999999999999992628128247542659862544867918591892375308599296 q81
     have q149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1) _ q148
     have q150 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q130 _ q149
     have q151 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q134 _ q150
     have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q142 _ q151
     let q153 := OAI.NumberTheory.HeckeWeil.Money.scale 859212976475369620245020883765214733926399999999999999999999999999999999999999999999999999999999992700401500017731824676780978213540489276162048 q81
     let q154 := OAI.NumberTheory.HeckeWeil.Money.scale 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1 + q153
     let q155 := q154 + q130 + q134 + q142
     have q156 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 102 q155 q144 q81 q152
     have q157 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q134 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q130 _ q154 q100
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q128 _ q129 q100
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q100)))
     have q158 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q142 _ q157
     let q159 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496 q100 + q129
     let q160 := q154 + q159
     let q161 := q160 + q134 + q142
     have q162 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 1 q155 q161 q100 q158
     have q165 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 850705917302346158658436518579420528639999999999999999999999999999999999999999999999999999999999992772674752492803786808694037835188603243551500 q5
     have q166 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q165
     have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1))) _ q166
     have q168 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q160 _ q167
     have q169 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q142 _ q168
     let q170 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q5
     let q171 := q160 + (q170 + q132 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1))))
     have q172 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032435515 100 (q171 + q142) q161 q5 q169
     have q173 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q125 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032435515 q116 _ q141 q80
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032435515 q115 _ q114 q80
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032435515 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032435515 q80)))
     have q174 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q171 _ q173
     have q176 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1))) _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032435515 _ q132 q170 q7
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032435515 q7))
     have q177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q160 _ q176
     let q178 := q114 + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064871030 q80
     let q179 := q141 + q178
     let q180 := q179 + q125
     have q181 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q180 _ q177
     let q182 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q7
     let q183 := q160 + (q170 + q182 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)))) + q180
     have q184 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032435515 1 q183 (q171 + q180) q7 q181
     have q185 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q182 _ q165
     have q186 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1))) _ q185
     have q187 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q160 _ q186
     have q188 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q180 _ q187
     let q189 := q131 + q182
     let q190 := q189 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)))
     let q191 := q160 + q190 + q180
     have q192 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032435515 100 q183 q191 q5 q188
     have q197 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q190 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q154 q159 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q153 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
     have q198 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q180 _ q197
     let q199 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q153
     let q200 := q199 + q159
     let q201 := q200 + q190
     let q202 := q201 + q180
     have q203 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q202 q191 1 q198
     have q204 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q205 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q204
     have q206 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q189 _ q205
     have q207 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q200 _ q206
     have q208 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q180 _ q207
     have q209 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 q202 (q200 + (q189 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)))) + q180)
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q208
     have q211 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q119 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q123 _ q121 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q122 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
     have q212 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q179 _ q211
     have q213 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q201 _ q212
     have q216 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log 1)
     have q217 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q216
     have q218 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q217
     have q219 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q189 _ q218
     have q220 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q200 _ q219
     let q221 := q119 + (q121 + (q122 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))))
     have q222 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q179 + q221) _ q220
     have q224 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q221 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ q141 q178 q88
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ q112 _ q88
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q88)))
     have q225 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q200 + (q189 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1))))) _ q224
     have q226 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q227 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)) _ q226
     have q228 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q227
     have q229 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q189 _ q228
     have q230 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q200 _ q229
     let q231 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q88
     have q232 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q89 + q231 + q178 + q221) _ q230
     let q233 := q189 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999931526000151600315812655517870327578113343488
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1)))
     let q234 := q200 + q233
     have q235 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q234 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ _ q221 q89
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ _ q178 q89
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ _ q231 q89 q111)))
     have q236 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q232 q235
     have q238 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q239 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q118 _ q238
     let q240 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q94 + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q241 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q121 + q240) _ q239
     let q242 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q89
     let q243 := q242 + q231 + q178
     have q244 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q243 _ q241
     have q245 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q234 _ q244
     have q246 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 q94
     have q247 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q246
     have q248 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q121 _ q247
     have q249 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q119 _ q248
     have q250 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q243 _ q249
     have q251 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q234 _ q250
     have q252 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q245 q251
     have q253 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 q120
     have q254 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q240 _ q253
     let q255 := q118 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q256 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q255 _ q254
     have q257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q243 _ q256
     have q258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q234 _ q257
     have q265 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q199 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q128 _ q129 q100
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q100))
     have q266 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q233 _ q265
     let q267 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 q120
     let q268 := q243 + (q255 + (q267 + q240))
     have q269 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q268 _ q266
     have q270 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q233 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q130 _ q199 q92
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q129 _ q128 q92
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q92)))
     have q271 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q268 _ q270
     have q273 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q274 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q94) _ q273
     have q275 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q267 _ q274
     have q276 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q255 _ q275
     have q277 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q243 _ q276
     let q278 := q199 + (q128 + OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496 q92) + q233
     have q279 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q278 _ q277
     have q280 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q243 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ _ q255 q94
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q123 q267 q94 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 _ q122 _ q94 q246)))
     have q281 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q278 _ q280
     let q284 := q255 + (q267 + q123)
     have q285 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q284 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ _ q178 q88
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q231 q112 q242 q88
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q88)))
     let q286 := q199 + q130 + q233
     have q287 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q286 _ q285
     let q289 := q242 + q112
     have q290 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q289 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032435515 q115 _ q114 q80
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032435515 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032435515 q80))
     have q291 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q284 _ q290
     have q292 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q286 _ q291
     have q293 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q233 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032435515 q199 _ q130 q81
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032435515 q153 _ _ q81
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 859212976475369620245020883765214733926399999999999999999999999999999999999999999999999999999999992700401500017731824676780978213540489276162048 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032435515 q81)))
     let q294 := q289 + q116
     let q295 := q294 + q284
     have q296 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q295 _ q293
     have q298 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032435515 q7
     have q299 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q298
     have q300 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999931526000151600315812655517870327578113343488
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1))) _ q299
     let q301 := OAI.NumberTheory.HeckeWeil.Money.scale 867720035648393081831605248951008939212799999999999999999999999999999999999999999999999999999999992628128247542659862544867918591892375308597563 q81
     let q302 := OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 1 + q301 + q130
     have q303 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q302 _ q300
     have q304 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q295 _ q303
     let q309 := q302 + (q133 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999931526000151600315812655517870327578113343488
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log 1))))
     have q310 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q309 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 _ q284 q294 q120
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q124 _ q255 q120 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q121 q267 q123 q120 q253)))
     have q311 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q294 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q255 _ q124 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q118 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
     have q312 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q309 _ q311
     have q314 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999931526000151600315812655517870327578113343488 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q216
     have q315 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q314
     have q316 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q133 _ q315
     have q317 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q302 _ q316
     let q318 := OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log q5)
     let q319 := q294 + (q318 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q124)
     have q320 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q319 _ q317
     have q321 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999931526000151600315812655517870327578113343488 589709341873986357182028194679254310453248
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q322 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q321
     have q323 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q322
     have q324 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q133 _ q323
     have q325 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q302 _ q324
     have q326 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q319 _ q325
     let q327 := q302 + (q133 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999932115709493474302169837546065006832423796736
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1))))
     have q328 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 1 (q302 + (q133 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999931526000151600315812655517870327578113343488
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)))) + q319) (q327 + q319) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q326
     have q329 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q318 _ q238
     have q330 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q124 _ q329
     have q331 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q294 _ q330
     have q332 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q327 _ q331
     have q333 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q328 q332
     have q334 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q335 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q334 1
     have q343 := fun (q336 : 0 ≤ q49) (q337 : 0 < q41) => have q341 := (fun (q338 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) < 0) => have q339 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulMP _ _ q338 q337 :);
       (OAI.NumberTheory.HeckeWeil.Money.absurdLt _ _ q339 q336 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q341 :)
     have q349 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999929167162784104370383927405091610560871530496 2948546709369931785910140973396271552266240
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q350 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q349
     have q351 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q350
     have q352 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q133 _ q351
     have q353 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q302 _ q352
     let q354 := q294 + q125
     have q355 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q354 _ q353
     let q356 := q302 + (q133 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999929167162784104370383927405091610560871530496
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1))))
     have q357 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 5 (q356 + q354) (q327 + q354) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q355
     have q358 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q294 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q119 _ q124 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q118 q318 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
     have q359 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q327 _ q358
     have q360 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q357 q359
     have q361 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q125 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q116 _ q289 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 589709341873986357182028194679254310453248 q114 _ q115 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 589709341873986357182028194679254310453248 589709341873986357182028194679254310453248 _)))
     have q362 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q356 _ q361
     have q363 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q81
     have q370 := fun (q364 : 0 < q7) => have q368 := (fun (q365 : q5 ≤ 0) => have q366 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q10 q365 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q366 q364 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q368 :)
     have q374 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 589709341873986357182028194679254310453248 1
     have q375 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q301 _ q374
     have q376 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q130 _ q375
     let q377 := q133 + (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + (OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572800000000000000000000000000000000000000000000000000000000000004649958543974624103227014010555112609546240
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)))
     have q378 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q377 _ q376
     let q379 := q289 + (OAI.NumberTheory.HeckeWeil.Money.scale 1179418683747972714364056389358508620906496 (log q81) + q115) + q125
     have q380 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q379 _ q378
     have q381 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 589709341873986357182028194679254310453248 q354 _ _ _ q361) q380
     have q382 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999929167162784104370383927405091610560871530496 75482795759870253719299608918944551738015744
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q383 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q382
     have q384 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q383
     have q385 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q133 _ q384
     have q386 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q302 _ q385
     have q387 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q379 _ q386
     let q388 := q356 + q379
     have q389 := OAI.NumberTheory.HeckeWeil.Money.payScale 589709341873986357182028194679254310453248 128 q388 (q302 + q377 + q379) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q387
     have q390 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q389
     have q391 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q381 q390
     have q392 := OAI.NumberTheory.HeckeWeil.Money.payScale 1733 340282366920938463463374607431768211456 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q301 + q130 + q377 + q354) q388 q83 q391
     have q393 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 867720035648393081831605248951008939212799999999999999999999999999999999999999999999999999999999992628128247542659862544867918591892375308597563 1733 q81
     have q394 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ q393
     have q395 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q130 _ q394
     have q396 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q377 _ q395
     have q397 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q354 _ q396
     have q399 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000003799252626672277944568577491975692080906240 8507059173023461586584365185794205286400000000000000000000000000000000000000000000000000000000000000850705917302346158658436518579420528640000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q400 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248 (log 1)) _ q399
     have q401 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 589709341873986357182028194679254310453248
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q400
     have q402 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q133 _ q401
     let q403 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q127 + q130
     have q404 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q403 _ q402
     have q405 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q354 _ q404
     let q406 := q403 + q134 + q354
     have q407 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 10000 q406 (q403 + q377 + q354) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q405
     have q408 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 5897093418739863571820281946792543104532480000000000000000000000000000000000000000000000000000000000589709341873986357182028194679254310453248 1
     have q409 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q127 _ q408
     have q410 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q130 _ q409
     have q411 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q134 _ q410
     have q412 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q354 _ q411
     have q413 := OAI.NumberTheory.HeckeWeil.Money.payScale 850705917302346158658436518579420528640000000000000000000000000000000000000000000000000000000000000085070591730234615865843651857942052864 6932 q406 (q135 + q354) 1 q412
     have q422 := fun (q75 : q76 = q77 → q48 = q49 → 0 < q7 → q5 ≤ q48 → 0 < q49) (q78 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) → 0 ≤ log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) → 1 < OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
       (q79 : q80 = q77 → q76 = q77 → q80 ≤ q81 → 0 < q7 → OAI.NumberTheory.HeckeWeil.Money.scale 32 q5 ≤ q81) (q82 : OAI.NumberTheory.HeckeWeil.Money.scale 340282366920938463463374607431768211456 q83 ≤ q81) (q84 : q49 ≤ q5)
       (q85 : q80 ≤ q81) (q86 : q5 ≤ q48) (q87 : q88 = log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q89) (q90 : q48 = q49) (q91 : q92 < q88) (q93 : log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) ≤ q94) (q95 : 0 < q41) (q96 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q97 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q98 : log 1 = 0) (q99 : q100 ≤ q92) (q101 : log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) = OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
       (q102 : OAI.NumberTheory.HeckeWeil.Money.scale 1
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) = OAI.NumberTheory.HeckeWeil.Money.scale 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 1)
       (q103 : q76 = q77) (q104 : q80 = q77) (q105 : q106 = q107) (q108 : q89 = OAI.NumberTheory.HeckeWeil.Money.scale 101 q81) (q109 : @LT.lt ℝ _ 0 1) => have q146 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q108 :);
       have q147 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q136 q145 q146 :); have q163 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q156 q162 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q105) :);
       have q164 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q147 q163 :); have q175 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q172 q174 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q104) :);
       have q193 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q103 :); have q194 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q184 q192 q193 :); have q195 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q175 q194 :);
       have q196 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q164 q195 :); have q210 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q203 q209 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q102) :);
       have q214 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q208 q213 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q101) :); have q215 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q210 q214 :);
       have q223 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 589709341873986357182028194679254310453248 _) q222 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q98) :);
       have q237 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q225 q236 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q88 _ q87) :); have q272 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q269 q271 q99 :);
       have q282 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q279 q281 q93 :); have q283 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q272 q282 :); have q288 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ q278 _ q92 q270) q287 q91 :);
       have q297 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q292 q296 q85 :); have q398 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q392 q397 q82 :);
       have q414 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q407 q413 q96 :); have q415 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q398 q414 :); have q420 := (fun (q110 : 0 < q7) =>
       have q259 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ (q75 q103 q90 q110 q86) :); have q260 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q252 q258 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q259) :);
       have q261 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q237 q260 :); have q262 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q223 q261 :); have q263 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q215 q262 :);
       have q264 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q196 q263 :); have q305 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032435515 _) q304 q110 :);
       have q306 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q297 q305 :); have q307 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q288 q306 :); have q308 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q283 q307 :);
       have q313 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q310 q312 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q49 q120 (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right q49) _ q5 _
       (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q5) (q75 q103 q90 q110 q86) q84) :); have q344 := (OAI.NumberTheory.HeckeWeil.Money.relax _ _ (q75 q103 q90 q110 q86) :);
       have q345 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q343 q344 q95 :); have q346 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _
       (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q335 q109 (q78 q97 q345) :); have q347 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q320 q333 q346 :);
       have q348 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q313 q347 :); have q371 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q370 q110 :); have q372 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _
       (OAI.NumberTheory.HeckeWeil.Money.scale 32 q5) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q5 _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q5) 5) _ _ _ q363 q371 (q79 q104 q103 q85 q110) :);
       have q373 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q360 q362 q372 :); have q416 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q373 q415 :); have q417 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q348 q416 :);
       have q418 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q308 q417 :); have q419 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q264 q418 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q419 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q420 :)
     let q428 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q49
     let q429 := q428 + OAI.NumberTheory.HeckeWeil.Money.scale 100 q48
     let q430 := q77 + q182 + q429
     have q431 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q430 (q77 + q76 + q429) q7 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q7 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q182 q76 q77 q7
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q7)))
     let q432 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q5 + q182
     have q433 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q430 (q432 + q429) q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ q429 q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q77 _ q182 q5
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q5)))
     have q437 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q48
     have q438 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q428 _ q437
     have q439 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q432 _ q438
     have q440 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q49
     let q441 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q48
     have q442 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q441 _ q440
     have q443 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q432 _ q442
     let q446 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q49 + q441
     have q447 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q432 + q446)
     have q448 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 200 q5) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q7)
     have q449 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q446 _ q448
     have q457 := fun (q423 : q76 = q77) (q424 : q48 = q49) (q425 : 0 < q7) (q426 : q5 ≤ q48) => have q434 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q423 :);
       have q435 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q431 q433 q434 :); have q436 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q424 :);
       have q444 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q439 q443 q436 :); have q445 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q435 q444 :);
       have q450 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q447 q449 q425 :); have q451 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q5
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q77 _ q76 q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q5))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q429 _ q48 q438) q426 :); have q455 := (fun (q427 : q49 ≤ 0) =>
       have q452 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 100 _ _ _ q49 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q446 _ q49 q442)
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _) q427) q451 :); have q453 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q450 q452 :); have q454 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q445 q453 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q454 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q455 :)
     have q458 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q457
     have q463 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 1
     have q464 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q463
     have q470 := fun (q459 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q460 : 0 ≤ log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) => have q462 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6931 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 13862 10000 _))) q459 :); have q468 := (fun (q461 : OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) ≤ 1) =>
       have q465 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 2 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 13862 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 13862 _))) q464 q461 :); have q466 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q465 (@OAI.NumberTheory.HeckeWeil.Money.payLe 3862 _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 3862 _) (@OAI.NumberTheory.HeckeWeil.Money.payRight 3862 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 3862 _)) q460) :);
       have q467 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q462 q466 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q467 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q468 :)
     have q471 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q470
     let q477 := OAI.NumberTheory.HeckeWeil.Money.scale 25 q81 + q170
     let q478 := OAI.NumberTheory.HeckeWeil.Money.scale 17 q7
     let q479 := OAI.NumberTheory.HeckeWeil.Money.scale 25 q80
     let q480 := q478 + q479
     let q481 := OAI.NumberTheory.HeckeWeil.Money.scale 25 q81 + OAI.NumberTheory.HeckeWeil.Money.scale 2500 q5 + q480
     have q482 := OAI.NumberTheory.HeckeWeil.Money.payScale 25 100 (q477 + q480) q481 q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2500 _ _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2500 q170 _ _ q5
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2500 q5)))
     let q484 := OAI.NumberTheory.HeckeWeil.Money.scale 50 q80
     let q485 := q182 + q484
     let q486 := q477 + q485
     have q487 := OAI.NumberTheory.HeckeWeil.Money.payScale 17 1 q486 (q477 + (q478 + q484)) q7 (@OAI.NumberTheory.HeckeWeil.Money.payRight 17 _ _ q477 q7 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17 q182 q478 _ q7
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17 q7)))
     let q488 := OAI.NumberTheory.HeckeWeil.Money.scale 1700 q5
     let q489 := OAI.NumberTheory.HeckeWeil.Money.scale 25 q81 + q488
     have q490 := OAI.NumberTheory.HeckeWeil.Money.payScale 17 100 q486 (q489 + q485) q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1700 q477 _ q485 q5 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1700 q170 _ _ q5
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1700 q5)))
     let q495 := OAI.NumberTheory.HeckeWeil.Money.scale 50 q81 + q488
     let q496 := q182 + q479
     have q497 := OAI.NumberTheory.HeckeWeil.Money.payZero 17 (q495 + q496)
     have q498 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q479 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17 q7)
     have q499 := OAI.NumberTheory.HeckeWeil.Money.payRight 17 q496 q480 q495 q7 q498
     have q501 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q81
     have q502 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q488 _ q501
     have q503 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q480 _ q502
     have q504 := OAI.NumberTheory.HeckeWeil.Money.payScale 25 32 (q489 + q480) q481 q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 800 q489 _ q480 q5 (@OAI.NumberTheory.HeckeWeil.Money.payRight 800 q488 _ _ q5
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1700 800 q5)))
     have q511 := fun (q472 : q80 = q77) (q473 : q76 = q77) (q474 : q80 ≤ q81) (q475 : 0 < q7) => have q483 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q482 (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q480 _ q477 q80
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q479 _ q478 q80 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q80))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q472) :);
       have q491 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q473 :); have q492 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q487 q490 q491 :); have q493 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q483 q492 :);
       have q494 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 _ q485 q489 q80 (@OAI.NumberTheory.HeckeWeil.Money.payRight 25 q479 q484 q182 q80
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q80))) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25 q489 _ _ q81 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 25 _ _ q488 q81
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 25 25 q81))) q474 :); have q500 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q497 q499 q475 :); have q509 := (fun (q476 : q81 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q5) =>
       have q505 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q503 q504 q476 :); have q506 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q500 q505 :); have q507 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q494 q506 :);
       have q508 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q493 q507 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q508 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q509 :)
     have q512 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q511
     have q515 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 101 0 q81
     have q520 := fun (q513 : 0 < q100) => have q518 := (fun (q514 : q81 ≤ 0) => have q516 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q515 q514 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q516 q513 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q518 :)
     let q528 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q81
     let q529 := OAI.NumberTheory.HeckeWeil.Money.scale 10200 q5
     let q530 := q106 + q529
     let q531 := OAI.NumberTheory.HeckeWeil.Money.scale 10200 q49
     let q532 := OAI.NumberTheory.HeckeWeil.Money.scale 10200 q48
     let q533 := OAI.NumberTheory.HeckeWeil.Money.scale 102 q80 + q532
     let q534 := q531 + q533
     let q535 := q528 + q530 + q534
     have q536 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 102 q535 (q107 + q530 + q534) q81 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 102 _ _ _ q81 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 102 _ q107 _ q81
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 102 q81)))
     have q537 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q100
     have q538 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q529 _ q537
     have q539 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q528 _ q538
     have q540 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q534 _ q539
     let q541 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q100
     let q542 := q541 + q529
     let q543 := q528 + q542
     let q544 := q543 + q534
     have q545 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q535 q544 q100 q540
     have q547 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10200 q5
     have q548 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q541 _ q547
     let q549 := q541 + q170
     have q550 := OAI.NumberTheory.HeckeWeil.Money.payRight 10200 q549 q542 q528 q5 q548
     have q551 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q534 _ q550
     let q552 := q528 + q549
     have q553 := OAI.NumberTheory.HeckeWeil.Money.payScale 102 100 (q552 + q534) q544 q5 q551
     have q554 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q531 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 102 _ _ q532 q80 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 102 102 q80))
     have q555 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q552 _ q554
     have q557 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10200 10200 q48
     have q558 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 204 q80) _ q557
     have q559 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q54 _ q558
     have q560 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q552 _ q559
     have q564 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q54 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 102 _ _ q532 q80 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 102 102 q80))
     have q565 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q543 _ q564
     let q568 := q107 + q542
     let q569 := q54 + q533
     have q570 := OAI.NumberTheory.HeckeWeil.Money.payZero 10200 (q568 + q569)
     have q571 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10200 q49
     have q572 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q533 _ q571
     have q573 := OAI.NumberTheory.HeckeWeil.Money.payRight 10200 q569 q534 q568 q49 q572
     have q580 := fun (q521 : q106 = q107) (q522 : q80 = q77) (q523 : q48 = q49) (q524 : q48 ≤ q5) (q525 : q80 ≤ q81) (q526 : 0 < q49) => have q546 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q536 q545
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q521) :); have q556 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q553 q555 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q522) :);
       have q561 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10200 _ _ q552 q49 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10200 q54 q531 _ q49
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10200 q49))) q560 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q523) :); have q562 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q556 q561 :);
       have q563 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q546 q562 :); have q566 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q565 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 102 q543 _ _ q81
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 102 q528 q107 q542 q81 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 102 q81))) q525 :); have q567 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 10200 _ _ _ q48 q5 q560 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10200 q552 q543 _ q5 q550) q524) q566 :); have q574 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q570 q573 q526 :);
       have q578 := (fun (q527 : q100 ≤ 0) => have q575 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q574 (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q100 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q568 q534 q100
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q530 q542 q107 q100 q538)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q527) :); have q576 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q567 q575 :);
       have q577 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q563 q576 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q577 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q578 :)
     have q581 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 101 0 q81
     have q582 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q4 100
     have q583 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q66 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q70)
     have q584 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q583
     have q585 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
     have q586 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q585 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q4 99))
     have q587 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
     have q588 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q586 q587
     have q589 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q588 (@And.left _ _ (@ParamV.P_bounds u))
     have q590 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q584 q589
     have q591 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q580 q581 q582 q65 q71 q590 q46
     have q592 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q520 q591
     have q593 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q363 128 q592
     have q594 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q70
     have q595 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q583 q594
     have q596 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
     have q597 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 101
     have q598 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 100
     have q599 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q587 q598
     have q600 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 100
     have q601 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q599 q600
     have q602 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q597 q601
     have q603 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q596 q602
     have q604 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (log (Nat.cast m))
     have q605 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q603 q604
     have q611 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q81
     have q612 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 101
     have q613 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q611 q612
     have q614 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q81 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 101 0)
     have q615 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q613 q614
     have q616 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q92
     have q617 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q615 q616
     have q618 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q617 low
     have q619 := OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0
     have q620 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q5
     have q621 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 101
     have q624 := fun (q1 : (¬2 * ParamV.P u ^ 101 ≤ log (Nat.cast m) :)) => have q606 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q605 q1 :); have q607 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q606 :);
       have q608 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ hpos (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q607) :); have q609 := (OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q608 :);
       have q610 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ hpos q607 :); have q622 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q422 q458 q471 q512 q593 q72 q590 q595 q609 q65 q610
       (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q41 (@exp_pos _) q44) q45 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper OAI.NumberTheory.HeckeWeil.Money.LogConst.lower log_one q618
       (@log_exp _) q619 q620 q582 q581 q621 OAI.NumberTheory.HeckeWeil.Money.DB.onePos :); (OAI.NumberTheory.HeckeWeil.Money.badPair _ _ q74 q622 :)
     exact Classical.byContradiction q624)
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := log (ParamV.P u)
     have q3 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 103 q2
     let q4 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 101 0 * q2
     let q5 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q4
     have q6 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q5 _ q3
     let q7 := log (log (Nat.cast m))
     let q8 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q7
     have q9 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q8 _ q6
     have q10 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 10198)
     have q11 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     let q12 := 10200 * log 2 * Nat.cast g * (1 + Nat.cast g)
     let q13 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q12
     let q14 := q4 + q12
     let q15 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q14
     let q16 := q13 + (q15 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (ParamV.P u ^ 103)))
     have q17 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q9
     let q18 := q8 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q2 + q5)
     let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 103 q2 + q5
     have q20 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 103 (q18 + q16) (q8 + q19 + q16) q2 q17
     have q21 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log (ParamV.P u ^ 103) :)
     have q22 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q15 _ q21
     have q23 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q13 _ q22
     have q24 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q18 _ q23
     have q25 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 103
     have q26 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q20 q24 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q25)
     have q27 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q2) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q4)
     have q28 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q8 _ q27
     let q29 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (ParamV.P u ^ 103))
     let q30 := q13 + (q15 + q29)
     have q31 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q30 _ q28
     let q32 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q4
     let q33 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q2 + q32
     let q34 := q8 + q33 + q30
     have q35 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q34 (q18 + q30) q4 q31
     have q36 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 102 q2
     have q37 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q32 _ q36
     let q38 := OAI.NumberTheory.HeckeWeil.Money.scale 102 q2
     let q39 := q38 + q32
     have q40 := OAI.NumberTheory.HeckeWeil.Money.payRight 102 q33 q39 q8 q2 q37
     have q41 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q30 _ q40
     let q42 := q8 + q39
     have q43 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 102 q34 (q42 + q30) q2 q41
     have q44 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 101 0 q2
     have q45 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q44
     have q46 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q35 q43 q45
     have q47 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q29 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q14)
     have q48 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q13 _ q47
     have q49 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q42 _ q48
     have q50 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q38 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q4)
     let q51 := q38 + q5
     have q52 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q39 q51 q8 q4 q50
     let q53 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q14 + q29
     have q54 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q13 + q53) _ q52
     have q55 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q53 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q12)
     let q56 := q8 + q51
     have q57 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q56 _ q55
     have q58 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q54 q57
     have q59 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q14
     have q60 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q59
     have q61 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q49 q58 q60
     have q62 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q46 q61
     have q63 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q26 q62
     have q64 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 101
     have q65 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) q64
     have q66 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q2 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 101 0)
     have q67 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q65 q66
     have q68 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q12
     have q69 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HAdd.hAdd _ _ _ _ q67 q68
     have q70 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) q69
     have q71 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q70 high
     have q72 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q51 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q7)
     let q73 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q7
     let q74 := q73 + q51
     let q75 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q12
     have q76 := OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q74 q56 (q75 + q53) q7 q72
     have q77 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q75 _ q47
     have q78 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q74 _ q77
     have q79 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q76 q78 q71
     have q80 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 102 1 q2
     have q81 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q5 _ q80
     have q82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q73 _ q81
     have q83 := OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q74 (q73 + q19) q30 q2 q82
     have q84 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q30 _ q74 q12 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q13 q75 _ q12
       (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q12))) q83 tiny
     have q85 := OAI.NumberTheory.HeckeWeil.Money.DB.oddSame (ParamV.P u) 51
     have q86 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
     have q87 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ (Nat.cast u.base.t) q86
     have q88 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast (Param.r u.base))
     have q89 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
     have q90 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q89 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)))
     have q91 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q88 q90
     have q92 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q91 (Param.r_eq u.base)
     have q93 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q87 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q92)
     have q94 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q93
     have q95 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
     have q96 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (α := ℝ) (β := ℝ) (Nat.cast (Param.r u.base)) (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q95 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q88 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99))
     have q97 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
     have q98 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q96 q97
     have q99 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q98 (@And.left _ _ (@ParamV.P_bounds u))
     have q100 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q94 q99
     have q101 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q85 q100
     have q102 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (log (Nat.cast m))
     have q103 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 103
     have q104 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 102
     have q105 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q97 q104
     have q106 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 102
     have q107 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q105 q106
     have q108 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q103 q107
     have q109 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q102 q108
     have q117 := fun (q1 : (¬log (Nat.cast m) ≤ ParamV.P u ^ 103 :)) => have q110 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q109 q1 :); have q111 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q110 :);
       have q112 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q101 q111 :); have q113 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q16 q30 _ _ q23)
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q16 q7 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q73 q8 q19 q7 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q7))) q112 :);
       have q114 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q84 q113 :); have q115 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q79 q114 :); have q116 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q63 q115 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q116 :)
     exact Classical.byContradiction q117)

set_option maxHeartbeats 4000000 in
private lemma pick_prime (u : ParamV) :
    ∃ p : Nat.Primes, u.P ≤ log p.val ∧ log p.val ≤ 2 * u.P := by
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul_eventually ⌈exp u.P⌉₊
    (by (set_option backward.isDefEq.respectTransparency false in
         let q2 := rexp (ParamV.P u)
         have q3 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 (ParamV.P u)
         have q4 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
           (OAI.NumberTheory.HeckeWeil.Money.scale 194604082818415497870069304244153922449571839999999999999999999999999999999999999999999999999999999434468741142847083462434961302595116275335168 1) _ q3
         let q5 := log (ParamV.P u)
         let q6 := OAI.NumberTheory.HeckeWeil.Money.scale 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497984 q5
         let q7 : ℝ := Nat.cast (Param.r u.base)
         let q8 := log q7
         let q9 := OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079500 q8
         let q10 := q6 + q9
         have q11 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q10 _ q4
         let q12 : ℝ := Nat.cast u.base.t
         let q13 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q12
         let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079500 q13
         let q15 := log q2
         let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q15
         let q17 := q14 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 (log 1) + q16)
         let q18 := OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 280732952709774232357284051131208774451199999999999999999999999999999999999999999999999999999999999260101590967586716952996008337015881129263104
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q17
         have q19 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _ q11
         let q20 := log (q7 ^ 100)
         let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259460795 q20
         let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184 (log q5)
         let q23 := q21 + q22
         let q24 := OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184 (log q8)
         let q25 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q12)
         let q26 := OAI.NumberTheory.HeckeWeil.Money.scale 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079500 q25
         let q27 := q24 + q26
         let q28 := q23 + q27
         let q29 := log q13
         let q30 := OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184 q29
         let q31 := OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q30
         let q32 := log q12
         let q33 := OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184 q32
         let q34 := q33 + (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184 (log (rexp
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0)))
         let q35 := q31 + q34
         let q36 := q28 + q35
         have q37 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q36 _ q19
         have q38 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q15
         have q39 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
           (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 (log 1)) _ q38
         have q40 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q14 _ q39
         have q41 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 280732952709774232357284051131208774451199999999999999999999999999999999999999999999999999999999999260101590967586716952996008337015881129263104
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q40
         let q42 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (ParamV.P u)
         let q43 := OAI.NumberTheory.HeckeWeil.Money.scale 194604082818415497870069304244153922449571839999999999999999999999999999999999999999999999999999999434468741142847083462434961302595116275335168 1 + q42
         let q44 := q43 + q10
         have q45 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q44 _ q41
         have q46 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q36 _ q45
         have q47 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (log_exp (ParamV.P u))
         have q48 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q37 q46 q47
         let q49 := OAI.NumberTheory.HeckeWeil.Money.scale 17014118346046923173168730371588410572799999999999999999999999999999999999999999999999999999999999855453495049856075736173880756703772064874496 q15
         let q50 := q14 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 (log 1) + q49)
         let q51 := OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 280732952709774232357284051131208774451199999999999999999999999999999999999999999999999999999999999260101590967586716952996008337015881129263104
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q50
         have q52 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q51 _
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079500 _ q10 q43 q8
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079500 _ q9 q6 q8
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079500 q8)))
         have q53 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q36 _ q52
         let q54 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q8
         let q55 := q6 + q54
         let q56 := q43 + q55 + q51
         have q57 := OAI.NumberTheory.HeckeWeil.Money.payScale 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259460795 100 (q56 + q36)
           (q44 + q51 + q36) q8 q53
         have q58 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q35 _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259460795 q23 _ q27 q20
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259460795 q21 _ q22 q20
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259460795 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259460795 q20)))
         have q59 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q56 _ q58
         have q60 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q7 100
         have q61 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q57 q59 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q60)
         have q62 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q48 q61
         have q63 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q51 _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 126547609434227805177394382757800280158371840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q43 q55 _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 126547609434227805177394382757800280158371840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q42 _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999434468741142847083462434961302595116275335168 126547609434227805177394382757800280158371840000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
         let q64 := OAI.NumberTheory.HeckeWeil.Money.scale 136112946768375385385349842972707284582399999999999999999999999999999999999999999999999999999999998843627960398848605889391046053630176518921590 q20 + q22
         let q65 := q64 + q27
         let q66 := q65 + q35
         have q67 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q66 _ q63
         let q68 := OAI.NumberTheory.HeckeWeil.Money.scale 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999434468741142847083462434961302595116275335168 1 + q42
         let q69 := q68 + q55
         let q70 := q69 + q51
         let q71 := q70 + q66
         have q72 := OAI.NumberTheory.HeckeWeil.Money.payScale 12654760943422780517739438275780028015837184 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q71 (q56 + q66) 1 q67
         have q73 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12654760943422780517739438275780028015837184 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
         have q74 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
           (OAI.NumberTheory.HeckeWeil.Money.scale 280732952709774232357284051131208774451199999999999999999999999999999999999999999999999999999999999260101590967586716952996008337015881129263104 (log
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q73
         have q75 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q50 _ q74
         have q76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q69 _ q75
         have q77 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q66 _ q76
         have q78 := OAI.NumberTheory.HeckeWeil.Money.payScale 12654760943422780517739438275780028015837184 1 q71 (q69 + (OAI.NumberTheory.HeckeWeil.Money.scale 25309521886845561035478876551560056031674368
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 280732952709774232357284051131208774451199999999999999999999999999999999999999999999999999999999999260101590967586716952996008337015881129263104
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q50) + q66) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q77
         have q79 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q72 q78 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
           (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
         have q80 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12654760943422780517739438275780028015837184 12654760943422780517739438275780028015837184 (log (rexp
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
         have q81 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
           (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 (log
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0))) _ q80
         have q82 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q33 _ q81
         have q83 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q82
         have q84 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q65 _ q83
         have q85 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q70 _ q84
         have q86 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q77 q85 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
         have q87 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q79 q86
         have q88 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q62 q87
         have q89 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12654760943422780517739438275780028015837184 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999915071986581505257350347502102571858016600064
           (log 1)
         have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q49 _ q89
         have q91 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q14 _ q90
         have q92 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 280732952709774232357284051131208774451199999999999999999999999999999999999999999999999999999999999260101590967586716952996008337015881129263104
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q91
         have q93 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q69 _ q92
         have q94 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q65 + (q31 + (q33 + (OAI.NumberTheory.HeckeWeil.Money.scale 25309521886845561035478876551560056031674368 (log (rexp
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0)))))) _ q93
         have q95 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ log_one
         have q96 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q94
           (@OAI.NumberTheory.HeckeWeil.Money.payZero 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999915071986581505257350347502102571858016600064 _) q95
         have q97 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 (log
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0))
         have q98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25309521886845561035478876551560056031674368 (log (rexp
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q97
         have q99 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q33 _ q98
         have q100 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q99
         have q101 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q65 _ q100
         let q102 := q14 + (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184 (log 1) + q49)
         let q103 := q69 + (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 280732952709774232357284051131208774451199999999999999999999999999999999999999999999999999999999999260101590967586716952996008337015881129263104
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q102)
         have q104 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q103 _ q101
         have q105 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 280732952709774232357284051131208774451199999999999999999999999999999999999999999999999999999999999260101590967586716952996008337015881129263104 76563532557211154279259286672147847577599999999999999999999999999999999999999999999999999999999999349540727724352340812782463405166974291935232
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
         have q106 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q105
         have q107 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q102 _ q106
         have q108 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q69 _ q107
         let q109 := q31 + (q33 + (OAI.NumberTheory.HeckeWeil.Money.scale 25309521886845561035478876551560056031674368 (log (rexp
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0))))
         let q110 := q65 + q109
         have q111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q110 _ q108
         have q112 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 9 (q103 + q110)
           (q69 + (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 357296485266985386636543337803356622028799999999999999999999999999999999999999999999999999999999998609642318691939057765778471742182855421198336
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q102) + q110) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q111
         have q113 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12654760943422780517739438275780028015837184 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248
           (log 1)
         have q114 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q49 _ q113
         have q115 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q14 _ q114
         have q116 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 357296485266985386636543337803356622028799999999999999999999999999999999999999999999999999999999998609642318691939057765778471742182855421198336
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q115
         have q117 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q69 _ q116
         have q118 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q110 _ q117
         have q119 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q112 q118
         have q120 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q104 q119 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (@OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 511 1 9 0 rfl))
         have q121 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q96 q120
         have q122 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079500 q13
         let q123 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999940381508468350818385826378654131914048274432 (log 1) + q49
         have q124 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q123 _ q122
         have q125 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 357296485266985386636543337803356622028799999999999999999999999999999999999999999999999999999999998609642318691939057765778471742182855421198336
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q124
         have q126 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q69 _ q125
         have q127 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q110 _ q126
         have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q109 _
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079500 q27 _ q64 q25
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079500 q26 _ q24 q25
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079500 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079500 q25)))
         let q129 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q13
         let q130 := OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 357296485266985386636543337803356622028799999999999999999999999999999999999999999999999999999999998609642318691939057765778471742182855421198336
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + (q129 + q123)
         let q131 := q69 + q130
         have q132 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q128
         have q133 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q12 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
         have q134 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
         have q135 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q133 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q134)
         have q136 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q127 q132 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q135)
         have q137 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 12654760943422780517739438275780028015837184 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
         have q138 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q30 _ q137
         let q139 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q32 + (OAI.NumberTheory.HeckeWeil.Money.scale 25309521886845561035478876551560056031674368 (log (rexp
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0)))
         have q140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q139 _ q138
         let q141 := q64 + (q24 + OAI.NumberTheory.HeckeWeil.Money.scale 13611294676837538538534984297270728458239999999999999999999999999999999999999999999999999999999999884362796039884860588939104605363017651892159000 q25)
         have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q141 _ q140
         have q143 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q142
         have q144 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 12654760943422780517739438275780028015837184 q32
         have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 25309521886845561035478876551560056031674368 (log (rexp
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0))) _ q144
         have q146 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q31 _ q145
         have q147 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q141 _ q146
         have q148 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q147
         have q149 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q143 q148
         have q150 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12654760943422780517739438275780028015837184 12654760943422780517739438275780028015837184 q29
         have q151 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q150
         have q152 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q139 _ q151
         have q153 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q141 _ q152
         have q154 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q153
         have q164 := fun (q155 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q156 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q158 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
           (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _)))
           (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q155 :);
           have q159 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q156 :); have q162 := (fun (q157 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q160 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q159
           (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _))
           (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q157) :); have q161 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q158 q160 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q161 :) :);
           (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q162 :)
         have q165 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q164 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
         have q166 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
         have q167 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
         have q168 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
         have q169 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
         have q170 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q169 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
         have q171 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q167 q170
         have q172 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q171 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
         have q173 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q166 q172
         have q174 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q173
         have q175 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q12
         have q176 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q174 q175
         have q177 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q176 (Param.t_big u.base)
         have q178 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q177
         have q179 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q165 q178
         have q180 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q179
         have q181 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q149 q154 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q180)
         have q182 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0))) _ q80
         have q183 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q32) _ q182
         let q184 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 25309521886845561035478876551560056031674368 q29
         have q185 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q184 _ q183
         have q186 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q141 _ q185
         have q187 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q186
         have q188 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184 (log (rexp
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0))) _ q144
         have q189 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q184 _ q188
         have q190 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q141 _ q189
         have q191 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q190
         have q192 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q187 q191 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q12 (@exp_pos _) q177)
         have q193 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q181 q192
         have q194 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q136 q193
         have q195 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q121 q194
         have q196 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q88 q195
         let q197 := q33 + (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184 (log (rexp
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))) + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0)))
         let q198 := q184 + q197
         have q199 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079500 q27 _ q64 q25
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079500 q26 _ q24 q25
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079500 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079500 q25)))
         have q200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q131 _ q199
         have q201 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079500 q8
         have q202 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q6 _ q201
         have q203 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q68 _ q202
         have q204 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q130 _ q203
         have q205 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q65 + q198) _ q204
         have q206 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q12 q134
         have q207 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
         have q208 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q207 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q12 q12 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) q175))
         have q209 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) q208
         have q210 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q209 (Param.r_eq u.base)
         have q211 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q206 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q210)
         have q212 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q200 q205 q211
         have q213 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q27 _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259460795 q21 _ q22 q20
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259460795 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259460795 q20))
         have q214 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ q213
         have q215 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q68 + q10 + q130) _ q214
         have q216 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q130 _
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259460795 q10 _ q68 q5
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259460795 q6 _ q9 q5
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497984 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259460795 q5)))
         let q217 := q28 + q198
         have q218 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q217 _ q216
         have q219 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q206 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q210)
         have q220 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q219
         have q221 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
         have q222 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q7 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q221 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q7 q7 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q7) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q7 99))
         have q223 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
         have q224 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q222 q223
         have q225 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q224 (@And.left _ _ (@ParamV.P_bounds u))
         have q226 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q220 q225
         have q227 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q215 q218 q226
         have q228 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q212 q227
         have q229 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12654760943422780517739438275780028015837184 12654760943422780517739438275780028015837184 (log q8)
         have q230 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q26 _ q229
         have q231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ q230
         let q232 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q30
         let q233 := q232 + q197
         have q234 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q233 _ q231
         let q235 := OAI.NumberTheory.HeckeWeil.Money.scale 136112946768375385385349842972707284582399999999999999999999999999999999999999999999999999999999998843627960398848605889391046053630176518958779 q5 + q9
         let q236 := q68 + q235
         let q237 := q14 + q123
         let q238 := q236 + (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 357296485266985386636543337803356622028799999999999999999999999999999999999999999999999999999999998609642318691939057765778471742182855421198336
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q237)
         have q239 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q238 _ q234
         have q240 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q13
         have q244 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q25) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q13)
         have q245 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q8) _ q244
         have q246 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q8) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q129 q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q25))
         have q252 := fun (q241 : q25 = q13) (q242 : q25 ≤ q8) => have q247 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q245 q246 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q241) :); have q250 := (fun (q243 : q8 < q13) =>
           have q248 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q25 q8 q246 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q8
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q8)) q242) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q8 q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q8
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q8)) q245 q243) :); have q249 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q247 q248 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q249 :) :);
           (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q250 :)
         have q253 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q252 q135 q211
         have q254 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q240 _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q8) q179 q253
         have q255 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 12654760943422780517739438275780028015837184 _ q217 _ q29
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 12654760943422780517739438275780028015837184 _ q198 q28 q29 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 12654760943422780517739438275780028015837184 _ q184 q197 q29 q151))) q239 q254
         have q256 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 357296485266985386636543337803356622028799999999999999999999999999999999999999999999999999999999998533713753031402374659341842087502687326175232 75928565660536683106436629654680168095023104
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
         have q257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q256
         have q258 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q237 _ q257
         have q259 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q236 _ q258
         let q260 := q28 + q233
         have q261 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q260 _ q259
         let q262 := q236 + (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 357296485266985386636543337803356622028799999999999999999999999999999999999999999999999999999999998533713753031402374659341842087502687326175232
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q237)
         have q263 := OAI.NumberTheory.HeckeWeil.Money.payScale 12654760943422780517739438275780028015837184 6 (q262 + q260) (q238 + q260) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q261
         have q264 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q263 q239
         have q265 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q233 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 12654760943422780517739438275780028015837184 q23 _ q27 _
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 12654760943422780517739438275780028015837184 q22 _ q21 _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 12654760943422780517739438275780028015837184 12654760943422780517739438275780028015837184 _)))
         have q266 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q262 _ q265
         let q268 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q8
         have q270 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q8
         have q275 := fun (q267 : 0 < q268) => have q273 := (fun (q269 : q8 ≤ 0) => have q271 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q270 q269 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q271 q267 :) :);
           (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q273 :)
         let q277 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q268
         let q278 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q8
         let q283 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q25
         let q284 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q13 + q283
         let q285 := q54 + q277 + q284
         have q286 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q285 (q278 + q277 + q284) q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q54 q278 q277 q8
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q8)))
         let q287 := q54 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q268
         have q288 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q285 (q287 + q284) q268 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q284 q268 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q277 _ q54 q268
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q268)))
         have q290 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q13
         have q291 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q283 _ q290
         have q292 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q287 _ q291
         have q293 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q287 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q283 _ q129 q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q25))
         have q303 := fun (q276 : q277 = q278) (q279 : q25 = q13) (q280 : q25 ≤ q8) (q281 : 0 < q13) => have q289 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q286 q288 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q276) :);
           have q294 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q292 q293 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q279) :); have q295 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q289 q294 :);
           have q296 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q293 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q287 _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q54 q278 _ q8
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q8))) q280 :); have q301 := (fun (q282 : q268 ≤ 0) => have q297 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q284 q268
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q277 _ q278 q268 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q268))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q282 :);
           have q298 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q13 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q284 _ q13 q291) q281) q297 :); have q299 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q296 q298 :); have q300 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q295 q299 :);
           (OAI.NumberTheory.HeckeWeil.Money.crash _ q300 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q301 :)
         have q304 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q8
         have q305 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q303 q304 q135 q211 q179
         have q306 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q275 q305
         let q313 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q5
         let q314 := q313 + q54
         let q315 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q13
         let q316 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q20
         let q317 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q25
         let q318 := q316 + q317
         let q319 := q315 + q318
         let q320 := q313 + q278
         let q321 := q320 + q319
         have q322 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q314 + q319) q321 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q54 q278 _ q8
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q8)))
         have q323 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q317 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q20)
         have q324 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q315 _ q323
         have q325 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q314 _ q324
         have q327 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 36 q25
         let q328 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q20
         have q329 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q328 _ q327
         have q330 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q129 _ q329
         have q331 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q314 _ q330
         let q336 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q8
         let q337 := q313 + q336
         have q338 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q337 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q318 _ q129 q20 q323)
         have q339 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q336 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)
         let q340 := q129 + q318
         have q341 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q340 _ q339
         let q343 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q5 + q336
         have q344 := OAI.NumberTheory.HeckeWeil.Money.payZero 36 (q343 + q340)
         have q345 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q13
         have q346 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q318 _ q345
         have q347 := OAI.NumberTheory.HeckeWeil.Money.payRight 36 q340 q319 q343 q13 q346
         have q349 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q319 _ q339
         have q350 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 64 q8
         have q351 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q313 _ q350
         have q352 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q319 _ q351
         have q353 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 (q337 + q319) q321 q8 q352
         have q360 := fun (q307 : q20 = q278) (q308 : q25 = q13) (q309 : q25 ≤ q8) (q310 : q20 ≤ q5) (q311 : 0 < q13) => have q326 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q322 q325
           (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q307) :); have q332 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ q314 q13
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q129 q315 _ q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q13))) q331 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q308) :);
           have q333 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q331 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q314 _ _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 q54 _ q313 q8
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q8))) q309 :); have q334 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q332 q333 :); have q335 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q326 q334 :);
           have q342 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q338 q341 q310 :); have q348 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q344 q347 q311 :); have q358 := (fun
           (q312 : q5 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 q8) => have q354 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q349 q353 q312 :); have q355 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q348 q354 :);
           have q356 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q342 q355 :); have q357 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q335 q356 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q357 :) :);
           (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q358 :)
         have q361 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q360 q60 q135 q211 q226 q179
         have q362 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 q8) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q8 _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q8) 6) _ _ _
           (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q5) q306 q361
         have q363 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q264 q266 q362
         have q364 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q255 q363
         have q365 := OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _
           (@OAI.NumberTheory.HeckeWeil.Money.payLt 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079499 _ _ _ _ q13
           (@OAI.NumberTheory.HeckeWeil.Money.payZero 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079500 _)
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079500 _ _ q217 q13
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 6805647338418769269267492148635364229119999999999999999999999999999999999999999999999999999999999942181398019942430294469552302681508825946079500 q130 _ _ q13 q125)) q179) q364
         have q366 := OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q228 q365
         have q367 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 357296485266985386636543337803356622028799999999999999999999999999999999999999999999999999999999998533713753031402374659341842087502687326175232
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 _ q123 q14 q15
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 q16 q49 _ q15 q38))
         have q368 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q236 _ q367
         let q369 := q21 + OAI.NumberTheory.HeckeWeil.Money.scale 25309521886845561035478876551560056031674368 (log q5) + q27
         have q370 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q369 + q233) _ q368
         have q371 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184 (log (rexp
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))) _ q97
         have q372 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q33 _ q371
         have q373 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q232 _ q372
         have q374 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q369 _ q373
         let q375 := q14 + (OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999940381508468350818385826378654131914048274432 (log 1) + q16)
         let q376 := q236 + (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 357296485266985386636543337803356622028799999999999999999999999999999999999999999999999999999999998533713753031402374659341842087502687326175232
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q375)
         have q377 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q376 _ q374
         have q378 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0)
         let q380 : ℝ := max (-Int.cast ⌊-q2⌋) 0
         have q383 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q380) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q2)
         have q384 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0)) _ q383
         have q385 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q380
         have q386 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q2) _ q385
         have q387 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0)) _ q386
         have q393 := fun (q379 : q2 ≤ q380) (q381 : q380 < OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0) => have q388 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q384 q387 q379 :); have q391 := (fun
           (q382 : OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0 ≤ q2) => have q389 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ _ q2
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _)) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q2
           (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q2))) q382) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q380 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q380
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q380 q385)) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _)) q381) :);
           have q390 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q388 q389 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q390 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q391 :)
         have q394 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q380 (@OAI.NumberTheory.HeckeWeil.Money.Translate.nceil q2)
           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.zceil q2) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)))
         have q395 := @Nat.le_ceil ℝ semiring linearOrder FloorRing.toFloorSemiring q2
         have q396 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q394 q395
         have q397 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 511
         have q398 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q397 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q380 (@OAI.NumberTheory.HeckeWeil.Money.Translate.nceil q2)
           (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.zceil q2) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)))
         let q404 := OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184 1 + q42
         have q405 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q404 _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497984 _ _ q9 q5
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259460795 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497984 q5))
         let q406 := OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 561465905419548464714568102262417548902399999999999999999999999999999999999999999999999999999999996799155693629675283493428411167947952104669184
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q375
         have q407 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q406 _ q405
         let q408 := q232 + q34
         let q409 := q369 + q408
         have q410 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q409 _ q407
         have q411 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12654760943422780517739438275780028015837184 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497984 1
         have q412 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q42 _ q411
         have q413 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q235 _ q412
         have q414 := OAI.NumberTheory.HeckeWeil.Money.payLeft 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497984 (q404 + q235) q236 q406 1 q413
         have q415 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q409 _ q414
         have q416 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q410 q415
         have q417 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 357296485266985386636543337803356622028799999999999999999999999999999999999999999999999999999999998533713753031402374659341842087502687326175232 204169420152563078078024764459060926873599999999999999999999999999999999999999999999999999999999998265441940598272908834086569080445264778493952
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
         have q418 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q417
         have q419 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q375 _ q418
         have q420 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q236 _ q419
         have q421 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q409 _ q420
         let q422 := q376 + q409
         have q423 := OAI.NumberTheory.HeckeWeil.Money.payScale 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259497984 3 q422 (q236 + q406 + q409) (log
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q421
         have q424 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q423
         have q425 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q416 q424
         let q426 := OAI.NumberTheory.HeckeWeil.Money.scale 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259460795 q5 + q9
         let q427 := q5 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 3 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
         have q428 := OAI.NumberTheory.HeckeWeil.Money.payScale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 8
           (q404 + q426 + q406 + q409) q422 q427 q425
         have q429 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184 1) _ q3
         have q430 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q426 _ q429
         have q431 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q406 _ q430
         have q432 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q409 _ q431
         have q433 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (ParamV.P u)
         have q434 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q220 q225
         have q435 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ q433 3 q434
         have q436 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q428 q432 q435
         have q438 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q408 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 12654760943422780517739438275780028015837184 q23 _ q27 _
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 12654760943422780517739438275780028015837184 q22 _ q21 _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 12654760943422780517739438275780028015837184 12654760943422780517739438275780028015837184 _)))
         let q439 := OAI.NumberTheory.HeckeWeil.Money.scale 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 (ParamV.P u)
         let q440 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q439
         let q441 := OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 561465905419548464714568102262417548902399999999999999999999999999999999999999999999999999999999998418965094387791189764076510467791538131828736
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q375
         let q442 := q440 + q426 + q441
         have q443 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q442 _ q438
         have q444 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q441 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 12654760943422780517739438275780028015837184 q440 _ q426 _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 12654760943422780517739438275780028015837184 _ _ q439 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 12654760943422780517739438275780028015837184 _)))
         have q445 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q409 _ q444
         have q446 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q443 q445
         have q447 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 561465905419548464714568102262417548902399999999999999999999999999999999999999999999999999999999996799155693629675283493428411167947952104669184 1619809400758115906270648099299843586027159552
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
         have q448 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q447
         have q449 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q375 _ q448
         let q450 := OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184 1 + q439 + q426
         have q451 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q450 _ q449
         have q452 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q409 _ q451
         let q453 := q450 + q406 + q409
         have q454 := OAI.NumberTheory.HeckeWeil.Money.payScale 12654760943422780517739438275780028015837184 128 q453 (q450 + q441 + q409) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q452
         have q455 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q454
         have q456 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q446 q455
         let q457 := q28 + q408
         have q458 := OAI.NumberTheory.HeckeWeil.Money.payScale 37189 340282366920938463463374607431768211456 (q442 + q457) q453 (log q5 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q456
         have q459 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q440 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 37189 _ q6 q9 q5
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 68056473384187692692674921486353642291199999999999999999999999999999999999999999999999999999999999421813980199424302944695523026815088259460795 37189 q5))
         have q460 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q441 _ q459
         have q461 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q457 _ q460
         let q468 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q25
         let q469 := q316 + q468
         let q470 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q13 + q469
         let q471 := q320 + q470
         have q472 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q314 + q470) q471 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q314 q320 _ q8 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q54 q278 q313 q8
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q8)))
         have q474 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 q25
         have q475 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q328 _ q474
         have q476 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q129 _ q475
         have q477 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q314 _ q476
         have q482 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q468 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q20)
         have q483 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q469 (q328 + q468) q129 q20 q482
         let q484 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q8
         let q485 := q313 + q484
         have q486 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q485 _ q483
         have q487 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q484 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)
         let q488 := q129 + q469
         have q489 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q488 _ q487
         let q491 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q5 + q484
         have q492 := OAI.NumberTheory.HeckeWeil.Money.payZero 68 (q491 + q488)
         have q493 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q13
         have q494 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q469 _ q493
         have q495 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q491 _ q494
         have q497 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q470 _ q487
         have q498 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 q8
         have q499 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q313 _ q498
         have q500 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q470 _ q499
         have q501 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (q485 + q470) q471 q8 q500
         have q508 := fun (q462 : q20 = q278) (q463 : q25 = q13) (q464 : q25 ≤ q8) (q465 : q20 ≤ q5) (q466 : 0 < q13) => have q473 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q472
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q470 _ q314 q20 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q469 _ _ q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q316 q328 q468 q20
           (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q20)))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q462) :); have q478 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q314 q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q129 _ _ q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q13))) q477
           (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q463) :); have q479 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q477 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q314 _ _ q8
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 q54 _ q313 q8 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q8))) q464 :); have q480 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q478 q479 :);
           have q481 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q473 q480 :); have q490 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q486 q489 q465 :);
           have q496 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q492 q495 q466 :); have q506 := (fun (q467 : q5 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q8) =>
           have q502 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q497 q501 q467 :); have q503 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q496 q502 :);
           have q504 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q490 q503 :); have q505 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q481 q504 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q505 :) :);
           (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q506 :)
         have q509 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q508 q60 q135 q211 q226 q179
         have q510 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q8) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q8 _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q8) 5) _ _ _
           (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q5) q306 q509
         have q511 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q5) 128 q510
         have q512 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q458 q461 q511
         have q513 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 8507059173023461586584365185794205286399999999999999999999999999999999999999999999999999999999999927726747524928037868086940378351886032437248 12654760943422780517739438275780028015837184
           (log 1)
         have q514 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q16 _ q513
         have q515 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q14 _ q514
         have q516 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 561465905419548464714568102262417548902399999999999999999999999999999999999999999999999999999999998418965094387791189764076510467791538131828736
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q515
         let q517 := q440 + q10
         have q518 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q517 _ q516
         have q519 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q457 _ q518
         have q520 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 561465905419548464714568102262417548902399999999999999999999999999999999999999999999999999999999998418965094387791189764076510467791538131828736 25309521886845561035478876551560056031674368
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
         have q521 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q520
         have q522 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q521
         have q523 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q517 _ q522
         have q524 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q457 _ q523
         let q525 := q517 + (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 561465905419548464714568102262417548902399999999999999999999999999999999999999999999999999999999998444274616274636750799555387019351594163503104
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q17)
         have q526 := OAI.NumberTheory.HeckeWeil.Money.payScale 12654760943422780517739438275780028015837184 2 (q517 + (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 561465905419548464714568102262417548902399999999999999999999999999999999999999999999999999999999998418965094387791189764076510467791538131828736
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q17) + q457) (q525 + q457) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q524
         have q527 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q34 _ q138
         have q528 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ q527
         have q529 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q525 _ q528
         have q530 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q526 q529
         have q531 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
         have q532 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q531 2
         have q545 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 (ParamV.P u)
         have q546 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 148723 1) _ q545
         let q547 := OAI.NumberTheory.HeckeWeil.Money.scale 141792 q5
         let q548 := OAI.NumberTheory.HeckeWeil.Money.scale 14179200 q8
         let q549 := q547 + (q548 + OAI.NumberTheory.HeckeWeil.Money.scale 594892 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
         have q550 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q549 _ q546
         let q551 := OAI.NumberTheory.HeckeWeil.Money.scale 14179200 q13
         let q552 := q551 + (OAI.NumberTheory.HeckeWeil.Money.scale 17724 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 17724 q15)
         let q553 := OAI.NumberTheory.HeckeWeil.Money.scale 141792 q20
         let q554 := OAI.NumberTheory.HeckeWeil.Money.scale 14179200 q25
         let q555 := q554 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0))
         let q556 := q553 + q555
         let q557 := q552 + q556
         have q558 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q557 _ q550
         have q559 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 17724 17724 q15
         have q560 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 17724 (log 1)) _ q559
         have q561 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q551 _ q560
         have q562 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q556 _ q561
         let q563 := OAI.NumberTheory.HeckeWeil.Money.scale 148723 1 + q42
         let q564 := q563 + q549
         have q565 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q564 _ q562
         have q567 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 14179200 q8
         have q568 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 594892 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q567
         have q569 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q547 _ q568
         have q570 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q563 _ q569
         let q571 := OAI.NumberTheory.HeckeWeil.Money.scale 17724 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 35448 q15
         let q572 := q551 + q571
         let q573 := q572 + q556
         have q574 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q573 _ q570
         let q575 := q563 + (q547 + (q54 + OAI.NumberTheory.HeckeWeil.Money.scale 594892 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
         have q576 := OAI.NumberTheory.HeckeWeil.Money.payScale 141792 100 (q575 + q573) (q564 + q573) q8 q574
         have q577 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q572 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 141792 q553 _ q555 q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 141792 141792 q20))
         have q578 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q575 _ q577
         let q580 := OAI.NumberTheory.HeckeWeil.Money.scale 283584 q20
         have q581 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q580 + q555) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ q571 q551 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ _ _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 _)))
         have q582 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q575 _ q581
         let q587 := q551 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 35448 q15)
         have q588 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q587 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ q555 q580 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ q554 _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 _)))
         have q589 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q575 _ q588
         have q590 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 594892 159516 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
         have q591 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q54 _ q590
         have q592 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q547 _ q591
         have q593 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q563 _ q592
         let q594 := q554 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0))
         let q595 := q580 + q594
         let q596 := q587 + q595
         have q597 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q596 _ q593
         let q598 := q547 + (q54 + OAI.NumberTheory.HeckeWeil.Money.scale 754408 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
         let q599 := q563 + q598
         have q600 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 9 (q575 + q596) (q599 + q596) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q597
         have q601 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q595 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ q571 q551 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ _ _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 _)))
         have q602 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q599 _ q601
         have q603 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q600 q602
         have q605 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q599 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14179200 _ q572 q595 q13 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14179200 q129 q551 q571 q13
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 14179200 q13)))
         let q606 := q129 + q571
         have q607 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q606 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 14179200 q594 _ q580 q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 14179200 q554 _ _ q25
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 14179200 14179200 q25)))
         have q608 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q599 _ q607
         let q610 := q606 + (q580 + (OAI.NumberTheory.HeckeWeil.Money.scale 28358400 q25 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0))))
         have q611 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q610 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ q563 q598 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ q42 _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 141792 6931 _)))
         let q612 := OAI.NumberTheory.HeckeWeil.Money.scale 141792 1 + q42
         let q613 := q612 + q598 + q610
         have q614 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q613 (q599 + q610) 1 q611
         have q615 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 754408 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
         have q616 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q54 _ q615
         have q617 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q547 _ q616
         have q618 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q612 _ q617
         have q619 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q610 _ q618
         have q620 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q613 (q612 + (q547 + (q54 + OAI.NumberTheory.HeckeWeil.Money.scale 764408 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) + q610) (log
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q619
         have q625 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 764408 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q567
         have q626 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q547 _ q625
         have q627 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q612 _ q626
         have q628 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q606 + q595) _ q627
         let q630 := q548 + OAI.NumberTheory.HeckeWeil.Money.scale 764408 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
         have q631 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q612 + (q547 + q630)) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 141792 _ q595 q606 q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 141792 q553 q580 q594 q20
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 141792 141792 q20)))
         let q632 := q553 + q594
         have q633 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q606 + q632) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 141792 _ _ q612 q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 141792 q547 _ q630 q5
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 141792 141792 q5)))
         have q635 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 14179200 q13
         have q636 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q571 _ q635
         have q637 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q632 _ q636
         let q638 := OAI.NumberTheory.HeckeWeil.Money.scale 283584 q5
         let q639 := q612 + (q638 + q630)
         have q640 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q639 _ q637
         have q644 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 17724 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0))
         have q645 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q554 _ q644
         have q646 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q553 _ q645
         have q647 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q552 _ q646
         have q648 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q639 _ q647
         have q650 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 141792 141792 q5
         let q651 := q548 + OAI.NumberTheory.HeckeWeil.Money.scale 1189784 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
         have q652 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q651 _ q650
         have q653 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q42) _ q652
         have q654 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q557 _ q653
         have q655 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 141792 1
         have q656 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q42 _ q655
         let q657 := q638 + q651
         have q658 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q657 _ q656
         have q659 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q557 _ q658
         have q660 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q654 q659
         have q661 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 764408 425376 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
         have q662 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q548 _ q661
         have q663 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q638 _ q662
         have q664 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q612 _ q663
         have q665 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q557 _ q664
         let q666 := q639 + q557
         have q667 := OAI.NumberTheory.HeckeWeil.Money.payScale 141792 3 q666 (q612 + q657 + q557) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q665
         have q668 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q667
         have q669 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q660 q668
         let q670 := q547 + q651
         have q671 := OAI.NumberTheory.HeckeWeil.Money.payScale 17724 8 (OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + q42 + q670 + q557) q666 q427 q669
         let q673 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 17724 (ParamV.P u)
         have q674 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q673 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 594892 _ q651 q547 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 594892 _ _ q548 _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 594892 594892 _)))
         have q675 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q557 _ q674
         have q676 := OAI.NumberTheory.HeckeWeil.Money.payScale 148723 4 (q673 + q549 + q557) (q673 + q670 + q557) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q675
         have q677 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q557 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 148723 q673 _ q549 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 148723 _ _ _ _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 148723 _)))
         have q685 := fun (q533 : q15 = ParamV.P u) (q534 : q20 = q278) (q535 : log 1 = 0) (q536 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0) = OAI.NumberTheory.HeckeWeil.Money.scale 9 (log
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) (q537 : q25 = q13) (q538 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q539 : q25 ≤ q8) (q540 : q20 ≤ q5) (q541 : 0 < q13) (q542 : q15 < log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 511 0))
           (q543 : OAI.NumberTheory.HeckeWeil.Money.scale 8 q427 ≤ ParamV.P u) => have q566 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q558 q565 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q533) :);
           have q579 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q576 q578 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q534) :); have q583 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q535 :);
           have q584 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q582 (@OAI.NumberTheory.HeckeWeil.Money.payZero 17724 _) q583 :); have q585 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q579 q584 :);
           have q586 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q566 q585 :); have q604 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q589 q603 (@OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q536) :);
           have q609 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q605 q608 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q537) :); have q621 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q614 q620 q538 :);
           have q622 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q609 q621 :); have q623 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q604 q622 :); have q624 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q586 q623 :);
           have q629 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 14179200 _ q610 _ q25 q607) q628 q539 :);
           have q634 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q631 q633 q540 :); have q641 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 14179200 _) q640 q541 :);
           have q642 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q634 q641 :); have q643 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q629 q642 :); have q649 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
           (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 _ _ q639 q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 q552 q572 q632 q15 q561)) q648 q542 :); have q672 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q671
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ q557 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 17724 _ _ q670 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 17724 q42 _ _ _ q545))) q543 :); have q683 := (fun
           (q544 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) => have q678 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q676 q677 q544 :);
           have q679 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q672 q678 :); have q680 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q649 q679 :); have q681 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q643 q680 :);
           have q682 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q624 q681 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q682 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q683 :)
         have q686 := OAI.NumberTheory.HeckeWeil.Money.LogConst.splitLog 511 1 9 0 rfl
         have q690 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 280732952709774232357284051131208774451199999999999999999999999999999999999999999999999999999999999260101590967586716952996008337015881129263104 280732952709774232357284051131208774451199999999999999999999999999999999999999999999999999999999999184173025307050033846559378682335713034240000
           (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
         have q691 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 12654760943422780517739438275780028015837184
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q690
         have q692 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q17 _ q691
         have q693 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q517 _ q692
         have q694 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q36 _ q693
         let q695 := q517 + q18 + q36
         have q696 := OAI.NumberTheory.HeckeWeil.Money.payScale 28073295270977423235728405113120877445119999999999999999999999999999999999999999999999999999999999918417302530705003384655937868233571303424 10000 q695 (q525 + q36) (log
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q694
         have q697 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q18 _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 194604082818415497870069304244153922449571839999999999999999999999999999999999999999999999999999999434468741142847083462434961302595116275335168 q440 _ q10 _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeft 194604082818415497870069304244153922449571839999999999999999999999999999999999999999999999999999999434468741142847083462434961302595116275335168 _ _ q439 _
           (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 194604082818415497870069304244153922449571839999999999999999999999999999999999999999999999999999999434468741142847083462434961302595116275335168 _)))
         have q698 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q36 _ q697
         have q699 := OAI.NumberTheory.HeckeWeil.Money.payScale 28073295270977423235728405113120877445119999999999999999999999999999999999999999999999999999999999918417302530705003384655937868233571303424 6932 q695
           (OAI.NumberTheory.HeckeWeil.Money.scale 194604082818415497870069304244153922449571839999999999999999999999999999999999999999999999999999999434468741142847083462434961302595116275335168 1 + q439 + q10 + q18 + q36) 1 q698
         have q700 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q696 q699 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
         have q706 := fun (q1 : ¬512 ≤ ⌈q2⌉₊) => have q399 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q398 q1 :); have q400 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q399 :);
           have q401 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q393 q396 q400 :); have q402 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q2) _ _ _ q378 (exp_pos
           (ParamV.P u)) q401 :); have q403 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q370 q377 q402 :); have q437 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q403 q436 :);
           have q687 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q685 (log_exp (ParamV.P u)) q60 log_one q686 q135 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower q211 q226 q179 q402 q435 :);
           have q688 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
           (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q532 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q687 :); have q689 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q519 q530 q688 :);
           have q701 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q689 q700 :); have q702 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q512 q701 :); have q703 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q437 q702 :);
           have q704 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q366 q703 :); have q705 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q196 q704 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q705 :)
         exact Classical.byContradiction q706))
  refine ⟨⟨p, hp⟩, show u.P ≤ log p from ?_, show log p ≤ _ from ?_⟩
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := log (Nat.cast p)
     have q3 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (log_exp (ParamV.P u))
     have q4 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (ParamV.P u)
     let q5 := rexp (ParamV.P u)
     let q6 := log q5
     have q7 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q6) _ q4
     have q8 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6)
     have q9 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (ParamV.P u)) _ q8
     have q10 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q7 q9 q3
     have q11 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q6) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q2)
     have q12 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (ParamV.P u)) _ q11
     have q13 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q2 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q6) _ q4
     have q15 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (Nat.cast p)
     let q19 : ℝ := max (-Int.cast ⌊-q5⌋) 0
     let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 1 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast p)
     let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q5
     let q24 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q19
     let q25 := q23 + (q24 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q26 := q22 + q25
     let q27 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast p)
     have q28 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6931 q26 (q27 + q25) 1 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6931 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 6931 _)))
     have q29 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q30 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q24 _ q29
     have q31 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ q30
     have q32 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q22 _ q31
     have q33 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q26 (q22 + (q23 + (q24 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q32
     have q35 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q26 (OAI.NumberTheory.HeckeWeil.Money.scale 6933 1 + OAI.NumberTheory.HeckeWeil.Money.scale 1 (Nat.cast p) + q25) 1
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q22 _ q25 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 6932 _)))
     have q38 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q19)
     have q39 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q23 _ q38
     have q40 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q27 _ q39
     have q41 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q40 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q27 _ q25 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6932 1 _)))
     have q43 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (Nat.cast p)
     have q44 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) _ q43
     let q45 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q19 + OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q46 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q23 + q45) _ q44
     have q47 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q5)
     have q48 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 (q23 + q45) (OAI.NumberTheory.HeckeWeil.Money.scale 2 q5 + q45) q27 q5 q47
     have q55 := fun (q16 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q17 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q18 : q19 + 1 ≤ Nat.cast p) (q20 : q5 ≤ q19) => have q34 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q28 q33 q16 :);
       have q36 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q33 q35 q17 :); have q37 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q34 q36 :); have q42 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q41
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q27 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _))) q18 :); have q53 := (fun (q21 : Nat.cast p < q5) =>
       have q49 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q46 q48 q21 :); have q50 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q49 (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q5 q19 q48 q40 q20) :);
       have q51 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q42 q50 :); have q52 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q37 q51 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q52 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q53 :)
     have q56 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast p)
     have q57 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_lt _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q19 (@OAI.NumberTheory.HeckeWeil.Money.Translate.nceil q5)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.zceil q5) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _))) q56
     have q58 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q57 hlo
     have q59 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_gap _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q19 (@OAI.NumberTheory.HeckeWeil.Money.Translate.nceil q5)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.zceil q5) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _))) q56 q58
     have q60 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q5) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q19 (@OAI.NumberTheory.HeckeWeil.Money.Translate.nceil q5)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.zceil q5) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)))
     have q61 := @Nat.le_ceil ℝ semiring linearOrder FloorRing.toFloorSemiring q5
     have q62 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q60 q61
     have q63 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q55 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper q59 q62
     have q64 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q5) _ _ _ q15 (exp_pos (ParamV.P u)) q63
     have q65 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q2) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q6)
     have q66 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (ParamV.P u)) _ q65
     have q67 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q6) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q2)
     have q68 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (ParamV.P u)) _ q67
     have q69 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q66 q68 q64
     have q72 := fun (q1 : ¬ParamV.P u ≤ q2) => have q14 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q12 q13 (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1) :);
       have q70 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q14 q69 :); have q71 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q10 q70 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q71 :)
     exact Classical.byContradiction q72)
  · (set_option backward.isDefEq.respectTransparency false in
     let q2 := log (Nat.cast p)
     have q3 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 0)
     have q4 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 (ParamV.P u)
     let q5 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * ParamV.P u
     let q6 := OAI.NumberTheory.HeckeWeil.Money.scale 708921597751955132215363765482850440533333333333333333333333333333333333333333333333333333333333327310562293744003155673911698195990502703104 q5
     let q7 := log (ParamV.P u)
     let q8 := OAI.NumberTheory.HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q7
     let q9 := q6 + q8
     have q10 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q9 _ q4
     let q11 := OAI.NumberTheory.HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q2
     let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 1965697806246621190606760648930847701510826666666666666666666666666666666666666666666666666666666654675910048562277403965426708188495687450624 1 + q11
     have q13 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q12 _ q10
     let q14 : ℝ := Nat.cast (Param.r u.base)
     let q15 := log q14
     let q16 := OAI.NumberTheory.HeckeWeil.Money.scale 141784319550391026443072753096570088106666666666666666666666666666666666666666666666666666666666665462112458748800631134782339639198100540604700 q15
     let q17 : ℝ := Nat.cast u.base.t
     let q18 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q17
     let q19 := OAI.NumberTheory.HeckeWeil.Money.scale 141784319550391026443072753096570088106666666666666666666666666666666666666666666666666666666666665462112458748800631134782339639198100540604700 q18
     let q20 := log q5
     let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q20
     let q22 := q19 + (OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416 (log 1) + q21)
     let q23 := q16 + (OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999970985483702119260974331900722722851681992704
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q22
     have q24 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q13
     let q25 := log q2
     let q26 := OAI.NumberTheory.HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q25
     let q27 := rexp (ParamV.P u)
     let q28 := log q27
     let q29 := -q27
     let q30 : ℝ := Int.cast ⌊q29⌋
     let q31 := -q30
     let q32 := max q31 0
     let q33 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q32
     let q34 := log q33
     let q35 := OAI.NumberTheory.HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q34
     let q36 := OAI.NumberTheory.HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q28 + q35
     let q37 := q26 + q36
     let q38 := log q32
     let q39 := OAI.NumberTheory.HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q38
     let q40 := q14 ^ 100
     let q41 := log q40
     let q42 := OAI.NumberTheory.HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406047 q41
     let q43 := OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416 (log q7)
     let q44 := q42 + q43
     let q45 := q39 + q44
     let q46 := q37 + q45
     let q47 := OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416 (log q15)
     let q48 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q17)
     let q49 := OAI.NumberTheory.HeckeWeil.Money.scale 141784319550391026443072753096570088106666666666666666666666666666666666666666666666666666666666665462112458748800631134782339639198100540604700 q48
     let q50 := q47 + (q49 + OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
     let q51 := log q18
     let q52 := OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416 q51
     let q53 := OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416 (log q17)
     let q54 := q53 + OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     let q55 := q52 + q54
     let q56 := q50 + q55
     let q57 := q46 + q56
     have q58 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q57 _ q24
     let q59 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (ParamV.P u)
     let q60 := q12 + (q59 + q9) + q23 + q57
     let q61 := OAI.NumberTheory.HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 (ParamV.P u)
     let q62 := q12 + (q61 + q9)
     let q63 := q62 + q23
     have q64 := OAI.NumberTheory.HeckeWeil.Money.payScale 708921597751955132215363765482850440533333333333333333333333333333333333333333333333333333333333327310562293744003155673911698195990502703104 2 q60 (q63 + q57) (ParamV.P u) q58
     have q65 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q12 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 708921597751955132215363765482850440533333333333333333333333333333333333333333333333333333333333327310562293744003155673911698195990502703104 q9 _ q59 q5
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 708921597751955132215363765482850440533333333333333333333333333333333333333333333333333333333333327310562293744003155673911698195990502703104 q6 _ q8 q5
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 708921597751955132215363765482850440533333333333333333333333333333333333333333333333333333333333327310562293744003155673911698195990502703104 708921597751955132215363765482850440533333333333333333333333333333333333333333333333333333333333327310562293744003155673911698195990502703104 q5)))
     have q66 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q23 _ q65
     have q67 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q57 _ q66
     let q68 := OAI.NumberTheory.HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q5
     let q69 := q68 + q8
     let q70 := q12 + (q59 + q69) + q23
     have q71 := OAI.NumberTheory.HeckeWeil.Money.payScale 708921597751955132215363765482850440533333333333333333333333333333333333333333333333333333333333327310562293744003155673911698195990502703104 1 q60 (q70 + q57) q5 q67
     have q72 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 1 0 (ParamV.P u)
     have q73 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q64 q71 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q72)
     have q74 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 _ q36 q26 q28
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 _ _ q35 q28
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q28)))
     have q75 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q56 _ q74
     have q76 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q70 _ q75
     let q77 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q28
     let q78 := q77 + q35
     let q79 := q26 + q78
     let q80 := q79 + q45 + q56
     have q81 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q80 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 _ _ q23 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 _ _ q12 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q59 q61 q69 _ q4)))
     have q82 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ (log_exp (ParamV.P u))
     have q83 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q76 q81 q82
     have q84 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 141784319550391026443072753096570088106666666666666666666666666666666666666666666666666666666666665462112458748800631134782339639198100540604700 q15
     have q85 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999970985483702119260974331900722722851681992704
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q84
     have q86 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ q85
     let q87 := q61 + q69
     let q88 := q12 + q87
     have q89 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q88 _ q86
     have q90 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q80 _ q89
     let q91 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q15
     let q92 := q91 + (OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999970985483702119260974331900722722851681992704
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q93 := q92 + q22
     let q94 := q88 + q93
     have q95 := OAI.NumberTheory.HeckeWeil.Money.payScale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406047 100 (q94 + q80)
       (q88 + q23 + q80) q15 q90
     have q96 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q79 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406047 q44 _ q39 q41
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406047 q42 _ q43 q41
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406047 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406047 q41)))
     have q97 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q56 _ q96
     have q98 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q94 _ q97
     have q99 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q14 100
     have q100 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q95 q98 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q99)
     have q101 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q83 q100
     have q102 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q73 q101
     have q103 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q93 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 547854610742710926176033117965146820444160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ q12 q87 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 547854610742710926176033117965146820444160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _ _ q11 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654675910048562277403965426708188495687450624 547854610742710926176033117965146820444160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 _)))
     let q104 := OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812094 q41 + q43
     let q105 := q39 + q104
     let q106 := q79 + q105
     let q107 := q106 + q56
     have q108 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q107 _ q103
     let q109 := OAI.NumberTheory.HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654675910048562277403965426708188495687450624 1 + q11
     let q110 := q109 + q87
     let q111 := q110 + q93
     let q112 := q111 + q107
     have q113 := OAI.NumberTheory.HeckeWeil.Money.payScale 54785461074271092617603311796514682044416 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 q112 (q94 + q107) 1 q108
     have q114 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 54785461074271092617603311796514682044416 54785461074271092617603311796514682044416
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)
     have q115 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999970985483702119260974331900722722851681992704 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q114
     have q116 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q91 _ q115
     have q117 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ q116
     have q118 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q110 _ q117
     have q119 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q107 _ q118
     have q120 := OAI.NumberTheory.HeckeWeil.Money.payScale 54785461074271092617603311796514682044416 1 q112 (q110 + (q91 + (OAI.NumberTheory.HeckeWeil.Money.scale 109570922148542185235206623593029364088832
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999970985483702119260974331900722722851681992704
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q22) + q107) (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) q119
     have q121 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q113 q120 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _
       (@OAI.NumberTheory.HeckeWeil.Money.DB.qVal 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))
     have q122 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q50 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 54785461074271092617603311796514682044416 q54 _ q52 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 54785461074271092617603311796514682044416 _ _ q53 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 54785461074271092617603311796514682044416 54785461074271092617603311796514682044416 _)))
     have q123 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q106 _ q122
     have q124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q111 _ q123
     have q125 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q119 q124 (@OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ (@log_exp _))
     have q126 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 54785461074271092617603311796514682044416 54785461074271092617603311796514682044416 (log 1)
     have q127 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q21 _ q126
     have q128 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q19 _ q127
     have q129 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q92 _ q128
     have q130 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q110 _ q129
     let q131 := q52 + (q53 + OAI.NumberTheory.HeckeWeil.Money.scale 109570922148542185235206623593029364088832 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0))))
     let q132 := q106 + (q50 + q131)
     have q133 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q130
     have q134 := OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ log_one
     have q135 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 54785461074271092617603311796514682044416 _) q133 q134
     have q136 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q125 q135
     have q137 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q121 q136
     have q138 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q102 q137
     have q139 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 141784319550391026443072753096570088106666666666666666666666666666666666666666666666666666666666665462112458748800631134782339639198100540604700 q18
     let q140 := OAI.NumberTheory.HeckeWeil.Money.scale 109570922148542185235206623593029364088832 (log 1) + q21
     have q141 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q140 _ q139
     have q142 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q92 _ q141
     have q143 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q110 _ q142
     have q144 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q132 _ q143
     have q145 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 141784319550391026443072753096570088106666666666666666666666666666666666666666666666666666666666665462112458748800631134782339639198100540604700 141784319550391026443072753096570088106666666666666666666666666666666666666666666666666666666666665462112458748800631134782339639198100540604700 q48
     have q146 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))) _ q145
     have q147 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q47 _ q146
     have q148 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q131 _ q147
     have q149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q106 _ q148
     let q150 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q18
     let q151 := q150 + q140
     let q152 := q110 + (q92 + q151)
     have q153 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q152 _ q149
     have q154 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q17 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q155 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
     have q156 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q154 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q155)
     have q157 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q144 q153 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q156)
     have q158 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q105 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 _ q78 q26 q34
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 _ q35 q77 q34
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q34)))
     let q159 := OAI.NumberTheory.HeckeWeil.Money.scale 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333330924224917497601262269564679278396201081209400 q48
     let q160 := q47 + (q159 + OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
     let q161 := q160 + q131
     have q162 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q161 _ q158
     have q163 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q152 _ q162
     have q164 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999970985483702119260974331900722722851681992704 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q165 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q164
     have q166 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q91 _ q165
     have q167 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q151 _ q166
     have q168 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q110 _ q167
     let q169 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q34
     let q170 := q26 + (q77 + q169)
     have q171 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q170 + q105 + q161) _ q168
     have q172 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q161 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q105 _ q170 q38
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q39 _ q104 q38
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q38)))
     let q173 := q91 + (OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 5671372782015641057722910123862803524266666666666666666666666666666666666666666666666666666666666625606608289607267285679724119114832687398912
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q151
     have q174 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q110 + q173) _ q172
     have q175 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q171 q174
     have q176 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast p)
     have q177 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_lt _ _ _ _ OAI.NumberTheory.HeckeWeil.Money.Translate.nzero q176
     have q178 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q177 (Nat.Prime.pos hp)
     have q179 := OAI.NumberTheory.HeckeWeil.Money.Translate.nmul 2 ⌈q27⌉₊
     have q180 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
     have q181 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q180 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q32 (@OAI.NumberTheory.HeckeWeil.Money.Translate.nceil q27)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ q31 _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.zceil q27) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)))
     have q182 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q179 q181
     have q183 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q176 q182
     have q184 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q183 hhi
     have q185 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q178 q184
     have q186 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q185
     have q187 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q186
     have q188 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q163 q175 q187
     have q189 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q109 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 _ q69 q61 q7
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 _ q8 q68 q7
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q7)))
     have q190 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q173 _ q189
     let q191 := OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 q38
     let q192 := q191 + q104
     let q193 := q170 + q192
     let q194 := q193 + q161
     have q195 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q194 _ q190
     have q196 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 _ q173 _ _ q167)) q195
     have q197 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q92 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q140 _ q150 q20
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q21 _ _ q20
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q20)))
     let q198 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q7
     let q199 := q109 + (q61 + (q68 + q198))
     have q200 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q199 _ q197
     have q201 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q194 _ q200
     have q202 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 (ParamV.P u)
     have q203 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q17 q155
     have q204 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q14
     have q205 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
     have q206 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q205 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q17 q17 q180 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q17)))
     have q207 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ q204 q206
     have q208 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q207 (Param.r_eq u.base)
     have q209 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q203 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q208)
     have q210 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q209
     have q211 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
     have q212 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q14 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q211 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q40
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q14 q14 _ _ q204 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q14 99))
     have q213 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
     have q214 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q212 q213
     have q215 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q214 (@And.left _ _ (@ParamV.P_bounds u))
     have q216 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q210 q215
     have q217 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q202 q216
     have q218 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q217
     have q219 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q196 q201 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q218)
     have q220 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q188 q219
     have q221 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q157 q220
     have q222 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 54785461074271092617603311796514682044416 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     have q223 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q159 _ q222
     have q224 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q47 _ q223
     let q225 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q17) + OAI.NumberTheory.HeckeWeil.Money.scale 109570922148542185235206623593029364088832 (log (rexp
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)))
     have q226 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q52 + q225) _ q224
     have q227 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q193 _ q226
     let q228 := q150 + (OAI.NumberTheory.HeckeWeil.Money.scale 109570922148542185235206623593029364088832
       (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 q20)
     let q229 := q92 + q228
     let q230 := q199 + q229
     have q231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q230 _ q227
     have q232 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q160 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 54785461074271092617603311796514682044416 q225 _ q52 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 54785461074271092617603311796514682044416 _ q53 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 54785461074271092617603311796514682044416 _)))
     have q233 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q193 _ q232
     have q234 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q230 _ q233
     have q235 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q231 q234
     let q236 := q47 + (q159 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))))
     have q237 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q236 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 54785461074271092617603311796514682044416 q52 _ q225 q51
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 54785461074271092617603311796514682044416 54785461074271092617603311796514682044416 q51))
     have q238 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q193 _ q237
     have q239 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q230 _ q238
     have q249 := fun (q240 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q241 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q243 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q240 :); have q244 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _)))
       (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q241 :); have q247 := (fun (q242 : log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q245 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q244 (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _)) (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q242) :);
       have q246 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q243 q245 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q246 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q247 :)
     have q250 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q249 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q251 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
     have q252 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
     have q253 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
     have q254 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
     have q255 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q254 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
     have q256 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q252 q255
     have q257 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q256 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
     have q258 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q251 q257
     have q259 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q258
     have q260 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q17
     have q261 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q259 q260
     have q262 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q261 (Param.t_big u.base)
     have q263 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q262
     have q264 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q250 q263
     have q265 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q264
     have q266 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q235 q239 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q265)
     have q267 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q109 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 708921597751955132215363765482850440533333333333333333333333333333333333333333333333333333333333327310562293744003155673911698195990502703104 _ _ q61 q5
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 708921597751955132215363765482850440533333333333333333333333333333333333333333333333333333333333327310562293744003155673911698195990502703104 q6 q68 q198 q5
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 708921597751955132215363765482850440533333333333333333333333333333333333333333333333333333333333327310562293744003155673911698195990502703104 708921597751955132215363765482850440533333333333333333333333333333333333333333333333333333333333327310562293744003155673911698195990502703104 q5)))
     have q268 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q229 _ q267
     let q269 := OAI.NumberTheory.HeckeWeil.Money.scale 109570922148542185235206623593029364088832 q51
     let q270 := q193 + (q236 + (q269 + q225))
     have q271 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q270 _ q268
     have q272 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 708921597751955132215363765482850440533333333333333333333333333333333333333333333333333333333333327310562293744003155673911698195990502703104 q2
     have q273 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654675910048562277403965426708188495687450624 1) _ q272
     let q274 := q61 + (q6 + q198)
     have q275 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q274 _ q273
     have q276 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q229 _ q275
     have q277 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q270 _ q276
     have q280 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654949837353933632867053443267171069097672704 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333316035646348185628107278457455551782584320000
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q281 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q280
     have q282 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q91 _ q281
     have q283 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q228 _ q282
     let q284 := OAI.NumberTheory.HeckeWeil.Money.scale 2126764793255865396646091296448551321599999999999999999999999999999999999999999999999999999999999981931686881232009467021735094587971508109312 q2
     let q285 := OAI.NumberTheory.HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654675910048562277403965426708188495687450624 1 + q284 + q274
     have q286 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q285 _ q283
     have q287 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q270 _ q286
     let q288 := q91 + (OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654949837353933632867053443267171069097672704
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q228
     let q289 := q285 + q288 + q270
     have q290 := OAI.NumberTheory.HeckeWeil.Money.payScale 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333331603564634818562810727845745555178258432 10000 q289 (q285 + q229 + q270) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q287
     have q291 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654675910048562277403965426708188495687450624 1965697806246621190606760648930847701510826666666666666666666666666666666666666666666666666666666654675910048562277403965426708188495687450624 1
     have q292 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q284 _ q291
     have q293 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q274 _ q292
     have q294 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q288 _ q293
     have q295 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q270 _ q294
     let q296 := OAI.NumberTheory.HeckeWeil.Money.scale 3383541001750531455037488179896548582577493333333333333333333333333333333333333333333333333333333309351820097124554807930853416376991374901248 1 + q284 + q274 + q288
     have q297 := OAI.NumberTheory.HeckeWeil.Money.payScale 283568639100782052886145506193140176213333333333333333333333333333333333333333333333333333333333331603564634818562810727845745555178258432 6932 q289 (q296 + q270) 1 q295
     have q298 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q290 q297 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
     have q303 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q236 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 54785461074271092617603311796514682044416 _ q225 q269 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 54785461074271092617603311796514682044416 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 54785461074271092617603311796514682044416 54785461074271092617603311796514682044416 _)))
     have q304 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q193 _ q303
     have q305 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q296 _ q304
     have q306 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q236 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 54785461074271092617603311796514682044416 _ q54 q269 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 54785461074271092617603311796514682044416 _ q53 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 54785461074271092617603311796514682044416 _)))
     have q307 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q193 _ q306
     have q308 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q296 _ q307
     have q309 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q305 q308 (@OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ q17 (@exp_pos _) q262)
     have q310 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 708921597751955132215363765482850440533333333333333333333333333333333333333333333333333333333333327310562293744003155673911698195990502703104 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q2
     have q311 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 3383541001750531455037488179896548582577493333333333333333333333333333333333333333333333333333333309351820097124554807930853416376991374901248 1) _ q310
     have q312 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q274 _ q311
     have q313 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q288 _ q312
     let q314 := q269 + q54
     let q315 := q236 + q314
     have q316 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q193 + q315) _ q313
     have q317 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q192 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 _ q78 q26 q34
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q169 q35 q77 q34
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q34)))
     have q318 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q315 _ q317
     let q319 := OAI.NumberTheory.HeckeWeil.Money.scale 708921597751955132215363765482850440533333333333333333333333333333333333333333333333333333333333327310562293744003155673911698195990502703104 q2
     let q320 := OAI.NumberTheory.HeckeWeil.Money.scale 3383541001750531455037488179896548582577493333333333333333333333333333333333333333333333333333333309351820097124554807930853416376991374901248 1 + q319
     let q321 := q320 + q274
     let q322 := q321 + q288
     have q323 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q322 _ q318
     have q324 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q178 q184
     have q325 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q316 q323 q324
     let q326 := q79 + q192
     have q327 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q326 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 141784319550391026443072753096570088106666666666666666666666666666666666666666666666666666666666665462112458748800631134782339639198100540604700 _ q236 q314 q48
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 141784319550391026443072753096570088106666666666666666666666666666666666666666666666666666666666665462112458748800631134782339639198100540604700 _ _ q47 q48
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 141784319550391026443072753096570088106666666666666666666666666666666666666666666666666666666666665462112458748800631134782339639198100540604700 q49 q159 _ q48 q145)))
     have q328 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q322 _ q327
     let q329 := q49 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q330 := q47 + q329
     let q331 := q330 + q314
     have q332 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q326 + q331) _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 141784319550391026443072753096570088106666666666666666666666666666666666666666666666666666666666665462112458748800631134782339639198100540604700 q288 _ q321 q15
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 141784319550391026443072753096570088106666666666666666666666666666666666666666666666666666666666665462112458748800631134782339639198100540604700 _ _ q228 q15
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 141784319550391026443072753096570088106666666666666666666666666666666666666666666666666666666666665462112458748800631134782339639198100540604700 q91 q16 _ q15 q84)))
     have q333 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q203 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q208)
     have q334 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q328 q332 q333
     have q335 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q325 q334
     have q336 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q309 q335
     have q337 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q191 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406047 q42 _ q43 q41
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406047 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406047 q41))
     have q338 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q79 _ q337
     have q339 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q331 _ q338
     let q340 := q16 + (OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654949837353933632867053443267171069097672704
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q341 := q340 + q228
     have q342 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q321 + q341) _ q339
     have q343 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q320 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406047 _ _ q61 q7
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406047 q198 _ q6 q7
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406047 q7)))
     have q344 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q341 _ q343
     let q345 := q191 + q44
     let q346 := q79 + q345 + q331
     have q347 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q346 _ q344
     have q348 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q210 q215
     have q349 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q342 q347 q348
     have q350 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q340 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q140 _ q150 q20
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q21 _ _ q20
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q20)))
     let q351 := q61 + (q6 + OAI.NumberTheory.HeckeWeil.Money.scale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406047 q7)
     let q352 := q320 + q351
     have q353 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q352 _ q350
     have q354 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q346 _ q353
     have q355 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q331 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q79 _ q345 q25
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q26 _ q78 q25
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q25)))
     let q356 := q352 + (q340 + q151)
     have q357 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q356 _ q355
     let q360 := OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309242249174976012622695646792783962010812416 q25
     let q361 := q360 + q78
     let q362 := q361 + q345
     let q363 := q362 + q331
     have q364 := OAI.NumberTheory.HeckeWeil.Money.payZero 141784319550391026443072753096570088106666666666666666666666666666666666666666666666666666666666665462112458748800631134782339639198100540604700 (q356 + q363)
     have q365 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q363 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 141784319550391026443072753096570088106666666666666666666666666666666666666666666666666666666666665462112458748800631134782339639198100540604700 _ _ q352 q18
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 141784319550391026443072753096570088106666666666666666666666666666666666666666666666666666666666665462112458748800631134782339639198100540604700 q151 _ q340 q18 q141))
     have q366 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q364 q365 q264
     have q370 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 54785461074271092617603311796514682044416 54785461074271092617603311796514682044416 q51
     have q371 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q54 _ q370
     have q372 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q330 _ q371
     have q373 := OAI.NumberTheory.HeckeWeil.Money.payRight 54785461074271092617603311796514682044416 (q330 + q55) q331 q362 q51 q372
     let q374 := q19 + q140
     let q375 := q352 + (q340 + q374)
     have q376 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q375 _ q373
     have q377 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q362 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 54785461074271092617603311796514682044416 q330 _ q55 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 54785461074271092617603311796514682044416 q47 _ q329 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 54785461074271092617603311796514682044416 54785461074271092617603311796514682044416 _)))
     have q378 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q375 _ q377
     have q379 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q18
     have q380 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q15
     have q384 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q48) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q18)
     have q385 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q15) _ q384
     have q386 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q15) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q150 q48 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q48))
     have q392 := fun (q381 : q48 = q18) (q382 : q48 ≤ q15) => have q387 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q385 q386 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q381) :); have q390 := (fun (q383 : q15 < q18) =>
       have q388 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q48 q15 q386 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q15
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q15)) q382) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q15 q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q15
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q15)) q385 q383) :); have q389 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q387 q388 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q389 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q390 :)
     have q393 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q392 q156 q333
     have q394 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q379 _ _ _ q380 q264 q393
     have q395 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q376 q378 q394
     have q396 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q38
     have q397 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q44 _ q396
     have q398 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q361 _ q397
     let q399 := OAI.NumberTheory.HeckeWeil.Money.scale 109570922148542185235206623593029364088832 (log q15)
     let q400 := q399 + q329 + q55
     have q401 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q400 _ q398
     have q402 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q375 _ q401
     have q403 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654949837353933632867053443267171069097672704 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q404 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q403
     have q405 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ q404
     have q406 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q374 _ q405
     have q407 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q352 _ q406
     let q408 := q361 + q45 + q400
     have q409 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q408 _ q407
     let q410 := q352 + (q16 + (OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309570961941421639178401266663563050103078912
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q374)
     have q411 := OAI.NumberTheory.HeckeWeil.Money.payScale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 1 (q375 + q408) (q410 + q408) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q409
     have q412 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q360 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q77 _ q35 q28
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q28))
     have q413 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ q412
     have q414 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q400 _ q413
     have q415 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q410 _ q414
     have q416 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q411 q415
     have q417 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q32
     have q418 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right q27
     have q419 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q418 1
     have q422 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q32
     have q427 := fun (q420 : 0 < q33) => have q425 := (fun (q421 : q32 ≤ 0) => have q423 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q422 q421 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q423 q420 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q425 :)
     have q428 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q427 q185
     let q430 := q27 + 1
     have q434 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q27)
     let q435 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q32 + OAI.NumberTheory.HeckeWeil.Money.scale 0 q430
     have q436 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q435 _ q434
     let q437 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q27
     have q438 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q437 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 1)
     have q439 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q435 _ q438
     have q440 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q436 q439
     have q443 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q430) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q32)
     let q444 := OAI.NumberTheory.HeckeWeil.Money.scale 4 1 + q437
     have q445 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q444 _ q443
     have q446 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q430
     let q447 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q32
     have q448 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q447 _ q446
     have q449 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q444 _ q448
     have q452 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q437 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 1 1)
     let q453 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q430
     let q454 := q447 + q453
     have q455 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q454 _ q452
     have q456 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q437 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 1 1)
     have q457 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q454 _ q456
     have q458 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q455 q457
     let q460 := OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q27
     let q461 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q32
     let q462 := q461 + q453
     have q463 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q460 + q462) (OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + q437 + q462) q27 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ q27 q434)
     have q464 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q453 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q32)
     have q465 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q460 _ q464
     have q471 := fun (q429 : q430 = q430) (q431 : q32 < q430) (q432 : 1 + 1 ≤ q32) => have q441 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q429 :); have q442 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q430 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ _ q430 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q430))) q440 q441 :);
       have q450 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q445 q449 q431 :); have q451 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q442 q450 :); have q459 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q458
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q454 _ _ q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q447 _ q453 q32 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q32))) q432 :); have q469 := (fun
       (q433 : OAI.NumberTheory.HeckeWeil.Money.scale 2 q27 ≤ q32) => have q466 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q463 q465 q433 :); have q467 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q459 q466 :);
       have q468 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q451 q467 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q468 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q469 :)
     have q472 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q430
     have q473 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_lt _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q32 (@OAI.NumberTheory.HeckeWeil.Money.Translate.nceil q27)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ q31 _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.zceil q27) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _))) q472
     have q474 := @Nat.ceil_lt_add_one _ _ _ _ _ instIsStrictOrderedRing (LT.lt.le (exp_pos (ParamV.P u)))
     have q475 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q473 q474
     have q476 := OAI.NumberTheory.HeckeWeil.Money.Translate.nWhole _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ q32 (@OAI.NumberTheory.HeckeWeil.Money.Translate.nceil q27)
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ q31 _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.zceil q27) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)))
     have q483 := fun (q477 : log 1 < q38) (q478 : 0 < q32) => have q481 := (fun (q479 : q32 ≤ 1) => OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ q32 q38 q417 _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.Bridge.right _) q478 q479) q477 :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q481 :)
     let q490 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q38
     have q491 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q490 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q28)
     have q492 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1)) _ q491
     let q493 := q59 + OAI.NumberTheory.HeckeWeil.Money.scale 1 q40
     have q494 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q493 _ q492
     have q497 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (log 1)
     let q498 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q28 + q490
     have q499 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q498 _ q497
     have q500 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q493 _ q499
     let q501 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1) + q498
     have q502 := OAI.NumberTheory.HeckeWeil.Money.payZero 1 (q493 + q501)
     have q504 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q59 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q40)
     have q505 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q501 _ q504
     have q506 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 (ParamV.P u)
     have q507 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q40) _ q506
     have q508 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q501 _ q507
     have q512 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q28) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q38)
     have q513 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q512
     let q514 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (ParamV.P u) + OAI.NumberTheory.HeckeWeil.Money.scale 1 q40
     have q515 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q514 _ q513
     have q517 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q38) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q28)
     have q518 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1)) _ q517
     have q519 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q514 _ q518
     have q520 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q28) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q38)
     have q521 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log 1)) _ q520
     have q522 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q514 _ q521
     have q529 := fun (q484 : q28 ≤ q38) (q485 : 0 < q40) (q486 : log 1 = 0) (q487 : q40 ≤ ParamV.P u) (q488 : q28 = ParamV.P u) => have q495 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q59 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 _))) q494 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q488) :);
       have q496 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q486 :); have q503 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q500 q502 q496 :);
       have q509 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q505 q508 q487 :); have q510 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q503 q509 :); have q511 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q495 q510 :);
       have q523 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q519 q522 q484 :); have q527 := (fun (q489 : q38 ≤ log 1) => have q516 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q515
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q514 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ _ q497)) q489 :); have q524 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q516 q523 :);
       have q525 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q40 (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q501 q40
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q40 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q40))) q485) q524 :); have q526 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q511 q525 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q526 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q527 :)
     let q535 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q29
     have q536 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q535 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q27)
     let q537 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q31
     let q538 := q537 + q461
     let q539 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q30 + q538
     have q540 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q539 _ q536
     have q541 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q540
     have q544 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q538 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q30)
     let q545 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q27 + q535
     have q546 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q545 _ q544
     have q547 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q546
     have q548 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q461 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q31)
     let q549 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q30
     have q550 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q549 _ q548
     have q551 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q545 _ q550
     have q555 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q537 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q32)
     have q556 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q549 _ q555
     have q557 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q545 _ q556
     have q558 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q549 + q538) _ q536
     have q560 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q27 + q535) _ q544
     have q561 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q27) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q29)
     have q562 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q539 _ q561
     have q569 := fun (q530 : q29 = q29) (q531 : q31 = q31) (q532 : q32 = q31) (q533 : q30 ≤ q29) => have q542 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q530 :); have q543 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q29 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q29 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q29))) q541 q542 :);
       have q552 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q547 q551 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q531) :); have q553 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q543 q552 :);
       have q554 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q551 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q545 q32 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q538 _ q549 q32
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q461 _ q537 q32 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q32)))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q532) :);
       have q563 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q560 q562 q533 :); have q567 := (fun (q534 : q32 < q27) => have q559 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q557 q558 q534 :);
       have q564 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q559 q563 :); have q565 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q554 q564 :); have q566 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q553 q565 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q566 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q567 :)
     have q570 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q29
     have q571 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q31
     have q584 := fun (q572 : q29 = q29) (q573 : q31 = q31) (q574 : 0 < q27) (q575 : q30 ≤ q29) => have q577 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payNeg 1 _ _ q30
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q545 q30 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q549 q537 q30 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q30)))) (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ q545 q31
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q537 _ q549 q31 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q31))) (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q573) :); have q578 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q29 q29 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q29 q561) (@OAI.NumberTheory.HeckeWeil.Money.payNeg 1 _ _ q27
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q545 _ _ q27 q536)) (@OAI.NumberTheory.HeckeWeil.Money.weakenEq q29 q29 q572)) q577 :); have q582 := (fun (q576 : q31 < 0) => have q579 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLe 1 _ _ _ q30 q29 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q30 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q549 _ q30 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q30)))
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ _ q29 q561) q575) (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ q31 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ _ _ q31
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q537 _ _ q31 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q31))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q576) :); have q580 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLt 0 _ _ _ _ q27 (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q545 _ _ q27 q536) q574) q579 :);
       have q581 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q578 q580 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q581 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q582 :)
     have q585 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q584 q570 q571 (exp_pos (ParamV.P u)) (OAI.NumberTheory.HeckeWeil.Money.DB.floorA q29)
     have q586 := OAI.NumberTheory.HeckeWeil.Money.DB.maxL _ _ q585
     have q587 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q569 q570 q571 q586 (OAI.NumberTheory.HeckeWeil.Money.DB.floorA q29)
     have q588 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q418 _ _ _ q417 (exp_pos (ParamV.P u)) q587
     have q589 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q529 q588 q210 log_one q215 (log_exp (ParamV.P u))
     have q590 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q483 q589 q428
     have q591 := OAI.NumberTheory.HeckeWeil.Money.Translate.twoP _ q476 q590
     have q592 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q471 q472 q475 q591
     have q593 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ _ _ q417 _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 q27) _ q419 q428 q592
     have q594 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q402 q416 q593
     have q595 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q400 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q37 _ q45 q25
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q26 q360 q36 q25
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 q25)))
     let q596 := q16 + (OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964192086528909645489749090059955031108485120
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q374
     let q597 := OAI.NumberTheory.HeckeWeil.Money.scale 1965697806246621190606760648930847701510826666666666666666666666666666666666666666666666666666666654730695509636548496583030019985010369495040 1 + q319 + q351 + q596
     have q598 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q597 _ q595
     have q599 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q596 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 _ q320 q351 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 _ _ q319 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1965697806246621190606760648930847701510826666666666666666666666666666666666666666666666666666666654730695509636548496583030019985010369495040 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 _)))
     let q600 := q360 + q36 + q45 + q400
     have q601 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q600 _ q599
     have q602 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q598 q601
     have q603 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2835686391007820528861455061931401762133333333333333333333333333333333333333333333333333333333333309570961941421639178401266663563050103078912 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q604 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q603
     have q605 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ q604
     have q606 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q374 _ q605
     have q607 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q352 _ q606
     have q608 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q600 _ q607
     let q609 := q410 + q600
     have q610 := OAI.NumberTheory.HeckeWeil.Money.payScale 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406208 1 q609 (q352 + q596 + q600) (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q608
     have q611 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q610
     have q612 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q602 q611
     let q613 := q46 + q400
     let q614 := q25 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q615 := OAI.NumberTheory.HeckeWeil.Money.payScale 708921597751955132215363765482850440533333333333333333333333333333333333333333333333333333333333327310562293744003155673911698195990502703104 2 (q597 + q613) q609 q614 q612
     have q616 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 708921597751955132215363765482850440533333333333333333333333333333333333333333333333333333333333327310562293744003155673911698195990502703104 708921597751955132215363765482850440533333333333333333333333333333333333333333333333333333333333327310562293744003155673911698195990502703104 q2
     have q617 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.scale 1965697806246621190606760648930847701510826666666666666666666666666666666666666666666666666666666654730695509636548496583030019985010369495040 1) _ q616
     have q618 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q351 _ q617
     have q619 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q596 _ q618
     have q620 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q613 _ q619
     have q621 := OAI.NumberTheory.HeckeWeil.Money.DB.evenNN q14 50
     have q622 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q621 q215
     have q623 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.nn q202 q622
     have q629 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q37 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 54785461074271092617603311796514682044416 _ q44 q39 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 54785461074271092617603311796514682044416 _ q43 q42 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 54785461074271092617603311796514682044416 _)))
     have q630 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q400 _ q629
     let q631 := q16 + (OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999971204625546416345344802313969908910410170368
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)))
     let q632 := q631 + q374
     let q633 := q12 + q351 + q632
     have q634 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q633 _ q630
     have q635 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q632 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 54785461074271092617603311796514682044416 q12 _ q351 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 54785461074271092617603311796514682044416 _ _ q11 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1965697806246621190606760648930847701510826666666666666666666666666666666666666666666666666666666654675910048562277403965426708188495687450624 54785461074271092617603311796514682044416 _)))
     have q636 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q613 _ q635
     have q637 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q634 q636
     have q638 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999964192086528909645489749090059955031108485120 7012539017506699855053223909953879301685248
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q639 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q638
     have q640 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ q639
     have q641 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q374 _ q640
     let q642 := OAI.NumberTheory.HeckeWeil.Money.scale 1965697806246621190606760648930847701510826666666666666666666666666666666666666666666666666666666654730695509636548496583030019985010369495040 1 + q11 + q351
     have q643 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q642 _ q641
     have q644 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q613 _ q643
     let q645 := q642 + q596 + q613
     have q646 := OAI.NumberTheory.HeckeWeil.Money.payScale 54785461074271092617603311796514682044416 128 q645 (q642 + q632 + q613) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q644
     have q647 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q646
     have q648 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q637 q647
     let q649 := q37 + (q39 + (q42 + OAI.NumberTheory.HeckeWeil.Money.scale 0 (log q7)))
     let q650 := q649 + q400
     have q651 := OAI.NumberTheory.HeckeWeil.Money.payScale 161 340282366920938463463374607431768211456 (q633 + q650) q645 (log q7 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 128 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q648
     have q652 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q12 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 161 _ q9 q61 q7 (@OAI.NumberTheory.HeckeWeil.Money.payRight 161 _ q8 q6 q7
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1417843195503910264430727530965700881066666666666666666666666666666666666666666666666666666666666654621124587488006311347823396391981005406047 161 q7)))
     have q653 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q632 _ q652
     have q654 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q650 _ q653
     let q656 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 99 0 * q15
     have q658 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 99 0 q15
     have q663 := fun (q655 : 0 < q656) => have q661 := (fun (q657 : q15 ≤ 0) => have q659 := (OAI.NumberTheory.HeckeWeil.Money.DB.Same.np q658 q657 :); (OAI.NumberTheory.HeckeWeil.Money.absurdLe _ _ q659 q655 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q661 :)
     let q665 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q656
     let q666 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q15
     let q671 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q48
     let q672 := OAI.NumberTheory.HeckeWeil.Money.scale 100 q18 + q671
     let q673 := q91 + q665 + q672
     have q674 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 q673 (q666 + q665 + q672) q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q91 q666 q665 q15
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q15)))
     let q675 := q91 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q656
     have q676 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 1 q673 (q675 + q672) q656 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q672 q656 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q665 _ q91 q656
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q656)))
     have q678 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q18
     have q679 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q671 _ q678
     have q680 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q675 _ q679
     have q681 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q675 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q671 _ q150 q48 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 q48))
     have q691 := fun (q664 : q665 = q666) (q667 : q48 = q18) (q668 : q48 ≤ q15) (q669 : 0 < q18) => have q677 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q674 q676 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q664) :);
       have q682 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q680 q681 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q667) :); have q683 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q677 q682 :);
       have q684 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q681 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q675 _ _ q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q91 q666 _ q15
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q15))) q668 :); have q689 := (fun (q670 : q656 ≤ 0) => have q685 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q672 q656
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q665 _ q666 q656 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q656))) (@OAI.NumberTheory.HeckeWeil.Money.payZero 1 _) q670 :);
       have q686 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLt 99 _ _ _ _ q18 (@OAI.NumberTheory.HeckeWeil.Money.payZero 100 _)
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 _ q672 _ q18 q679) q669) q685 :); have q687 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q684 q686 :); have q688 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q683 q687 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q688 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q689 :)
     have q692 := OAI.NumberTheory.HeckeWeil.Money.DB.mulScale 99 0 q15
     have q693 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q691 q692 q156 q333 q264
     have q694 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q663 q693
     let q701 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q7
     let q702 := q701 + q91
     let q703 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q18
     let q704 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q41
     let q705 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q48
     let q706 := q704 + q705
     let q707 := q703 + q706
     let q708 := q701 + q666
     let q709 := q708 + q707
     have q710 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q702 + q707) q709 q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ _ q15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q91 q666 _ q15
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q15)))
     have q711 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q705 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q41)
     have q712 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q703 _ q711
     have q713 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q702 _ q712
     have q715 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 68 q48
     let q716 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q41
     have q717 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q716 _ q715
     have q718 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q150 _ q717
     have q719 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q702 _ q718
     let q724 := OAI.NumberTheory.HeckeWeil.Money.scale 68 q15
     let q725 := q701 + q724
     have q726 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q725 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q706 _ q150 q41 q711)
     have q727 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q724 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q7)
     let q728 := q150 + q706
     have q729 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q728 _ q727
     let q731 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q7
     let q732 := q731 + q724
     have q733 := OAI.NumberTheory.HeckeWeil.Money.payZero 68 (q732 + q728)
     have q734 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q18
     have q735 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q706 _ q734
     have q736 := OAI.NumberTheory.HeckeWeil.Money.payRight 68 q728 q707 q732 q18 q735
     have q738 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q707 _ q727
     have q739 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 68 32 q15
     have q740 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q701 _ q739
     have q741 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q707 _ q740
     have q742 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 32 (q725 + q707) q709 q15 q741
     have q749 := fun (q695 : q41 = q666) (q696 : q48 = q18) (q697 : q48 ≤ q15) (q698 : q41 ≤ q7) (q699 : 0 < q18) => have q714 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q710 q713
       (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q695) :); have q720 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 _ _ q702 q18
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q150 q703 _ q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q18))) q719 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q696) :);
       have q721 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q719 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 68 q702 _ _ q15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 68 q91 _ q701 q15
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 68 q15))) q697 :); have q722 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q720 q721 :); have q723 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q714 q722 :);
       have q730 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q726 q729 q698 :); have q737 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q733 q736 q699 :); have q747 := (fun
       (q700 : q7 < OAI.NumberTheory.HeckeWeil.Money.scale 32 q15) => have q743 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q738 q742 q700 :); have q744 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q737 q743 :);
       have q745 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q730 q744 :); have q746 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q723 q745 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q746 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q747 :)
     have q750 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q749 q99 q156 q333 q348 q264
     have q751 := OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ (OAI.NumberTheory.HeckeWeil.Money.scale 32 q15) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q15 _ q380 5) _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q7) q694 q750
     have q752 := OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q7) 128 q751
     have q753 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q651 q654 q752
     have q754 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999971204625546416345344802313969908910410170368 109570922148542185235206623593029364088832
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q755 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q754
     have q756 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ q755
     have q757 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ q756
     have q758 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q62 _ q757
     have q759 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q650 _ q758
     let q760 := q62 + (q16 + (OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0) + OAI.NumberTheory.HeckeWeil.Money.scale 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999971314196468564887530037520593501939774259200
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) + q22)
     have q761 := OAI.NumberTheory.HeckeWeil.Money.payScale 54785461074271092617603311796514682044416 2 (q62 + (q631 + q22) + q650) (q760 + q650) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q759
     have q762 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q399 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 54785461074271092617603311796514682044416 _ _ q49 _ q222)
     have q763 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q55 _ q762
     have q764 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q649 _ q763
     have q765 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q760 _ q764
     have q766 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q761 q765
     have q767 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q768 := OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ _ _ q767 2
     let q775 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q38
     let q785 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q614
     have q788 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6 (ParamV.P u)
     let q789 := OAI.NumberTheory.HeckeWeil.Money.scale 3 q5
     have q790 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q789 _ q788
     let q791 := OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q2
     have q792 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q791 _ q790
     let q793 := q731 + OAI.NumberTheory.HeckeWeil.Money.scale 200 q15
     let q794 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q18
     let q795 := OAI.NumberTheory.HeckeWeil.Money.scale 12 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q794
     let q796 := q793 + q795
     have q797 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q796 _ q792
     let q798 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q20
     let q799 := OAI.NumberTheory.HeckeWeil.Money.scale 2 (log 1) + q798
     let q800 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q25 + OAI.NumberTheory.HeckeWeil.Money.scale 6 q28
     let q801 := q799 + q800
     let q802 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q34
     let q803 := OAI.NumberTheory.HeckeWeil.Money.scale 6 q38
     let q804 := q802 + q803
     let q805 := OAI.NumberTheory.HeckeWeil.Money.scale 200 q48
     let q806 := q716 + q805
     let q807 := q804 + q806
     let q808 := q801 + q807
     have q809 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q808 _ q797
     let q810 := q791 + (q59 + q789) + q796 + q808
     let q811 := OAI.NumberTheory.HeckeWeil.Money.scale 6 (ParamV.P u) + q789
     let q812 := q791 + q811
     let q813 := q812 + q796
     have q814 := OAI.NumberTheory.HeckeWeil.Money.payScale 3 2 q810 (q813 + q808) (ParamV.P u) q809
     have q815 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q796 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3 _ _ q791 q5 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3 q789 _ q59 q5
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 3 q5)))
     have q816 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q808 _ q815
     let q817 := OAI.NumberTheory.HeckeWeil.Money.scale 6 q5
     let q818 := q791 + (q59 + q817) + q796
     have q819 := OAI.NumberTheory.HeckeWeil.Money.payScale 3 1 q810 (q818 + q808) q5 q816
     have q821 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q807 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 6 _ q800 q799 q28 (@OAI.NumberTheory.HeckeWeil.Money.payRight 6 q77 _ _ q28
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6 q28)))
     have q822 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q818 _ q821
     have q823 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q817 _ q788
     have q824 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q791 _ q823
     have q825 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q796 _ q824
     let q826 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q25 + q77
     let q827 := q799 + q826
     let q828 := q827 + q807
     have q829 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q828 _ q825
     let q833 := q791 + (OAI.NumberTheory.HeckeWeil.Money.scale 6 (ParamV.P u) + q817)
     have q834 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q833 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200 _ q793 q795 q15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 200 q91 _ q731 q15
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 200 q15)))
     have q835 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q828 _ q834
     let q836 := q731 + q91
     let q837 := q833 + (q836 + q795)
     have q838 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 100 (q837 + q828) (q833 + q796 + q828) q15 q835
     have q839 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q827 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q806 _ q804 q41 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q716 _ q805 q41
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q41)))
     have q840 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q837 _ q839
     let q842 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q41
     let q843 := q842 + q805
     let q844 := q804 + q843
     have q845 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q844 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q799 _ q826 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q798 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 _)))
     have q846 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q837 _ q845
     have q850 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q833 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 200 _ q795 q836 q18 (@OAI.NumberTheory.HeckeWeil.Money.payRight 200 q150 q794 _ q18
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 200 q18)))
     let q851 := OAI.NumberTheory.HeckeWeil.Money.scale 4 (log 1) + q798
     let q852 := q851 + q826
     have q853 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q852 + q844) _ q850
     have q854 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q852 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 200 q843 _ q804 q48 (@OAI.NumberTheory.HeckeWeil.Money.payRight 200 q805 _ q842 q48
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 200 200 q48)))
     let q855 := q833 + (q836 + (OAI.NumberTheory.HeckeWeil.Money.scale 12 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q150))
     have q856 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q855 _ q854
     have q858 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q803 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q34)
     let q859 := q842 + OAI.NumberTheory.HeckeWeil.Money.scale 400 q48
     have q860 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q859 _ q858
     have q861 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q852 _ q860
     have q862 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q855 _ q861
     have q863 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 12 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q864 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q150 _ q863
     have q865 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q836 _ q864
     have q866 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q833 _ q865
     have q867 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q852 + (q169 + q803 + q859)) _ q866
     have q868 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q852 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ q859 q38 (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 q803 _ q169 q38
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6 4 q38)))
     let q869 := OAI.NumberTheory.HeckeWeil.Money.scale 16 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q150
     have q870 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q833 + (q836 + q869)) _ q868
     have q871 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q867 q870
     have q875 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 14 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q876 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q150 _ q875
     let q877 := q198 + q91
     have q878 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q877 _ q876
     have q879 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q833 _ q878
     let q880 := OAI.NumberTheory.HeckeWeil.Money.scale 10 q38
     let q881 := q169 + q880 + q859
     let q882 := q852 + q881
     have q883 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q882 _ q879
     have q884 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q91 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q7)
     have q885 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q869 _ q884
     have q886 := OAI.NumberTheory.HeckeWeil.Money.payRight 2 (q877 + q869) (q836 + q869) q833 q7 q885
     have q887 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q882 _ q886
     have q888 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q883 q887
     have q889 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q881 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q851 _ q826 q20 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q798 _ _ q20
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q20)))
     let q890 := OAI.NumberTheory.HeckeWeil.Money.scale 14 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q150
     let q891 := q877 + q890
     have q892 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q833 + q891) _ q889
     have q894 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q891 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 3 q811 _ q791 q5 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3 q789 q817 _ q5
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 3 q5)))
     let q895 := OAI.NumberTheory.HeckeWeil.Money.scale 4 (log 1) + OAI.NumberTheory.HeckeWeil.Money.scale 4 q20 + q826
     let q896 := q895 + q881
     have q897 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q896 _ q894
     have q898 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q891 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 3 q791 _ q811 q2 (@OAI.NumberTheory.HeckeWeil.Money.payRight 3 _ _ _ q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 3 q2)))
     have q899 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q896 _ q898
     have q904 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 4 q2)
     have q905 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q811 _ q904
     have q906 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q891 _ q905
     have q907 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q896 _ q906
     let q908 := OAI.NumberTheory.HeckeWeil.Money.scale 2 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3 q2 + q811
     let q909 := q908 + q891
     have q910 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q909 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 4 q881 _ q895 q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 _ _ q859 q34
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 4 q169 q802 q880 q34 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 4 q34))))
     let q912 := q802 + q880
     have q913 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q912 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 200 q805 _ q842 q48 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 200 200 q48))
     have q914 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q895 _ q913
     have q915 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q909 _ q914
     have q916 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q908 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 200 q877 _ q890 q15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 200 q91 _ q198 q15
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 200 q15)))
     have q917 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q895 + (q912 + q843)) _ q916
     have q920 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q805 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q41)
     have q921 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q912 _ q920
     have q922 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q895 _ q921
     have q923 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q908 + (q198 + OAI.NumberTheory.HeckeWeil.Money.scale 200 q15 + q890)) _ q922
     let q924 := q912 + q806
     have q925 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q895 + q924) _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ _ q908 q7 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q793 q890 q7
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q198 q731 _ q7 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 q7))))
     have q927 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q924 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q851 _ q826 q20 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q798 _ _ q20
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q20)))
     let q928 := q908 + (q793 + q890)
     have q929 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q928 _ q927
     have q930 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q924 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q826 _ q851 q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q77 q25
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q25)))
     have q931 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q928 _ q930
     have q935 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q908 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 200 q890 _ q793 q18 (@OAI.NumberTheory.HeckeWeil.Money.payRight 200 q150 q794 _ q18
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 200 q18)))
     let q936 := OAI.NumberTheory.HeckeWeil.Money.scale 4 q25
     let q937 := q851 + (q936 + q77)
     have q938 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q937 + q924) _ q935
     have q940 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q937 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6 _ q912 q806 q38 (@OAI.NumberTheory.HeckeWeil.Money.payRight 6 _ q880 q802 q38
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 6 q38)))
     let q941 := q793 + (OAI.NumberTheory.HeckeWeil.Money.scale 14 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q794)
     let q942 := q908 + q941
     have q943 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q942 _ q940
     have q944 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 14 6 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q945 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q794 _ q944
     have q946 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q793 _ q945
     have q947 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q908 _ q946
     let q948 := q802 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q38 + q806
     let q949 := q937 + q948
     have q950 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q949 _ q947
     let q951 := q908 + (q793 + (OAI.NumberTheory.HeckeWeil.Money.scale 20 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q794))
     have q952 := OAI.NumberTheory.HeckeWeil.Money.payScale 6 1 (q942 + q949) (q951 + q949) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q950
     have q953 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q936 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6 q28)
     have q954 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q851 _ q953
     have q955 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q948 _ q954
     have q956 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q951 _ q955
     have q957 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q952 q956
     have q960 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q948 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q800 _ q851 q25 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q936 _ q25
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 q25)))
     let q961 := q793 + (OAI.NumberTheory.HeckeWeil.Money.scale 22 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q794)
     let q962 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 3 q2 + q811 + q961
     have q963 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q962 _ q960
     have q964 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 3 q2) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 1)
     have q965 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q811 _ q964
     have q966 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q961 _ q965
     let q967 := q851 + (q936 + OAI.NumberTheory.HeckeWeil.Money.scale 6 q28) + q948
     have q968 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q967 _ q966
     have q969 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q963 q968
     have q970 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 20 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q971 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q794 _ q970
     have q972 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q793 _ q971
     have q973 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q908 _ q972
     have q974 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q967 _ q973
     let q975 := q951 + q967
     have q976 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 1 q975 (q908 + q961 + q967) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q974
     have q977 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q976
     have q978 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q969 q977
     let q979 := q851 + q800 + q948
     have q980 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 2 (q962 + q979) q975 q614 q978
     have q981 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 1) _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 3 1 q2)
     have q982 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q811 _ q981
     have q983 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q961 _ q982
     have q984 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q979 _ q983
     have q986 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 14 8 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q987 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q794 _ q986
     have q988 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q793 _ q987
     let q989 := OAI.NumberTheory.HeckeWeil.Money.scale 0 1 + OAI.NumberTheory.HeckeWeil.Money.scale 4 q2 + q811
     have q990 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q989 _ q988
     have q991 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q979 _ q990
     have q992 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 4 (q989 + q941 + q979) (q989 + q961 + q979) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q991
     have q993 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q941 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q791 q811 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 2 1)))
     have q994 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q979 _ q993
     have q996 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q812 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 q795 _ q793 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ _ q794 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 12 2 _)))
     let q997 := q801 + q948
     have q998 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q997 _ q996
     let q999 := q812 + q941
     have q1000 := OAI.NumberTheory.HeckeWeil.Money.payScale 2 1 (q813 + q997) (q999 + q997) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q998
     have q1001 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2 2 (log 1)
     have q1002 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q798 _ q1001
     have q1003 := OAI.NumberTheory.HeckeWeil.Money.payLeft 2 q799 q851 q800 (log 1) q1002
     have q1004 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q948 _ q1003
     have q1005 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q999 _ q1004
     have q1006 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1000 q1005
     have q1007 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q801 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 2 _ q804 q806 q38 (@OAI.NumberTheory.HeckeWeil.Money.payRight 2 _ q803 q802 q38
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4 2 q38)))
     have q1008 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q813 _ q1007
     have q1017 := fun (q769 : OAI.NumberTheory.HeckeWeil.Money.scale 1 q5 = OAI.NumberTheory.HeckeWeil.Money.scale 2 (ParamV.P u)) (q770 : q28 = ParamV.P u) (q771 : q41 = q666) (q772 : log 1 = 0) (q773 : q48 = q18) (q774 : q34 = q775)
       (q776 : q20 = log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q7) (q777 : q5 < q2) (q778 : q2 ≤ q34) (q779 : q48 ≤ q15) (q780 : q41 ≤ q7) (q781 : q20 < q25) (q782 : 0 < q18)
       (q783 : q38 < OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q28) (q784 : q785 ≤ q2) (q786 : OAI.NumberTheory.HeckeWeil.Money.scale 1 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1 < q38) => have q820 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q814 q819 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q769) :);
       have q830 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q770 :); have q831 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q822 q829 q830 :); have q832 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q820 q831 :);
       have q841 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q838 q840 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q771) :); have q847 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 2 _) q846 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q772) :); have q848 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q841 q847 :);
       have q849 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q832 q848 :); have q857 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q853 q856 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q773) :);
       have q872 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q774 :); have q873 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q862 q871 q872 :); have q874 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q857 q873 :);
       have q893 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q888 q892 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q776) :); have q900 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q897 q899 q777 :);
       have q901 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q893 q900 :); have q902 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q874 q901 :); have q903 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q849 q902 :);
       have q911 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q907 q910 q778 :); have q918 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q915 q917 q779 :);
       have q919 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q911 q918 :); have q926 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q923 q925 q780 :);
       have q932 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q929 q931 q781 :); have q933 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q926 q932 :); have q934 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q919 q933 :);
       have q939 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payZero 200 _) q938 q782 :); have q958 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q943 q957 q783 :);
       have q959 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q939 q958 :); have q985 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q980 q984 q784 :);
       have q1009 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1006 q1008 q786 :); have q1015 := (fun (q787 : OAI.NumberTheory.HeckeWeil.Money.scale 4 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < 1) =>
       have q995 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q992 q994 q787 :); have q1010 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q995 q1009 :);
       have q1011 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q985 q1010 :); have q1012 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q959 q1011 :); have q1013 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q934 q1012 :);
       have q1014 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q903 q1013 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1014 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLt _ _ q1015 :)
     let q1020 := q25 + 1 + -OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1033 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 693200 q15
     let q1034 := OAI.NumberTheory.HeckeWeil.Money.scale 693200 q18
     let q1035 := OAI.NumberTheory.HeckeWeil.Money.scale 16932 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1034
     have q1036 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1035 _ q1033
     let q1037 := OAI.NumberTheory.HeckeWeil.Money.scale 1932 q2
     let q1038 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 q7
     let q1039 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + (q1037 + q1038)
     have q1040 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1039 _ q1036
     let q1041 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 q20
     let q1042 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 q25
     let q1043 := q1041 + q1042
     let q1044 := OAI.NumberTheory.HeckeWeil.Money.scale 1932 (log 1) + q1043
     let q1045 := OAI.NumberTheory.HeckeWeil.Money.scale 1932 q34
     let q1046 := OAI.NumberTheory.HeckeWeil.Money.scale 1932 q38
     let q1047 := q1045 + q1046
     let q1048 := OAI.NumberTheory.HeckeWeil.Money.scale 693200 q48
     let q1049 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 q41 + q1048
     let q1050 := q1047 + q1049
     let q1051 := q1044 + q1050
     have q1052 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1051 _ q1040
     let q1053 := q1039 + (q91 + q1035)
     let q1054 := OAI.NumberTheory.HeckeWeil.Money.scale 693200 q15
     let q1055 := q1054 + q1035
     have q1056 := OAI.NumberTheory.HeckeWeil.Money.payScale 6932 100 (q1053 + q1051) (q1039 + q1055 + q1051) q15 q1052
     have q1057 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1044 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 6932 q1049 _ q1047 q41 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q1048 q41
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6932 6932 q41)))
     have q1058 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1053 _ q1057
     have q1061 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1932 (log 1)
     have q1062 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1043 _ q1061
     let q1063 := OAI.NumberTheory.HeckeWeil.Money.scale 13864 q41
     let q1064 := q1063 + q1048
     let q1065 := q1047 + q1064
     have q1066 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1065 _ q1062
     have q1067 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1053 _ q1066
     have q1070 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1039 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 693200 _ q1035 q91 q18 (@OAI.NumberTheory.HeckeWeil.Money.payRight 693200 q150 q1034 _ q18
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 693200 q18)))
     let q1071 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1) + q1043
     have q1072 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1071 + q1065) _ q1070
     have q1073 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1071 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 693200 q1064 _ q1047 q48 (@OAI.NumberTheory.HeckeWeil.Money.payRight 693200 q1048 _ q1063 q48
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 693200 693200 q48)))
     let q1074 := q1039 + (q91 + (OAI.NumberTheory.HeckeWeil.Money.scale 16932 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q150))
     have q1075 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1074 _ q1073
     have q1080 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1932 q34
     have q1081 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1046 _ q1080
     let q1082 := q1063 + OAI.NumberTheory.HeckeWeil.Money.scale 1386400 q48
     have q1083 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1082 _ q1081
     have q1084 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1071 _ q1083
     have q1085 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1074 _ q1084
     have q1086 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 16932 1932 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1087 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q150 _ q1086
     have q1088 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q91 _ q1087
     have q1089 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1039 _ q1088
     have q1090 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1071 + (q169 + q1046 + q1082)) _ q1089
     have q1091 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1071 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1932 _ _ q1082 q38 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1932 q1046 _ q169 q38
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1932 1932 q38)))
     let q1092 := q91 + (OAI.NumberTheory.HeckeWeil.Money.scale 18864 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q150)
     have q1093 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q1039 + q1092) _ q1091
     have q1094 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1090 q1093
     have q1097 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 11932 6932 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1098 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q150 _ q1097
     have q1099 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q91 _ q1098
     let q1100 := q1037 + q198
     let q1101 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + q1100
     have q1102 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1101 _ q1099
     let q1103 := OAI.NumberTheory.HeckeWeil.Money.scale 3864 q38
     let q1104 := q169 + q1103 + q1082
     let q1105 := q1071 + q1104
     have q1106 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1105 _ q1102
     have q1107 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 6932 q7
     have q1108 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1037 _ q1107
     have q1109 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) _ q1108
     have q1110 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1092 _ q1109
     have q1111 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1105 _ q1110
     have q1112 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1106 q1111
     have q1113 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6932 6932 q20
     have q1114 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1042 _ q1113
     have q1115 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q1114
     have q1116 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1104 _ q1115
     let q1117 := q1101 + (q91 + (OAI.NumberTheory.HeckeWeil.Money.scale 11932 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q150))
     have q1118 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1117 _ q1116
     have q1122 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1932 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1123 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q150 _ q1122
     have q1124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q91 _ q1123
     have q1125 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1101 _ q1124
     let q1126 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1) + (OAI.NumberTheory.HeckeWeil.Money.scale 13864 q20 + q1042)
     let q1127 := q1126 + q1104
     have q1128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1127 _ q1125
     let q1129 := OAI.NumberTheory.HeckeWeil.Money.scale 1932 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q150
     let q1130 := q91 + q1129
     let q1131 := q1101 + q1130 + q1127
     have q1132 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 10000 q1131 (q1117 + q1127) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1128
     have q1133 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1127 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q1101 _ q1130 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ _ q1100 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6932 6932 _)))
     have q1134 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 6932 q1131 (OAI.NumberTheory.HeckeWeil.Money.scale 13864 1 + q1100 + q1130 + q1127) 1 q1133
     have q1136 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1932 q2
     have q1137 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q198 _ q1136
     have q1138 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13864 1) _ q1137
     have q1139 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1130 _ q1138
     have q1140 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1127 _ q1139
     let q1141 := OAI.NumberTheory.HeckeWeil.Money.scale 13864 1 + (OAI.NumberTheory.HeckeWeil.Money.scale 0 q2 + q198)
     let q1142 := q1141 + q1130
     have q1143 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1142 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1932 q1104 _ q1126 q34 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1932 _ _ q1082 q34
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1932 q169 q1045 q1103 q34 q1080)))
     let q1148 := q1045 + q1103
     have q1149 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1148 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 693200 q1048 _ q1063 q48 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 693200 693200 q48))
     have q1150 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1126 _ q1149
     have q1151 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1142 _ q1150
     have q1153 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1148 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 _ q1063 q1048 q41 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6932 6932 q41))
     have q1154 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1126 _ q1153
     let q1155 := q1054 + q1129
     have q1156 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (q1141 + q1155) _ q1154
     let q1157 := q1148 + q1049
     have q1158 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q1126 + q1157) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q1141 _ q1155 q7 (@OAI.NumberTheory.HeckeWeil.Money.payRight 6932 _ _ _ q7
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 6932 q198 q1038 _ q7 q1107)))
     have q1160 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6932 6932 q25
     have q1161 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1041 _ q1160
     have q1162 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q1161
     have q1163 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1157 _ q1162
     let q1164 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q2 + q1038
     let q1165 := OAI.NumberTheory.HeckeWeil.Money.scale 13864 1 + q1164
     let q1166 := q1165 + q1155
     have q1167 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1166 _ q1163
     have q1171 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1165 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 693200 q1129 _ q1054 q18 (@OAI.NumberTheory.HeckeWeil.Money.payRight 693200 q150 q1034 _ q18
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 693200 q18)))
     let q1172 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1) + (q1041 + OAI.NumberTheory.HeckeWeil.Money.scale 13864 q25) + q1157
     have q1173 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1172 _ q1171
     have q1175 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 13068 796 q25
     have q1176 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1041 _ q1175
     have q1177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1)) _ q1176
     have q1178 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1157 _ q1177
     let q1179 := q1054 + (OAI.NumberTheory.HeckeWeil.Money.scale 2728 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1034)
     let q1180 := OAI.NumberTheory.HeckeWeil.Money.scale 13068 1 + q1164 + q1179
     have q1181 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1180 _ q1178
     have q1182 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1172 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 796 _ q1165 q1179 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 796 _ _ q1164 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 13068 796 _)))
     have q1183 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1181 q1182
     have q1184 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1932 796 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1185 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1034 _ q1184
     have q1186 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1054 _ q1185
     have q1187 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1165 _ q1186
     have q1188 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1172 _ q1187
     let q1189 := q1165 + (q1054 + (OAI.NumberTheory.HeckeWeil.Money.scale 1932 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1034)) + q1172
     have q1190 := OAI.NumberTheory.HeckeWeil.Money.payScale 796 1 q1189 (q1165 + q1179 + q1172) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1188
     have q1191 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1190
     have q1192 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1183 q1191
     let q1193 := q1041 + OAI.NumberTheory.HeckeWeil.Money.scale 13068 q25
     let q1194 := OAI.NumberTheory.HeckeWeil.Money.scale 0 (log 1) + q1193
     let q1195 := q1194 + q1157
     have q1196 := OAI.NumberTheory.HeckeWeil.Money.payScale 398 2 (q1180 + q1195) q1189 q614 q1192
     have q1197 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 398 q2
     have q1198 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1038 _ q1197
     have q1199 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 13068 1) _ q1198
     have q1200 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1179 _ q1199
     have q1201 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1195 _ q1200
     have q1204 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1932 1932 q38
     have q1205 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1045 _ q1204
     have q1206 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1049 _ q1205
     have q1207 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1194 _ q1206
     let q1208 := OAI.NumberTheory.HeckeWeil.Money.scale 398 q2 + q1038
     let q1209 := OAI.NumberTheory.HeckeWeil.Money.scale 13068 1 + q1208
     let q1210 := q1209 + q1179
     have q1211 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1210 _ q1207
     have q1212 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 2728 1932 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1213 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1034 _ q1212
     have q1214 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1054 _ q1213
     have q1215 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1209 _ q1214
     let q1216 := q1194 + q1050
     have q1217 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1216 _ q1215
     let q1218 := q1209 + (q1054 + (OAI.NumberTheory.HeckeWeil.Money.scale 4660 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q1034))
     have q1219 := OAI.NumberTheory.HeckeWeil.Money.payScale 1932 1 (q1210 + q1216) (q1218 + q1216) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1217
     have q1220 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1219 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1932 q1216 _ q1218 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1932 q1194 _ q1050 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1932 _ _ q1193 _ q1061)))
     have q1222 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 6932 6136 q25
     have q1223 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1041 _ q1222
     have q1224 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1932 (log 1)) _ q1223
     have q1225 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1050 _ q1224
     let q1226 := OAI.NumberTheory.HeckeWeil.Money.scale 6932 1 + q1208 + q1055
     have q1227 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1226 _ q1225
     let q1228 := OAI.NumberTheory.HeckeWeil.Money.scale 1932 (log 1) + q1193 + q1050
     have q1229 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1228 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6136 _ q1209 q1055 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6136 _ _ q1208 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 6932 6136 _)))
     have q1230 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1227 q1229
     have q1231 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1209 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 12272 _ q1035 q1054 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 12272 _ _ q1034 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 4660 12272 _)))
     have q1232 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1228 _ q1231
     let q1233 := q1218 + q1228
     have q1234 := OAI.NumberTheory.HeckeWeil.Money.payScale 6136 2 q1233 (q1209 + q1055 + q1228) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1232
     have q1235 := OAI.NumberTheory.HeckeWeil.Money.payNeg _ _ _ _ q1234
     have q1236 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1230 q1235
     have q1237 := OAI.NumberTheory.HeckeWeil.Money.payScale 1534 4 (q1226 + q1051) q1233 q1020 q1236
     have q1238 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 398 1534 q2
     have q1239 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1038 _ q1238
     have q1240 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) _ q1239
     have q1241 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1055 _ q1240
     have q1242 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1051 _ q1241
     have q1250 := fun (q1018 : q785 ≤ q2) (q1019 : OAI.NumberTheory.HeckeWeil.Money.scale 4 q1020 ≤ q2) (q1021 : 0 < q18) (q1022 : q20 < q25) (q1023 : q20 = log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) + q7) (q1024 : q41 ≤ q7)
       (q1025 : q34 = q775) (q1026 : q48 ≤ q15) (q1027 : q48 = q18) (q1028 : q2 ≤ q34) (q1029 : OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) (q1030 : log 1 = 0) (q1031 : q41 = q666) => have q1059 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1031 :);
       have q1060 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1056 q1058 q1059 :); have q1068 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1030 :); have q1069 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1067
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 1932 _) q1068 :); have q1076 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1027 :); have q1077 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1072 q1075 q1076 :);
       have q1078 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1069 q1077 :); have q1079 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1060 q1078 :); have q1095 := (OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q1025 :);
       have q1096 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1085 q1094 q1095 :); have q1119 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1023 :);
       have q1120 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1112 q1118 q1119 :); have q1121 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1096 q1120 :);
       have q1135 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1132 q1134 q1029 :); have q1144 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1140 q1143 q1028 :);
       have q1145 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1135 q1144 :); have q1146 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1121 q1145 :); have q1147 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1079 q1146 :);
       have q1152 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1151 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 693200 q1142 _ _ q15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 693200 q1130 _ q1141 q15
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 693200 q91 q1054 q1129 q15 q1033))) q1026 :); have q1159 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1156 q1158 q1024 :);
       have q1168 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 6932 _ _ _ q20 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 6932 q1071 q1126 q1157 q20 q1115)) q1167 q1022 :);
       have q1169 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1159 q1168 :); have q1170 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1152 q1169 :); have q1174 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payZero 693200 _) q1173 q1021 :); have q1202 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1196 q1201 q1018 :); have q1203 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1174 q1202 :);
       have q1243 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1237 q1242 q1019 :); have q1248 := (fun (q1032 : q38 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + log 1) =>
       have q1221 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1211 q1220 q1032 :); have q1244 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1221 q1243 :);
       have q1245 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1203 q1244 :); have q1246 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1170 q1245 :); have q1247 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q1147 q1246 :);
       (OAI.NumberTheory.HeckeWeil.Money.crash _ q1247 :) :); (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1248 :)
     have q1256 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 4253529586511730793292182592897102643199999999999999999999999999999999999999999999999999999999999970985483702119260974331900722722851681992704 328712766445626555705619870779088092266496
       (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
     have q1257 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 54785461074271092617603311796514682044416
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0)) _ q1256
     have q1258 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q16 _ q1257
     have q1259 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q22 _ q1258
     have q1260 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q62 _ q1259
     let q1261 := q649 + q56
     have q1262 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1261 _ q1260
     have q1263 := OAI.NumberTheory.HeckeWeil.Money.payScale 54785461074271092617603311796514682044416 6 (q63 + q1261) (q760 + q1261) (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) q1262
     have q1264 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q649 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 54785461074271092617603311796514682044416 q50 _ q55 _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 54785461074271092617603311796514682044416 q47 q399 _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 54785461074271092617603311796514682044416 54785461074271092617603311796514682044416 _)))
     have q1265 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q760 _ q1264
     have q1266 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q1263 q1265
     have q1267 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q56 _ q629
     have q1268 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q63 _ q1267
     let q1275 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q48
     let q1276 := q704 + q1275
     let q1277 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q18 + q1276
     let q1278 := q708 + q1277
     have q1279 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 100 (q702 + q1277) q1278 q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 q702 q708 _ q15 (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q91 q666 q701 q15
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 100 q15)))
     have q1282 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 36 q48
     have q1283 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q716 _ q1282
     have q1284 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q150 _ q1283
     have q1285 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q702 _ q1284
     have q1291 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1275 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q41)
     have q1292 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q1276 (q716 + q1275) q150 q41 q1291
     let q1293 := OAI.NumberTheory.HeckeWeil.Money.scale 36 q15
     let q1294 := q701 + q1293
     have q1295 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1294 _ q1292
     have q1296 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1293 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q7)
     let q1297 := q150 + q1276
     have q1298 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1297 _ q1296
     let q1300 := q731 + q1293
     have q1301 := OAI.NumberTheory.HeckeWeil.Money.payZero 36 (q1300 + q1297)
     have q1302 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q18
     have q1303 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1276 _ q1302
     have q1304 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q1300 _ q1303
     have q1306 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1277 _ q1296
     have q1307 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 36 64 q15
     have q1308 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q701 _ q1307
     have q1309 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q1277 _ q1308
     have q1310 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 64 (q1294 + q1277) q1278 q15 q1309
     have q1317 := fun (q1269 : q41 = q666) (q1270 : q48 = q18) (q1271 : q48 ≤ q15) (q1272 : q41 ≤ q7) (q1273 : 0 < q18) => have q1280 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1269 :);
       have q1281 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1279 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q1277 _ q702 q41 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q1276 _ _ q41
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q704 q716 q1275 q41 (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q41)))) q1280 :); have q1286 := (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q1270 :);
       have q1287 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 _ _ q702 q18 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q150 _ _ q18
       (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q18))) q1285 q1286 :); have q1288 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1285 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 36 q702 _ _ q15
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 36 q91 _ q701 q15 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 36 q15))) q1271 :); have q1289 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1287 q1288 :);
       have q1290 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q1281 q1289 :); have q1299 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1295 q1298 q1272 :);
       have q1305 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1301 q1304 q1273 :); have q1315 := (fun (q1274 : q7 ≤ OAI.NumberTheory.HeckeWeil.Money.scale 64 q15) =>
       have q1311 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q1306 q1310 q1274 :); have q1312 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q1305 q1311 :);
       have q1313 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1299 q1312 :); have q1314 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1290 q1313 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1314 :) :);
       (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q1315 :)
     have q1318 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1317 q99 q156 q333 q348 q264
     have q1319 := OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLt _ (OAI.NumberTheory.HeckeWeil.Money.scale 64 q15) _ (@OAI.NumberTheory.HeckeWeil.Money.Bridge.dyadic _ q15 _ q380 6) _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q7) q694 q1318
     have q1320 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q1266 q1268 q1319
     have q1326 := fun (q1 : ¬q2 ≤ 2 * ParamV.P u) => have q278 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le q2 _ q2 q5
       (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q2) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q180 q213)) q1) :); have q279 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q271 q277 q278 :);
       have q299 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q279 q298 :); have q300 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q266 q299 :); have q301 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q221 q300 :);
       have q302 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q138 q301 :); have q358 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q217 q278 :);
       have q359 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q354 q357 q358 :); have q367 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q359 q366 :); have q368 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q349 q367 :);
       have q369 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q336 q368 :); have q624 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q623 q278 :); have q625 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _
       (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q2) 1 q624 :); have q626 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q615 q620 q625 :); have q627 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q594 q626 :);
       have q628 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q395 q627 :); have q1251 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.tangent _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right q2) 2 q624 :);
       have q1252 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1250 q625 q1251 q264 q358 q218 q348 q186 q333 q156 q324 OAI.NumberTheory.HeckeWeil.Money.LogConst.upper log_one q99 :);
       have q1253 := (OAI.NumberTheory.HeckeWeil.Money.protectCut _ q1017 q72 (log_exp (ParamV.P u)) q99 log_one q156 q186 q218 q278 q324 q333 q348 q358 q264 q593 q625 q1252 :);
       have q1254 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ (OAI.NumberTheory.HeckeWeil.Money.Bridge.right 1) _ (OAI.NumberTheory.HeckeWeil.Money.scale 4 (log
       (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q768 OAI.NumberTheory.HeckeWeil.Money.DB.onePos q1253 :); have q1255 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _
       (@OAI.NumberTheory.HeckeWeil.Money.payLeft 54785461074271092617603311796514682044416 _ _ q650 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 54785461074271092617603311796514682044416 _ q632 q62 _
       (@OAI.NumberTheory.HeckeWeil.Money.payRight 54785461074271092617603311796514682044416 q22 q374 q631 _ q128))) q766 q1254 :); have q1321 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q1255 q1320 :);
       have q1322 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q753 q1321 :); have q1323 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q628 q1322 :); have q1324 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q369 q1323 :);
       have q1325 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q302 q1324 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q1325 :)
     exact Classical.byContradiction q1326)

lemma timing (hg : 0 < g) (S : Finset Nat.Primes) {P : ParamV → Prop} (h : ∀ᶠ u in largeV g, P u) :
    ∀ᶠ m in atTop, ∃ u, P u ∧ ∃ p, Timing S u p m := by
  have hout : ∀ᶠ u in largeV g, ∀ p ∈ S, log p.val < u.P := by
    rw [eventually_all_finset]
    exact fun _ _ => ParamV.tendsto_P.eventually (eventually_gt_atTop _)
  filter_upwards [dyadic hg (h.and hout), eventually_gt_atTop 0] with m hm hpos
  obtain ⟨u, ⟨hu, hout⟩, hl, hh⟩ := hm
  obtain ⟨p, hlo, hhi⟩ := pick_prime u
  exact ⟨u, hu, p, fun h => (hout p h).not_ge hlo, hlo, hhi,
    by (set_option backward.isDefEq.respectTransparency false in
        let q2 := log (ParamV.P u)
        have q3 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 101 q2
        let q4 : ℝ := Nat.cast (Param.r u.base)
        let q5 := log q4
        let q6 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q5
        have q7 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q6 _ q3
        let q8 : ℝ := Nat.cast u.base.t
        let q9 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) * q8
        let q10 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 q9
        let q11 := log (log (Nat.cast p.val))
        let q12 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q11
        let q13 := q10 + q12
        let q14 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q13
        have q15 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q14 _ q7
        let q16 := log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * ParamV.P u)
        let q17 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q16
        let q18 := ParamV.P u ^ 101
        let q19 := log q18
        let q20 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q18))
        let q21 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q19 + q20
        let q22 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (log (Nat.cast m)))
        let q23 := OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q8))
        let q24 := OAI.NumberTheory.HeckeWeil.Money.scale 100 (log (q4 ^ 100)) + q23
        let q25 := q22 + q24
        let q26 := q17 + q21 + q25
        have q27 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q26 _ q15
        let q28 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q2 + q6 + q14
        let q29 := OAI.NumberTheory.HeckeWeil.Money.scale 101 q2 + q6
        let q30 := q29 + q14
        have q31 := OAI.NumberTheory.HeckeWeil.Money.payScale 1 101 (q28 + q26) (q30 + q26) q2 q27
        have q32 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q20 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q19)
        have q33 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q17 _ q32
        have q34 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ q33
        have q35 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q28 _ q34
        have q36 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog (ParamV.P u) 101
        have q37 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q31 q35 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q36)
        have q38 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q5
        have q39 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 0 q2) _ q38
        have q40 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q14 _ q39
        let q41 := OAI.NumberTheory.HeckeWeil.Money.scale 2 q19 + q20
        let q42 := q17 + q41
        let q43 := q42 + q25
        have q44 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q43 _ q40
        let q45 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q5
        let q46 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q2 + q45
        let q47 := q46 + q14
        have q48 := OAI.NumberTheory.HeckeWeil.Money.payScale 100 100 (q47 + q43) (q28 + q43) q5 q44
        have q49 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q42 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q24 _ q22 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ q23 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 _)))
        have q50 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q47 _ q49
        have q51 := OAI.NumberTheory.HeckeWeil.Money.DB.powLog q4 100
        have q52 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q48 q50 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q51)
        have q53 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q37 q52
        have q54 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 10000 q9
        let q55 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q9
        have q56 := OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q55 q10 q12 q9 q54
        have q57 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) _ q56
        have q58 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q46 _ q57
        let q59 := OAI.NumberTheory.HeckeWeil.Money.scale 200 (log (q4 ^ 100))
        let q60 := q22 + (q59 + q23)
        have q61 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q42 + q60) _ q58
        have q62 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q42 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q22 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q23 _ q59 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
        let q63 := q55 + q12
        let q64 := OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q63
        let q65 := q46 + q64
        have q66 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q65 _ q62
        have q67 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.ticomm q8 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q68 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pos 1 0
        have q69 := OAI.NumberTheory.HeckeWeil.Money.DB.rpLog _ _ _ q67 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q68)
        have q70 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q61 q66 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q69)
        let q71 := q22 + (q59 + OAI.NumberTheory.HeckeWeil.Money.scale 20000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 ^ q8)))
        have q72 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q71 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ q17 q41 q16 (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q16))
        have q73 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q65 _ q72
        let q74 := OAI.NumberTheory.HeckeWeil.Money.scale 0 q16
        let q75 := q74 + q41 + q71
        have q76 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q75 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q64 _ q46 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 _ _ q63 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
        have q77 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q45 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q2)
        have q78 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) + q63) _ q77
        have q79 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q75 _ q78
        have q80 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q76 q79
        have q81 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 (ParamV.P u)
        have q82 := OAI.NumberTheory.HeckeWeil.Money.DB.rpPos _ q8 q68
        have q83 := OAI.NumberTheory.HeckeWeil.Money.Translate.npow 2 u.base.t
        have q84 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q83 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN _ _)
          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ q8 q8 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)))
        have q85 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_eq _ _ _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) q84
        have q86 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q85 (Param.r_eq u.base)
        have q87 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q82 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q86)
        have q88 := OAI.NumberTheory.HeckeWeil.Money.DB.evenPos _ 100 q87
        have q89 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.X u) 100
        have q90 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ (HPow.hPow (β := ℝ) q4 (Nat.cast (OfNat.ofNat (nat_lit 100)))) _ q89 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ q4 q4 _ _ (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q4) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat q4 99))
        have q91 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (ParamV.P u)
        have q92 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q90 q91
        have q93 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q92 (@And.left _ _ (@ParamV.P_bounds u))
        have q94 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q88 q93
        have q95 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q81 q94
        have q96 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q95
        have q97 := OAI.NumberTheory.HeckeWeil.Money.weakenEq _ _ q96
        have q98 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q73 q80 q97
        have q99 := OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))
        have q100 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q63 _ q99
        let q101 := OAI.NumberTheory.HeckeWeil.Money.scale 1 q2 + q45
        have q102 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q101 _ q100
        let q103 := q74 + q21
        have q104 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q103 + q71) _ q102
        have q105 := OAI.NumberTheory.HeckeWeil.Money.payPlus _ _ _ _ _ _ q104 (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 _ q75 _ q19 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q103 _ q71 q19
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q21 q41 q74 q19 q32)))
        have q106 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q71 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q21 _ q74 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q20 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
        let q107 := q101 + q64
        have q108 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q107 _ q106
        have q109 := OAI.NumberTheory.HeckeWeil.Money.DB.scaleSame 1 0 q18
        have q110 := OAI.NumberTheory.HeckeWeil.Money.DB.oddSame (ParamV.P u) 50
        have q111 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q110 q94
        have q112 := OAI.NumberTheory.HeckeWeil.Money.DB.Same.pos q109 q111
        have q113 := OAI.NumberTheory.HeckeWeil.Money.DB.mulLogP _ _ q112
        have q114 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q105 q108 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q113)
        have q115 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q98 q114
        have q116 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q70 q115
        have q117 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q53 q116
        let q118 := q74 + (OAI.NumberTheory.HeckeWeil.Money.scale 1 q19 + OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0 * q18)))
        have q119 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q118 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ q22 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q23 _ q59 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 10000 10000 _)))
        have q120 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q107 _ q119
        have q121 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q82 (OAI.NumberTheory.HeckeWeil.Money.flipEq _ _ q86)
        have q122 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q120 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q107 _ _ q5 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 10000 q101 _ q64 q5
          (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 q45 q6 _ q5 q38))) q121
        have q123 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q118 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 100 q24 _ q22 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q59 q23 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 100 100 _)))
        have q124 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ (OAI.NumberTheory.HeckeWeil.Money.scale 1 q2 + q6 + q64) _ q123
        have q125 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q118 + q25) _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ q29 q64 q2 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 100 _ _ q6 q2
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 100 q2)))
        have q126 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q88 q93
        have q127 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q124 q125 q126
        have q128 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q25 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q21 _ q74 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q20 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
        let q129 := q29 + q64
        have q130 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q129 _ q128
        have q131 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q129 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q25 _ q103 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q22 _ q24 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
        have q132 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 1
        have q133 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN (ParamV.P u) 101
        have q134 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 100
        have q135 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HPow.hPow _ _ _ _ q91 q134
        have q136 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat (ParamV.P u) 100
        have q137 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q135 q136
        have q138 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q133 q137
        have q139 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ _ _ _ q132 q138
        have q140 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (log (Nat.cast m))
        have q141 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q139 q140
        have q142 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q141 hl
        have q143 := OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q112 q142
        have q144 := OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q130 q131 q143
        have q145 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q127 q144
        have q146 := OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q122 q145
        have q156 := fun (q147 : OAI.NumberTheory.HeckeWeil.Money.scale 6931 1 < OAI.NumberTheory.HeckeWeil.Money.scale 10000 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) (q148 : OAI.NumberTheory.HeckeWeil.Money.scale 10000
          (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0)) < OAI.NumberTheory.HeckeWeil.Money.scale 6932 1) => have q150 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 6931 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _)))
          (@OAI.NumberTheory.HeckeWeil.Money.payScale 6932 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69320000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 69320000 _))) q147 :);
          have q151 := (OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 10000 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 69310000 _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69330000 69310000 _))) (@OAI.NumberTheory.HeckeWeil.Money.payScale 6931 6932 _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 48045692 _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 48045692 _))) q148 :); have q154 := (fun (q149 : log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0) ≤ 0) => have q152 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q151
          (@OAI.NumberTheory.HeckeWeil.Money.payLe 10000 _ _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 10000 _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 69320000 10000 _))
          (@OAI.NumberTheory.HeckeWeil.Money.payZero 10000 _) q149) :); have q153 := (OAI.NumberTheory.HeckeWeil.Money.stepTT _ _ _ q150 q152 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q153 :) :);
          (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q154 :)
        have q157 := OAI.NumberTheory.HeckeWeil.Money.protectCut _ q156 OAI.NumberTheory.HeckeWeil.Money.LogConst.lower OAI.NumberTheory.HeckeWeil.Money.LogConst.upper
        have q158 := OAI.NumberTheory.HeckeWeil.Money.Translate.sciF 1 100
        have q159 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 0
        have q160 := @Nat.instAtLeastTwoHAddOfNat _ (@Nat.instNeZeroSucc 8)
        have q161 := OAI.NumberTheory.HeckeWeil.Money.Translate.rpowN 10 100
        have q162 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q161 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _
          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 9) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_nat 99)) (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rpnat _ 99)
          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp_pow 9 0 100 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999 0 rfl)))
        have q163 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ HMul.hMul _ 1 _ _ q159 q162
        have q164 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q163 (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.ti1' _)
        have q165 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.tr _ _ _ q158 q164
        have q166 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.co rexp _ _ q165
        have q167 := OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ q166 (OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr q8)
        have q168 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q167 (Param.t_big u.base)
        have q169 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ (@exp_pos _) q168
        have q170 := OAI.NumberTheory.HeckeWeil.Money.DB.mulPP _ _ q157 q169
        let q171 := q103 + (OAI.NumberTheory.HeckeWeil.Money.scale 2 (log (log (Nat.cast m))) + q24)
        have q172 := OAI.NumberTheory.HeckeWeil.Money.payZero 10000 (q129 + q171)
        have q173 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q29 _ q57
        have q174 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ q171 _ q173
        have q175 := OAI.NumberTheory.HeckeWeil.Money.payLt _ _ _ _ _ _ q172 q174 q170
        have q176 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q30 _ (@OAI.NumberTheory.HeckeWeil.Money.payRight 1 q25 _ q103 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q22 _ q24 _
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 _)))
        have q177 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q10 _ (OAI.NumberTheory.HeckeWeil.Money.payLeaf 1 1 q11)
        have q178 := OAI.NumberTheory.HeckeWeil.Money.payRight 1 q13 (q10 + OAI.NumberTheory.HeckeWeil.Money.scale 2 q11) (OAI.NumberTheory.HeckeWeil.Money.scale 1 (log (OAI.NumberTheory.HeckeWeil.Money.NormLemma.qp 1 0))) q11 q177
        have q179 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q29 _ q178
        have q180 := OAI.NumberTheory.HeckeWeil.Money.payLeft _ _ _ (q103 + q25) _ q179
        have q181 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (Nat.cast m))
        have q182 := OAI.NumberTheory.HeckeWeil.Money.Bridge.right (log (Nat.cast p.val))
        have q183 := OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q112 q142
        have q184 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast m)
        have q185 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_lt _ _ _ _ OAI.NumberTheory.HeckeWeil.Money.Translate.nzero q184
        have q186 := OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ q185 hpos
        have q187 := OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr (Nat.cast p.val)
        have q188 := OAI.NumberTheory.HeckeWeil.Money.Translate.n_le _ _ _ _ q187 q184
        have q194 := OAI.NumberTheory.HeckeWeil.Money.payRight _ _ _ q30 _ (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q103 _ q25 q16 (@OAI.NumberTheory.HeckeWeil.Money.payLeft 1 q74 q17 q21 q16
          (@OAI.NumberTheory.HeckeWeil.Money.payLeaf 0 1 q16)))
        have q202 := fun (q1 : ¬p.val ≤ m) => have q189 := (OAI.NumberTheory.HeckeWeil.Money.Translate.no _ _ q188 q1 :); have q190 := (OAI.NumberTheory.HeckeWeil.Money.refuteLe _ _ q189 :);
          have q191 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLt _ _ q186 q190 :); have q192 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.cmpLe _ _ _ q181 _ _ _ q182 q183 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q191) :);
          have q193 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q176 q180 q192 :); have q195 := (OAI.NumberTheory.HeckeWeil.Money.Bridge.pay _ _ _ q181 _ _ _ q182 q183 (OAI.NumberTheory.HeckeWeil.Money.relax _ _ q191) :);
          have q196 := (OAI.NumberTheory.HeckeWeil.Money.DB.logPosLe _ _ q195 (@OAI.NumberTheory.HeckeWeil.Money.Translate.yes _ _ (@OAI.NumberTheory.HeckeWeil.Money.Translate.r_le _ _ _ _ (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.rr _)
          (@OAI.NumberTheory.HeckeWeil.Money.NormLemma.co₂ _ _ _ _ _ q132 q91)) hhi) :); have q197 := (OAI.NumberTheory.HeckeWeil.Money.payLe _ _ _ _ _ _ q180 q194 q196 :);
          have q198 := (OAI.NumberTheory.HeckeWeil.Money.stepLL _ _ _ q193 q197 :); have q199 := (OAI.NumberTheory.HeckeWeil.Money.stepTL _ _ _ q175 q198 :); have q200 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q146 q199 :);
          have q201 := (OAI.NumberTheory.HeckeWeil.Money.stepLT _ _ _ q117 q200 :); (OAI.NumberTheory.HeckeWeil.Money.crash _ q201 :)
        exact Classical.byContradiction q202), hl, hh⟩

/-! ## Binary cube and scale weights -/

/-- One switch request. -/
structure Job (u : ParamV) where
  edge : Fin u.d → ℤ
  valid : IsEdgeV edge
  τ : u.Γ

variable {u : ParamV}

instance : Finite (Job u) := by
  let f (j : Job u) : {e // IsEdgeV (u := u) e} × u.Γ := (⟨_, j.valid⟩, j.τ)
  have : {e | IsEdgeV (u := u) e}.Finite :=
    (Set.Finite.pi' (fun _ => Set.finite_Icc (-1:ℤ) 1)).subset fun _ h i => abs_le.mp (h.1 i)
  have : Finite {e // IsEdgeV (u := u) e} := this.to_subtype
  exact Finite.of_injective f (by rintro ⟨⟩ ⟨⟩; simp [f])

def bitWeight (i : Fin u.d) : ℤ := 2 ^ (i : ℕ)

def Job.weight (j : Job u) : ℤ := ∑ i, j.edge i * bitWeight i

/-- All requests made up front. -/
abbrev Requests (u : ParamV) := Fin u.d ⊕ Job u

def scale : Requests u → ℤ := Sum.elim bitWeight Job.weight

private lemma edge_scale (e) (he : IsEdgeV (u := u) e) :
    (∑ i, e i * bitWeight i) ≠ 0 ∧ |∑ i, e i * bitWeight i| < 2 ^ u.d := by
  have digits (i) : ∃ a b : Fin 2, e i = (a:ℤ) - b := by
    have := abs_le.mp (he.1 i)
    exact ⟨⟨(e i).toNat, by omega⟩, ⟨(-e i).toNat, by omega⟩, by simp⟩
  choose a b hab using digits

  have ne : a ≠ b := fun h => he.2 (funext fun i => by rw [hab, h, sub_self]; rfl)
  rw [show (∑ i, e i * bitWeight i) =
      (finFunctionFinEquiv a : ℤ) - (finFunctionFinEquiv b : ℤ) by
    rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply]
    simp [hab, bitWeight, sub_mul, Finset.sum_sub_distrib]]
  have : (↑(2 ^ u.d : ℕ) : ℤ) = 2 ^ u.d := by push_cast; rfl
  have := finFunctionFinEquiv.injective.ne ne
  rw [abs_lt]
  omega

lemma scale_bounds (i : Requests u) : scale i ≠ 0 ∧ |scale i| < 2 ^ u.d := by
  cases i with
  | inl i =>
    unfold scale
    rw [Sum.elim_inl, bitWeight, abs_of_pos (by positivity)]
    exact ⟨by positivity, pow_lt_pow_right₀ (by decide) i.isLt⟩
  | inr j => exact edge_scale j.edge j.valid

end SAV.Bridge
