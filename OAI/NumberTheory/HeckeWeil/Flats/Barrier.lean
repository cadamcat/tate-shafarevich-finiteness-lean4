-- Changed: calls of custom tactics and syntax are replaced by the proof terms they produced.
module
public import OAI.NumberTheory.HeckeWeil.Flats.Barrier.Obstruction
public import OAI.NumberTheory.HeckeWeil.Flats.Goal
public import OAI.NumberTheory.HeckeWeil.T.Exact.Exists
public import OAI.NumberTheory.HeckeWeil.T.Parity.Correction

/-!
# Closing barrier for the flats induction

This gives the obstruction input on the price side of the ROB
self-simulation contradiction. It uses our proof of arithmetic pricing
(up through T.Parity.Correction) on ℚ in the induction dimension.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.HeckeWeil.Flats.Barrier

open OAI.NumberTheory.Transcendence Arith OAI.NumberTheory.HeckeWeil.T
open Filter
open scoped Classical

private def loc (v : Place ℚ) : T.Coeff v where
  F := v.Completion
  emb := algebraMap ℚ _
  isom := v.norm_algebraMap
  ultra := v.isUltrametricDist

private lemma save {k n E d m s : ℕ} (h : E ≤ n + d) (pos : 0 < E)
    (l : E * (2 * k * d + 3 * (4 * k + 2)) + (m + k * n) ≤ E * s) :
    ((2 * k * E : ℕ) : ℝ) - s + (E : ℝ)⁻¹ * (m + k * n) ≤ 2 * k * n - 3 * (4 * k + 2) := by
  have hh : E * (2 * k * E) ≤ E * (2 * k * (n + d)) := by gcongr
  rw [inv_mul_eq_div, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  push_cast
  rify at hh l
  linarith

private lemma acc {k n E z : ℕ} (pos : 0 < E)
    (l : E * (3 * (4 * k + 2)) + k * n ≤ z) :
    3 * (4 * k + 2) ≤ (E : ℝ)⁻¹ * (z - k * n) := by
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
  rify at l
  linarith

set_option maxHeartbeats 4000000 in
/-- In a dimension with flatness, no cheap trip (already at each scale). -/
theorem no_trip (c : Scale) (flat : Euc.Flat c.k) : ¬c.Trip := by
  have : NeZero c.k := ⟨(Nat.zero_lt_of_lt c.k_lower).ne'⟩
  obtain ⟨H, h⟩ := anchor_exists (E := Point c.k) (K := ℚ) flat
  have pos : 0 < c.E := by (set_option backward.isDefEq.respectTransparency false in
                            have q2 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                            let q3 := Oom.V c.S
                            have q4 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
                              (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) rfl
                            have q5 := Oom.fuse_cancel _ _ _ _ _ _ q4 (Oom.L 0) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q6 := Oom.fuse_both _ _ _ _ _ _ q5 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            let q8 := Oom.V (shield 1000000000000000000 * c.dS)
                            have q10 := fun (q7 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q3 (Oom.dot (Int.negSucc 0) q8 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
                              (@Oom.Order.step _ _ q8 q3 _ _ rfl) q7)
                            have q11 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                            have q12 := Oom.fuse_left _ _ _ _ _ _ q11 q8 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q13 := Oom.fuse_cancel _ _ _ _ _ _ q12 q3 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q14 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                            have q15 := Oom.fuse_both _ _ _ _ _ _ q13 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q14
                            have q16 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                            have q17 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                            have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q8 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q19 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q14
                            let q21 := Oom.V (shield 1000000000000000000 * c.R)
                            have q23 := fun (q20 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q21 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c)
                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q21 _ _ _ rfl) q20)
                            let q25 := Oom.V (shield 1000000000000000000 * c.R0)
                            have q27 := fun (q24 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q25 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c)
                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q25 _ _ _ rfl) q24)
                            have q28 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q29 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                            let q31 := Oom.V (shield 1000000000000000000 * c.M)
                            have q33 := fun (q30 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) q31 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R0_lower c)
                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q31 _ _ _ rfl) q30)
                            have q34 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.M) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q35 := Oom.fuse_both _ _ _ _ _ _ q34 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                            have q38 := fun (q36 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.M) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                              (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q36)
                            have q39 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                            have q40 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q39)
                            have q41 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q42 := Oom.fuse_both _ _ _ _ _ _ q41 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                            have q43 := Oom.fuse_pos _ _ _ _ _ _ q42 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q40
                            have q44 := Oom.fuse_left _ _ _ _ _ _ q11 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q45 := Oom.fuse_cancel _ _ _ _ _ _ q44 (Oom.V c.M) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q46 := Oom.fuse_both _ _ _ _ _ _ q45 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                            have q47 := Oom.fuse_neg _ _ _ _ _ _ q46 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q43
                            have q48 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q38 q47)
                            have q49 := Oom.fuse_pos _ _ _ _ _ _ q35 rfl rfl rfl true _ Oom.miss_zero q48
                            have q50 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.M) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                            have q51 := Oom.fuse_cancel _ _ _ _ _ _ q50 q31 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q52 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000)
                            have q53 := Oom.fuse_both _ _ _ _ _ _ q51 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) q52
                            have q54 := Oom.fuse_neg _ _ _ _ _ _ q53 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q49
                            have q55 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q31 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.M) Oom.dotZ)))) _
                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q54
                            have q56 := Oom.fuse_cancel _ _ _ _ _ _ q2 q31 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q57 := Oom.fuse_both _ _ _ _ _ _ q56 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 0) rfl
                            have q58 := Oom.fuse_pos _ _ _ _ _ _ q57 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q55)
                            have q59 := Oom.fuse_left _ _ _ _ _ _ q11 q31 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q60 := Oom.fuse_cancel _ _ _ _ _ _ q59 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q61 := Oom.fuse_both _ _ _ _ _ _ q60 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q52
                            have q62 := Oom.fuse_neg _ _ _ _ _ _ q61 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q58
                            have q63 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q33 q62)
                            have q64 := Oom.fuse_pos _ _ _ _ _ _ q29 rfl rfl rfl true _ Oom.miss_zero q63
                            have q65 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                            have q66 := Oom.fuse_cancel _ _ _ _ _ _ q65 q25 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q67 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                            have q68 := Oom.fuse_both _ _ _ _ _ _ q66 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) q67
                            have q69 := Oom.fuse_neg _ _ _ _ _ _ q68 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q64
                            have q70 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q25 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q69
                            have q71 := Oom.fuse_cancel _ _ _ _ _ _ q2 q25 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q72 := Oom.fuse_both _ _ _ _ _ _ q71 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                            have q73 := Oom.fuse_pos _ _ _ _ _ _ q72 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q70)
                            have q74 := Oom.fuse_left _ _ _ _ _ _ q11 q25 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q67
                            have q77 := Oom.fuse_neg _ _ _ _ _ _ q76 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q73
                            have q78 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q27 q77)
                            have q79 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                            have q81 := Oom.fuse_pos _ _ _ _ _ _ q80 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q78
                            have q82 := Oom.fuse_left _ _ _ _ _ _ q16 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                            have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 q21 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q84 := @Eq.refl ℤ (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                            have q85 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000) q84
                            have q86 := Oom.fuse_neg _ _ _ _ _ _ q85 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q81
                            have q87 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q21 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q86
                            have q88 := Oom.fuse_cancel _ _ _ _ _ _ q2 q21 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q89 := Oom.fuse_both _ _ _ _ _ _ q88 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                              (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                            have q90 := Oom.fuse_pos _ _ _ _ _ _ q89 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q87)
                            have q91 := Oom.fuse_left _ _ _ _ _ _ q11 q21 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q92 := Oom.fuse_cancel _ _ _ _ _ _ q91 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q93 := Oom.fuse_both _ _ _ _ _ _ q92 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) q84
                            have q94 := Oom.fuse_neg _ _ _ _ _ _ q93 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q90
                            have q95 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q23 q94)
                            have q96 := Oom.fuse_cancel _ _ _ _ _ _ q2 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                              (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                            have q98 := Oom.fuse_pos _ _ _ _ _ _ q97 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q95
                            have q99 := Oom.fuse_neg _ _ _ _ _ _ q19 rfl rfl rfl false false q98
                            have q100 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q8 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (@shield_eq _)) q99
                            have q101 := Oom.fuse_cancel _ _ _ _ _ _ q2 q8 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q102 := Oom.fuse_both _ _ _ _ _ _ q101 Oom.dotU (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                              (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 0) rfl
                            have q103 := Oom.fuse_pos _ _ _ _ _ _ q102 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q100)
                            have q104 := Oom.fuse_neg _ _ _ _ _ _ q15 rfl rfl rfl false false q103
                            have q105 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q10 q104)
                            have q106 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996)
                              (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                            have q107 := Oom.fuse_cancel _ _ _ _ _ _ q106 q3 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q108 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                            have q109 := Oom.fuse_both _ _ _ _ _ _ q107 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q108
                            have q110 := Oom.fuse_pos _ _ _ _ _ _ q109 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q105
                            have q114 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
                              (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996) rfl
                            have q115 := Oom.fuse_left _ _ _ _ _ _ q114 (Oom.L c.E) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q116 := Oom.fuse_cancel _ _ _ _ _ _ q115 (Oom.L 0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q117 := Oom.fuse_both _ _ _ _ _ _ q116 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            let q119 := Oom.L (c.T * c.P)
                            have q121 := fun (q118 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.E) (Oom.dot (Int.negSucc 0) q119 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                              (Scale.E_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q119 _ _ _ rfl) q118)
                            have q126 := fun (q122 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q119 (Oom.dot (Int.negSucc 0) (Oom.L c.P) (Oom.dot (Int.negSucc 0) (Oom.L c.T) Oom.dotZ))))) (q123 : Oom.Miss false
                              (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.T) Oom.dotZ))) (q124 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.P) Oom.dotZ))) =>
                              Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q119 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q122) q123 q124
                            have q127 := Oom.fuse_left _ _ _ _ _ _ q114 (Oom.L c.T) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q128 := Oom.fuse_left _ _ _ _ _ _ q127 (Oom.L c.P) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q129 := Oom.fuse_cancel _ _ _ _ _ _ q128 q119 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q131 := Oom.fuse_both _ _ _ _ _ _ q2 q3 (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996)
                              (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                            have q132 := Oom.fuse_left _ _ _ _ _ _ q131 (Oom.L c.T) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q133 := Oom.fuse_cancel _ _ _ _ _ _ q132 (Oom.L c.P) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q134 := Oom.fuse_both _ _ _ _ _ _ q133 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            let q136 := Oom.L (2 ^ c.dT)
                            have q138 := fun (q135 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.T) (Oom.dot (Int.negSucc 0) q136 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                              (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q136 _ _ _ rfl) q135)
                            have q139 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                            have q140 := Oom.fuse_left _ _ _ _ _ _ q139 q136 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q141 := Oom.fuse_cancel _ _ _ _ _ _ q140 (Oom.L c.T) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q142 := Oom.fuse_both _ _ _ _ _ _ q141 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q143 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                            let q145 := Oom.V (shield 1000000000000000000 * c.dJ)
                            have q147 := fun (q144 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dT) (Oom.dot (Int.negSucc 0) q145 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c)
                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q145 _ _ _ rfl) q144)
                            have q148 := Oom.fuse_right _ _ _ _ _ _ q16 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                            have q149 := Oom.fuse_left _ _ _ _ _ _ q148 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                            have q150 := Oom.fuse_cancel _ _ _ _ _ _ q149 q145 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q151 := Oom.fuse_both _ _ _ _ _ _ q150 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            let q153 := Oom.V (shield 1000000000000000000 * c.dp)
                            have q155 := fun (q152 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) q153 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dJ_lower c)
                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q153 _ _ _ rfl) q152)
                            have q156 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                            have q157 := Oom.fuse_left _ _ _ _ _ _ q156 q153 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q158 := Oom.fuse_cancel _ _ _ _ _ _ q157 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q159 := Oom.fuse_both _ _ _ _ _ _ q158 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q160 := Oom.fuse_right _ _ _ _ _ _ q16 q3 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                            have q161 := Oom.fuse_left _ _ _ _ _ _ q160 (Oom.V c.dp) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                            have q162 := Oom.fuse_cancel _ _ _ _ _ _ q161 q153 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q163 := Oom.fuse_both _ _ _ _ _ _ q162 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q166 := fun (q164 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dp) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                              (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q164)
                            have q167 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                            have q168 := Oom.fuse_left _ _ _ _ _ _ q167 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q169 := Oom.fuse_cancel _ _ _ _ _ _ q168 (Oom.V c.dp) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q170 := Oom.fuse_both _ _ _ _ _ _ q169 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q171 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                            have q172 := Oom.fuse_cancel _ _ _ _ _ _ q171 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q173 := Oom.fuse_both _ _ _ _ _ _ q172 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q174 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q3 Oom.dotZ)))
                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                            have q175 := Oom.fuse_pos _ _ _ _ _ _ q173 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q174
                            have q176 := Oom.fuse_neg _ _ _ _ _ _ q170 rfl rfl rfl false false q175
                            have q177 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q166 q176)
                            have q178 := Oom.fuse_cancel _ _ _ _ _ _ q171 (Oom.V c.dp) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q179 := Oom.fuse_both _ _ _ _ _ _ q178 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q180 := Oom.fuse_pos _ _ _ _ _ _ q179 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q177
                            have q181 := Oom.fuse_neg _ _ _ _ _ _ q163 rfl rfl rfl false false q180
                            have q182 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q153 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dp) Oom.dotZ)))) _
                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q181
                            have q183 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                            have q184 := Oom.fuse_cancel _ _ _ _ _ _ q183 q153 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q185 := Oom.fuse_both _ _ _ _ _ _ q184 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q186 := Oom.fuse_pos _ _ _ _ _ _ q185 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q182)
                            have q187 := Oom.fuse_neg _ _ _ _ _ _ q159 rfl rfl rfl false false q186
                            have q188 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q155 q187)
                            have q189 := Oom.fuse_cancel _ _ _ _ _ _ q183 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q190 := Oom.fuse_both _ _ _ _ _ _ q189 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q191 := Oom.fuse_pos _ _ _ _ _ _ q190 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q188
                            have q192 := Oom.fuse_neg _ _ _ _ _ _ q151 rfl rfl rfl false false q191
                            have q193 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q145 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _
                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q192
                            have q194 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                            have q195 := Oom.fuse_cancel _ _ _ _ _ _ q194 q145 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q196 := Oom.fuse_both _ _ _ _ _ _ q195 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q197 := Oom.fuse_pos _ _ _ _ _ _ q196 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q193)
                            have q198 := Oom.fuse_left _ _ _ _ _ _ q139 q145 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q199 := Oom.fuse_cancel _ _ _ _ _ _ q198 (Oom.V c.dT) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q200 := Oom.fuse_both _ _ _ _ _ _ q199 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q201 := Oom.fuse_neg _ _ _ _ _ _ q200 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q197
                            have q202 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q147 q201)
                            have q203 := Oom.fuse_cancel _ _ _ _ _ _ q194 (Oom.V c.dT) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q205 := Oom.fuse_pos _ _ _ _ _ _ q204 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q202
                            have q206 := Oom.fuse_left _ _ _ _ _ _ q139 (Oom.V c.dT) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q207 := Oom.fuse_cancel _ _ _ _ _ _ q206 q136 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q209 := Oom.fuse_neg _ _ _ _ _ _ q208 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q205
                            have q210 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q136 (Oom.dot (Int.negSucc 0) (Oom.V c.dT) Oom.dotZ)))) _ q143 q209
                            have q211 := Oom.fuse_cancel _ _ _ _ _ _ q194 q136 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q213 := Oom.fuse_pos _ _ _ _ _ _ q212 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q210)
                            have q214 := Oom.fuse_neg _ _ _ _ _ _ q142 rfl rfl rfl false false q213
                            have q215 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q138 q214)
                            have q216 := Oom.fuse_cancel _ _ _ _ _ _ q194 (Oom.L c.T) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q217 := Oom.fuse_both _ _ _ _ _ _ q216 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q218 := Oom.fuse_pos _ _ _ _ _ _ q217 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q215
                            let q220 := 2 ^ c.h
                            let q221 := Oom.L (q220 * c.h / c.s ^ 4)
                            have q223 := fun (q219 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.P) (Oom.dot (Int.negSucc 0) q221 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _
                              (@Scale.P_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q221 _ _ _ rfl) q219)
                            have q224 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995)
                              (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) rfl
                            have q225 := Oom.fuse_left _ _ _ _ _ _ q224 q221 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 (Oom.L c.P) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q228 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                            have q229 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q228)
                            have q230 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q229)
                            have q231 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q228)
                            have q232 := Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul (Binary.pow c.h q228) q230) (Binary.pow 4 q231)
                            let q233 := Oom.L (q220 * c.h)
                            let q234 := Oom.L (c.s ^ 4)
                            have q235 := Oom.fuse_left _ _ _ _ _ _ q224 q234 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q236 := Oom.fuse_left _ _ _ _ _ _ q235 q233 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q237 := Oom.fuse_cancel _ _ _ _ _ _ q236 q221 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q238 := Oom.fuse_both _ _ _ _ _ _ q237 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q239 := Oom.fuse_both _ _ _ _ _ _ q2 q3 (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996)
                              (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) (Int.negSucc 3) rfl
                            have q240 := Oom.fuse_left _ _ _ _ _ _ q239 q234 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                            have q241 := Oom.fuse_cancel _ _ _ _ _ _ q240 q233 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q242 := Oom.fuse_both _ _ _ _ _ _ q241 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q243 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                            have q244 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                            have q245 := Oom.fuse_right _ _ _ _ _ _ q244 q3 (Int.ofNat 4) (Int.negSucc 0) rfl
                            let q246 := Oom.L c.s
                            have q247 := Oom.fuse_left _ _ _ _ _ _ q245 q246 (Int.ofNat 4) (Int.ofNat 1) rfl
                            have q248 := Oom.fuse_cancel _ _ _ _ _ _ q247 q234 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q249 := Oom.fuse_both _ _ _ _ _ _ q248 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q250 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                            have q251 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                            let q252 := Oom.L (2 ^ c.S)
                            have q253 := Oom.fuse_left _ _ _ _ _ _ q251 q252 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q254 := Oom.fuse_cancel _ _ _ _ _ _ q253 q246 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q255 := Oom.fuse_both _ _ _ _ _ _ q254 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q256 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q257 := Oom.fuse_cancel _ _ _ _ _ _ q256 q252 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q258 := Oom.fuse_both _ _ _ _ _ _ q257 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q259 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
                            have q260 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q252 (Oom.dot (Int.ofNat 1) q3 Oom.dotZ))) q259
                            have q261 := Oom.fuse_pos _ _ _ _ _ _ q258 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q260
                            have q262 := Oom.fuse_neg _ _ _ _ _ _ q255 rfl rfl rfl false false q261
                            have q263 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q246 (Oom.dot (Int.ofNat 1) q252 Oom.dotZ)))) _ q250 q262
                            have q264 := Oom.fuse_cancel _ _ _ _ _ _ q256 q246 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q265 := Oom.fuse_both _ _ _ _ _ _ q264 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q266 := Oom.fuse_pos _ _ _ _ _ _ q265 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q263)
                            have q267 := Oom.fuse_neg _ _ _ _ _ _ q249 rfl rfl rfl false false q266
                            have q268 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                            have q269 := Oom.fuse_cancel _ _ _ _ _ _ q268 q3 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q270 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                            have q271 := Oom.fuse_both _ _ _ _ _ _ q269 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q270
                            have q272 := Oom.fuse_pos _ _ _ _ _ _ q271 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q105
                            have q273 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.ofNat 4) (Int.negSucc 3) rfl
                            have q274 := Oom.fuse_cancel _ _ _ _ _ _ q273 q234 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q275 := Oom.fuse_both _ _ _ _ _ _ q274 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q276 := Oom.fuse_neg _ _ _ _ _ _ q275 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q272
                            let q277 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q234 Oom.dotZ)
                            have q278 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q234 (Oom.dot (Int.ofNat 4) q246 Oom.dotZ)))) (Oom.Miss false q277) _ q243 q267 q276
                            have q279 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.negSucc 3) (Int.ofNat 4) rfl
                            have q280 := Oom.fuse_cancel _ _ _ _ _ _ q279 q234 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q281 := Oom.fuse_both _ _ _ _ _ _ q280 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q282 := Oom.fuse_pos _ _ _ _ _ _ q281 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q278)
                            let q284 := Oom.dot (Int.negSucc 0) (Oom.L q220) Oom.dotZ
                            have q288 := fun (q283 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q233 (Oom.dot (Int.negSucc 0) (Oom.L c.h) q284)))) (q285 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q284))
                              (q286 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.h) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q233 _ _ _
                              (@Oom.Order.step _ _ _ _ _ q284 rfl) rfl) q283) q285 q286
                            have q289 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999)
                              (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000) rfl
                            have q290 := Oom.fuse_left _ _ _ _ _ _ q289 (Oom.L q220) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q291 := Oom.fuse_left _ _ _ _ _ _ q290 (Oom.L c.h) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q292 := Oom.fuse_cancel _ _ _ _ _ _ q291 q233 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q293 := Oom.fuse_both _ _ _ _ _ _ q292 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q294 := Oom.fuse_both _ _ _ _ _ _ q2 q3 (Int.ofNat 1000000000000000000000000000000000000000000000000010000000000000000000000) (Int.negSucc 9999999999999999999999)
                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                            have q295 := Oom.fuse_left _ _ _ _ _ _ q294 (Oom.L q220) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q296 := Oom.fuse_cancel _ _ _ _ _ _ q295 (Oom.L c.h) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q297 := Oom.fuse_both _ _ _ _ _ _ q296 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q298 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                            have q299 := Oom.fuse_left _ _ _ _ _ _ q298 (Oom.V c.h) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q300 := Oom.fuse_cancel _ _ _ _ _ _ q299 (Oom.L q220) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q301 := Oom.fuse_both _ _ _ _ _ _ q300 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            let q303 := Oom.V (shield 1000000000000000000 * c.dT)
                            have q305 := fun (q302 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.h) (Oom.dot (Int.negSucc 0) q303 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.h_lower c)
                              (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q303 _ _ _ rfl) q302)
                            have q306 := Oom.fuse_right _ _ _ _ _ _ q16 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                            have q307 := Oom.fuse_left _ _ _ _ _ _ q306 (Oom.V c.dT) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                            have q308 := Oom.fuse_cancel _ _ _ _ _ _ q307 q303 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q309 := Oom.fuse_both _ _ _ _ _ _ q308 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q310 := Oom.fuse_neg _ _ _ _ _ _ q309 rfl rfl rfl false false q205
                            have q311 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q303 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dT) Oom.dotZ)))) _
                              (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q310
                            have q312 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                              (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                            have q313 := Oom.fuse_cancel _ _ _ _ _ _ q312 q303 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q314 := Oom.fuse_both _ _ _ _ _ _ q313 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q315 := Oom.fuse_pos _ _ _ _ _ _ q314 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q311)
                            have q316 := Oom.fuse_left _ _ _ _ _ _ q298 q303 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q317 := Oom.fuse_cancel _ _ _ _ _ _ q316 (Oom.V c.h) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q318 := Oom.fuse_both _ _ _ _ _ _ q317 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q319 := Oom.fuse_neg _ _ _ _ _ _ q318 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q315
                            have q320 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q305 q319)
                            have q321 := Oom.fuse_cancel _ _ _ _ _ _ q312 (Oom.V c.h) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q322 := Oom.fuse_both _ _ _ _ _ _ q321 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q323 := Oom.fuse_pos _ _ _ _ _ _ q322 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q320
                            have q324 := Oom.fuse_neg _ _ _ _ _ _ q301 rfl rfl rfl false false q323
                            have q325 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q220) (Oom.dot (Int.negSucc 0) (Oom.V c.h) Oom.dotZ)))) _ (Oom.Laws.L_powTwo_lo _ _
                              (@Eq.refl ℕ q220)) q324
                            have q326 := Oom.fuse_cancel _ _ _ _ _ _ q312 (Oom.L q220) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q327 := Oom.fuse_both _ _ _ _ _ _ q326 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q328 := Oom.fuse_pos _ _ _ _ _ _ q327 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q325)
                            let q330 := Oom.L (c.p ^ shield 10000)
                            have q332 := fun (q329 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.h) (Oom.dot (Int.negSucc 0) q330 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                              (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q330 _ _ _ rfl) q329)
                            have q333 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 9999999999999999999999) (Int.ofNat 10000000000000000000000) rfl
                            have q334 := Oom.fuse_left _ _ _ _ _ _ q333 q330 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q335 := Oom.fuse_cancel _ _ _ _ _ _ q334 (Oom.L c.h) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q336 := Oom.fuse_both _ _ _ _ _ _ q335 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q337 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                            have q338 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                            have q339 := Oom.fuse_right _ _ _ _ _ _ q338 q3 (Int.negSucc 9999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                            have q340 := Oom.fuse_left _ _ _ _ _ _ q339 (Oom.L c.p) (Int.negSucc 9999) (Int.negSucc 0) rfl
                            have q341 := Oom.fuse_cancel _ _ _ _ _ _ q340 q330 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q342 := Oom.fuse_both _ _ _ _ _ _ q341 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q345 := fun (q343 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                              (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q343)
                            have q346 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                            have q347 := Oom.fuse_left _ _ _ _ _ _ q167 (Oom.V c.dp) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q348 := Oom.fuse_cancel _ _ _ _ _ _ q347 (Oom.L (2 ^ c.dp) :) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q349 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q350 := Oom.fuse_neg _ _ _ _ _ _ q349 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q180
                            have q351 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) (Oom.V c.dp) Oom.dotZ))) :) _ q346 q350
                            have q352 := Oom.fuse_cancel _ _ _ _ _ _ q171 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q354 := Oom.fuse_pos _ _ _ _ _ _ q353 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q351)
                            have q355 := Oom.fuse_left _ _ _ _ _ _ q167 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q356 := Oom.fuse_cancel _ _ _ _ _ _ q355 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q357 := Oom.fuse_both _ _ _ _ _ _ q356 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q358 := Oom.fuse_neg _ _ _ _ _ _ q357 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q354
                            have q359 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q345 q358)
                            have q360 := Oom.fuse_cancel _ _ _ _ _ _ q171 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q361 := Oom.fuse_both _ _ _ _ _ _ q360 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q362 := Oom.fuse_pos _ _ _ _ _ _ q361 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q359
                            have q363 := Oom.fuse_neg _ _ _ _ _ _ q342 rfl rfl rfl false false q362
                            have q364 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q330 (Oom.dot (Int.negSucc 9999) (Oom.L c.p) Oom.dotZ)))) _ q337 q363
                            have q365 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 10000000000000000000000) (Int.negSucc 9999999999999999999999) rfl
                            have q366 := Oom.fuse_cancel _ _ _ _ _ _ q365 q330 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q367 := Oom.fuse_both _ _ _ _ _ _ q366 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q368 := Oom.fuse_pos _ _ _ _ _ _ q367 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q364)
                            have q369 := Oom.fuse_neg _ _ _ _ _ _ q336 rfl rfl rfl false false q368
                            have q370 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q332 q369)
                            have q371 := Oom.fuse_pos _ _ _ _ _ _ q297 rfl rfl rfl true _ q328 q370
                            have q372 := Oom.fuse_neg _ _ _ _ _ _ q293 rfl rfl rfl false false q371
                            have q373 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                            have q374 := Oom.fuse_cancel _ _ _ _ _ _ q373 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q375 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                            have q376 := Oom.fuse_both _ _ _ _ _ _ q374 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q375
                            have q377 := Oom.fuse_pos _ _ _ _ _ _ q376 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q105
                            have q378 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                              (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                            have q379 := Oom.fuse_cancel _ _ _ _ _ _ q378 (Oom.L q220) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q380 := Oom.fuse_both _ _ _ _ _ _ q379 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q381 := Oom.fuse_pos _ _ _ _ _ _ q380 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q377 (Oom.FM.Forward.toHolds _ _ q325)
                            let q382 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q233 (Oom.dot (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999999) q3 Oom.dotZ))
                            have q383 := Oom.FM.Forward.constImp (Oom.Miss false q382) _ q381
                            have q384 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                            have q385 := Oom.fuse_cancel _ _ _ _ _ _ q384 q3 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q386 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                            have q387 := Oom.fuse_both _ _ _ _ _ _ q385 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q386
                            have q388 := Oom.fuse_pos _ _ _ _ _ _ q387 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q105
                            have q389 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 9999999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                            have q390 := Oom.fuse_cancel _ _ _ _ _ _ q389 (Oom.L c.h) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q391 := Oom.fuse_both _ _ _ _ _ _ q390 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q392 := Oom.fuse_pos _ _ _ _ _ _ q391 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q388 q370
                            have q393 := Oom.FM.Forward.constImp (Oom.Miss false q382) _ q392
                            have q394 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q288 q372 q383 q393)
                            have q395 := Oom.fuse_pos _ _ _ _ _ _ q242 rfl rfl rfl true _ q282 q394
                            have q396 := Oom.fuse_neg _ _ _ _ _ _ q238 rfl rfl rfl false false q395
                            have q397 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                            have q398 := Oom.fuse_right _ _ _ _ _ _ q244 q3 (Int.negSucc 3) (Int.ofNat 1) rfl
                            have q399 := Oom.fuse_left _ _ _ _ _ _ q398 q246 (Int.negSucc 3) (Int.negSucc 0) rfl
                            have q400 := Oom.fuse_cancel _ _ _ _ _ _ q399 q234 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q401 := Oom.fuse_both _ _ _ _ _ _ q400 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q404 := fun (q402 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q246 (Oom.dot (Int.negSucc 0) q252 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                              (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q252 q246 _ _ rfl) q402)
                            have q405 := Oom.fuse_right _ _ _ _ _ _ q11 q3 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q406 := Oom.fuse_left _ _ _ _ _ _ q405 q252 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q407 := Oom.fuse_cancel _ _ _ _ _ _ q406 q246 (Int.ofNat 1) (Int.ofNat 1) rfl
                            have q408 := Oom.fuse_both _ _ _ _ _ _ q407 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q409 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 1) (Int.negSucc 0) rfl
                            have q410 := Oom.fuse_cancel _ _ _ _ _ _ q409 q252 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q411 := Oom.fuse_both _ _ _ _ _ _ q410 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q412 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                            have q413 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q252 (Oom.dot (Int.negSucc 0) q3 Oom.dotZ))) q412
                            have q414 := Oom.fuse_pos _ _ _ _ _ _ q411 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q413
                            have q415 := Oom.fuse_neg _ _ _ _ _ _ q408 rfl rfl rfl false false q414
                            have q416 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q404 q415)
                            have q417 := Oom.fuse_cancel _ _ _ _ _ _ q409 q246 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q418 := Oom.fuse_both _ _ _ _ _ _ q417 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                            have q419 := Oom.fuse_pos _ _ _ _ _ _ q418 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q416
                            have q420 := Oom.fuse_neg _ _ _ _ _ _ q401 rfl rfl rfl false false q419
                            have q421 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q234 (Oom.dot (Int.negSucc 3) q246 Oom.dotZ)))) _ q397 q420
                            have q422 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 3) (Int.negSucc 3) rfl
                            have q423 := Oom.fuse_cancel _ _ _ _ _ _ q422 q234 (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q424 := Oom.fuse_both _ _ _ _ _ _ q423 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                            have q425 := Oom.fuse_pos _ _ _ _ _ _ q271 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q105
                            have q426 := Oom.fuse_pos _ _ _ _ _ _ q424 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q425 (Oom.FM.Forward.toHolds _ _ q421)
                            have q427 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q221 (Oom.dot
                              (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) q3 Oom.dotZ)))) _ q426
                            have q428 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q221 (Oom.dot (Int.negSucc 0) q233 (Oom.dot (Int.ofNat 1) q234 Oom.dotZ)))))
                              (Oom.Miss false q277) _ q232 q396 q427
                            have q429 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996)
                              (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
                            have q430 := Oom.fuse_cancel _ _ _ _ _ _ q429 q221 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q431 := Oom.fuse_both _ _ _ _ _ _ q430 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q432 := Oom.fuse_pos _ _ _ _ _ _ q431 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q428)
                            have q433 := Oom.fuse_neg _ _ _ _ _ _ q227 rfl rfl rfl false false q432
                            have q434 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q223 q433)
                            have q435 := Oom.fuse_pos _ _ _ _ _ _ q134 rfl rfl rfl true _ q218 q434
                            have q436 := Oom.fuse_neg _ _ _ _ _ _ q130 rfl rfl rfl false false q435
                            have q437 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000)
                              (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                            have q438 := Oom.fuse_cancel _ _ _ _ _ _ q437 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q439 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                            have q440 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q439
                            have q441 := Oom.fuse_pos _ _ _ _ _ _ q440 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q105
                            have q442 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                            have q443 := Oom.fuse_cancel _ _ _ _ _ _ q442 (Oom.L c.T) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q444 := Oom.fuse_both _ _ _ _ _ _ q443 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q445 := Oom.fuse_pos _ _ _ _ _ _ q444 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q441 q215
                            let q446 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q119 (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q3 Oom.dotZ))
                            have q447 := Oom.FM.Forward.constImp (Oom.Miss false q446) _ q445
                            have q448 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996)
                              (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                            have q449 := Oom.fuse_cancel _ _ _ _ _ _ q448 q3 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q450 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                            have q451 := Oom.fuse_both _ _ _ _ _ _ q449 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.negSucc 0) q450
                            have q452 := Oom.fuse_pos _ _ _ _ _ _ q451 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q105
                            have q453 := Oom.fuse_right _ _ _ _ _ _ q2 q3 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995)
                              (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) rfl
                            have q454 := Oom.fuse_cancel _ _ _ _ _ _ q453 (Oom.L c.P) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q455 := Oom.fuse_both _ _ _ _ _ _ q454 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                            have q456 := Oom.fuse_pos _ _ _ _ _ _ q455 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q452 q434
                            have q457 := Oom.FM.Forward.constImp (Oom.Miss false q446) _ q456
                            have q458 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q126 q436 q447 q457)
                            have q459 := Oom.fuse_cancel _ _ _ _ _ _ q2 q3 (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996)
                              (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) rfl
                            have q460 := Oom.fuse_cancel _ _ _ _ _ _ q459 q119 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q461 := Oom.fuse_both _ _ _ _ _ _ q460 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q462 := Oom.fuse_pos _ _ _ _ _ _ q461 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q458
                            have q463 := Oom.fuse_left _ _ _ _ _ _ q114 q119 (Int.negSucc 0) (Int.negSucc 0) rfl
                            have q464 := Oom.fuse_cancel _ _ _ _ _ _ q463 (Oom.L c.E) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                            have q465 := Oom.fuse_both _ _ _ _ _ _ q464 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q466 := Oom.fuse_neg _ _ _ _ _ _ q465 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q462
                            have q467 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q121 q466)
                            have q468 := Oom.fuse_cancel _ _ _ _ _ _ q459 (Oom.L c.E) (Int.negSucc 0) (Int.ofNat 1) rfl
                            have q469 := Oom.fuse_both _ _ _ _ _ _ q468 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                            have q470 := Oom.fuse_pos _ _ _ _ _ _ q469 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q467
                            have q471 := Oom.fuse_neg _ _ _ _ _ _ q117 rfl rfl rfl false false q470
                            have q474 := fun (q1 : Nat.le c.E 0) => have q113 := (fun (q111 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L 0) (Oom.dot (Int.negSucc 0) (Oom.L c.E) Oom.dotZ)))) =>
                              Oom.Laws.L_leRow _ _ q1 (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q111) :); have q472 := (Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q113 q471) :);
                              have q473 := (Oom.fuse_pos _ _ _ _ _ _ q6 rfl rfl rfl false _ q110 q472 :); (Oom.Laws.L_zeroRow _ rfl q473 :)
                            exact Nat.lt_of_not_ge q474)
  have ht : 0 < (c.E : ℝ)⁻¹ := by positivity
  obtain ⟨D⟩ := h.thermal loc ht (fun v _ => v.denseRange_algebraMap)
  rintro ⟨n, le, hE, A, _, hn, f, hnear, hf, ha⟩
  apply obstruction hn D f hnear hf ha
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast pos)
  · exact save hE pos (by (set_option backward.isDefEq.respectTransparency false in
                           let q2 := c.E / c.r ^ shield 900
                           let q3 := 2 * c.k * q2
                           let q4 := 3 * (4 * c.k + 2)
                           let q5 := q3 + q4
                           let q6 := c.E * q5
                           let q7 := c.E * c.s ^ shield 500
                           let q8 := q7 + c.k * n
                           let q9 := q6 + q8
                           let q11 := Oom.V c.M
                           let q12 := Oom.dot (Int.ofNat 1) q11 Oom.dotZ
                           let q13 := Oom.dot (Int.negSucc 999999999999999999) Oom.dotU q12
                           have q17 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                           have q18 := Oom.fuse_cancel _ _ _ _ _ _ q17 q11 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                             (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q19 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q20 := Oom.fuse_both _ _ _ _ _ _ q18 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q19
                           have q22 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999500000000000000000000000000000000000000)
                             (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499999999999999999999999999999999999999999999999999999999)
                           have q23 := Oom.fuse_cancel _ _ _ _ _ _ q22 q11 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499999999999999999999999999999999999999)
                             (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q24 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499999999999999999999999999999999999999999999999999999998)
                           have q25 := Oom.fuse_both _ _ _ _ _ _ q23 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q24
                           have q27 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999747999999999999999999999999999999999750000000000000000000000000000000000000)
                             (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999747999999999999999999999999999999999749999999999999999999999999999999999999999999999999999999)
                           have q28 := Oom.fuse_cancel _ _ _ _ _ _ q27 q11 (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999747999999999999999999999999999999999749999999999999999999999999999999999999)
                             (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q29 := @Eq.refl ℤ (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999747999999999999999999999999999999999749999999999999999999999999999999999999999999999999999998)
                           have q30 := Oom.fuse_both _ _ _ _ _ _ q28 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q29
                           have q32 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000)
                           have q33 := Oom.fuse_cancel _ _ _ _ _ _ q32 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q34 := Oom.fuse_both _ _ _ _ _ _ q33 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                           have q36 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499999999999999999999999999999999999999)
                             (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499999999999999999999999999999999999998999999999999999993)
                           have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q11 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499999999999999999999999999999999999998)
                             (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q38 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499999999999999999999999999999999999998999999999999999992)
                           have q39 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 7) (Int.negSucc 999999999999999999) (Int.negSucc 0) q38
                           have q41 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 133333333333333333333333333333333333333) (Int.ofNat 133333333333333333333333333333333333332999999999999999999)
                           have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 q11 (Int.negSucc 133333333333333333333333333333333333332) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q43 := @Eq.refl ℤ (Int.negSucc 133333333333333333333333333333333333332999999999999999998)
                           have q44 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 1) (Int.negSucc 999999999999999999) (Int.negSucc 0) q43
                           have q48 := fun (q10 : Oom.Miss false q13 → False) (q14 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q11 Oom.dotZ)) → Oom.Miss true (Oom.dot
                             (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499999999999999999999999999999999999999) q11 Oom.dotZ)) → Oom.Miss true (Oom.dot
                             (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999747999999999999999999999999999999999749999999999999999999999999999999999999) q11 Oom.dotZ)) → Oom.Miss true (Oom.dot
                             (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q11 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499999999999999999999999999999999999998) q11 Oom.dotZ)) → Oom.Miss true (Oom.dot
                             (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 133333333333333333333333333333333333332) q11 Oom.dotZ)) → False) => have q46 := (fun (q16 : Oom.Holds false q13) => have q21 := (Oom.fuse_pos _ _ _ _ _ _ q20
                             (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q16 :); have q26 := (Oom.fuse_pos _ _ _ _ _ _ q25 (@Eq.refl Bool true) (@Eq.refl Bool true)
                             (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q16 :); have q31 := (Oom.fuse_pos _ _ _ _ _ _ q30 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true
                             (Int.negSucc 0) rfl) q16 :); have q35 := (Oom.fuse_pos _ _ _ _ _ _ q34 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q16 :); have q40 := (Oom.fuse_pos _ _ _ _ _ _ q39 (@Eq.refl Bool true)
                             (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q16 :); have q45 := (Oom.fuse_pos _ _ _ _ _ _ q44 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _
                             (Oom.miss_neg true (Int.negSucc 0) rfl) q16 :); (q14 q21 q26 q31 q35 q40 q45 :) :); (Oom.pivot _ _ (fun (q15 : Oom.Miss false q13) => q10 q15) q46 :)
                           have q51 := fun (q49 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q11 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q11 _ _ rfl) q49)
                           have q52 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                           have q53 := Oom.fuse_left _ _ _ _ _ _ q52 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q54 := Oom.fuse_cancel _ _ _ _ _ _ q53 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q55 := Oom.fuse_both _ _ _ _ _ _ q54 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                           have q56 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                           have q57 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q56)
                           have q58 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                           have q59 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q60 := Oom.fuse_both _ _ _ _ _ _ q59 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                           have q61 := Oom.fuse_pos _ _ _ _ _ _ q60 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q57
                           have q62 := Oom.fuse_neg _ _ _ _ _ _ q55 rfl rfl rfl false false q61
                           let q64 := Oom.V c.R
                           let q65 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q64 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q11 Oom.dotZ))
                           let q67 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 399) q64 q12)
                           have q76 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000) (Int.ofNat 1)
                           have q77 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                           have q78 := Oom.fuse_right _ _ _ _ _ _ q76 q11 (Int.negSucc 999999999999999999999999999999999999)
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q77
                           have q79 := Oom.fuse_cancel _ _ _ _ _ _ q78 q64 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q80 := Oom.fuse_both _ _ _ _ _ _ q79 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q82 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999500) (Int.ofNat 1)
                           have q83 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499999999999999999999999999999999999999)
                           have q84 := Oom.fuse_right _ _ _ _ _ _ q82 q11 (Int.negSucc 999999999999999999999999999999999999)
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499999999999999999999999999999999999999) q83
                           have q85 := Oom.fuse_cancel _ _ _ _ _ _ q84 q64 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q86 := Oom.fuse_both _ _ _ _ _ _ q85 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q88 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999747999999999999999999999999999999999750) (Int.ofNat 1)
                           have q89 := @Eq.refl ℤ (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999747999999999999999999999999999999999749999999999999999999999999999999999999)
                           have q90 := Oom.fuse_right _ _ _ _ _ _ q88 q11 (Int.negSucc 999999999999999999999999999999999999)
                             (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999747999999999999999999999999999999999749999999999999999999999999999999999999) q89
                           have q91 := Oom.fuse_cancel _ _ _ _ _ _ q90 q64 (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999747999999999999999999999999999999999749) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q92 := Oom.fuse_both _ _ _ _ _ _ q91 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q94 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000)
                           have q95 := Oom.fuse_right _ _ _ _ _ _ q94 q11 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) rfl
                           have q96 := Oom.fuse_cancel _ _ _ _ _ _ q95 q64 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q97 := Oom.fuse_both _ _ _ _ _ _ q96 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q99 := Oom.fuse_both _ _ _ _ _ _ q82 q11 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999)
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499999999999999999999999999999999999998) rfl
                           have q100 := Oom.fuse_cancel _ _ _ _ _ _ q99 q64 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q101 := Oom.fuse_both _ _ _ _ _ _ q100 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                           have q103 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 400) (Int.ofNat 3)
                           have q104 := Oom.fuse_both _ _ _ _ _ _ q103 q11 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 133333333333333333333333333333333333332) rfl
                           have q105 := Oom.fuse_cancel _ _ _ _ _ _ q104 q64 (Int.negSucc 399) (Int.ofNat 1) rfl
                           have q106 := Oom.fuse_both _ _ _ _ _ _ q105 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 3))
                           have q110 := fun (q63 : Oom.Miss false q65 → False) (q66 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) q64 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499) q64 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999747999999999999999999999999999999999749) q64 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q64 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499) q64 q12)) → Oom.Miss true q67 → False) (q68 : Oom.Miss false (Oom.dot
                             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q11 Oom.dotZ)))
                             (q69 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499999999999999999999999999999999999999) q11 Oom.dotZ))) (q70 : Oom.Miss true (Oom.dot
                             (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999747999999999999999999999999999999999749999999999999999999999999999999999999) q11 Oom.dotZ)))
                             (q71 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q11 Oom.dotZ))) (q72 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499999999999999999999999999999999999998) q11 Oom.dotZ))) (q73 : Oom.Miss true (Oom.dot
                             (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 133333333333333333333333333333333333332) q11 Oom.dotZ))) => have q108 := (fun (q75 : Oom.Holds false q65) =>
                             have q81 := (Oom.fuse_pos _ _ _ _ _ _ q80 rfl rfl rfl false _ q68 q75 :); have q87 := (Oom.fuse_pos _ _ _ _ _ _ q86 rfl rfl rfl true _ q69 q75 :);
                             have q93 := (Oom.fuse_pos _ _ _ _ _ _ q92 rfl rfl rfl true _ q70 q75 :); have q98 := (Oom.fuse_pos _ _ _ _ _ _ q97 rfl rfl rfl true _ q71 q75 :); have q102 := (Oom.fuse_pos _ _ _ _ _ _ q101 (@Eq.refl Bool true)
                             (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q72 q75 :); have q107 := (Oom.fuse_pos _ _ _ _ _ _ q106 rfl rfl rfl true _ q73 q75 :); (q66 q81 q87 q93 q98 q102 q107 :) :);
                             (Oom.pivot _ _ (fun (q74 : Oom.Miss false q65) => q63 q74) q108 :)
                           let q112 := Oom.V (shield 1000000000000000000 * c.R0)
                           have q114 := fun (q111 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q64 (Oom.dot (Int.negSucc 0) q112 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
                             (@Oom.Order.step _ _ q112 q64 _ _ rfl) q111)
                           have q115 := Oom.fuse_right _ _ _ _ _ _ q52 q11 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                           have q116 := Oom.fuse_left _ _ _ _ _ _ q115 q112 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q117 := Oom.fuse_cancel _ _ _ _ _ _ q116 q64 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q118 := Oom.fuse_both _ _ _ _ _ _ q117 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q119 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                           have q120 := Oom.fuse_right _ _ _ _ _ _ q119 q11 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                           have q121 := Oom.fuse_left _ _ _ _ _ _ q120 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                           have q122 := Oom.fuse_cancel _ _ _ _ _ _ q121 q112 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q123 := Oom.fuse_both _ _ _ _ _ _ q122 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q126 := fun (q124 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.M)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                             (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q124)
                           have q127 := Oom.fuse_right _ _ _ _ _ _ q52 q11 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                           have q128 := Oom.fuse_left _ _ _ _ _ _ q127 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q129 := Oom.fuse_cancel _ _ _ _ _ _ q128 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q130 := Oom.fuse_both _ _ _ _ _ _ q129 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q131 := Oom.fuse_cancel _ _ _ _ _ _ q58 q11 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                           have q132 := Oom.fuse_cancel _ _ _ _ _ _ q131 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q134 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot (Int.negSucc 999999999999999999) q11 Oom.dotZ)))
                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                           have q135 := Oom.fuse_pos _ _ _ _ _ _ q133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q134
                           have q136 := Oom.fuse_neg _ _ _ _ _ _ q130 rfl rfl rfl false false q135
                           have q137 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q126 q136)
                           have q138 := Oom.fuse_cancel _ _ _ _ _ _ q131 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q139 := Oom.fuse_both _ _ _ _ _ _ q138 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q140 := Oom.fuse_pos _ _ _ _ _ _ q139 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q137
                           have q141 := Oom.fuse_neg _ _ _ _ _ _ q123 rfl rfl rfl false false q140
                           have q142 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q112 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q141
                           have q143 := Oom.fuse_cancel _ _ _ _ _ _ q58 q11 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                           have q144 := Oom.fuse_cancel _ _ _ _ _ _ q143 q112 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q145 := Oom.fuse_both _ _ _ _ _ _ q144 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q146 := Oom.fuse_pos _ _ _ _ _ _ q145 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q142)
                           have q147 := Oom.fuse_neg _ _ _ _ _ _ q118 rfl rfl rfl false false q146
                           let q149 := Oom.V c.S
                           let q150 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q149 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q64 Oom.dotZ))
                           let q152 := Oom.dot (Int.ofNat 500) q64 Oom.dotZ
                           let q153 := Oom.dot (Int.ofNat 250) q64 Oom.dotZ
                           let q154 := Oom.dot (Int.ofNat 500) q64 q12
                           have q163 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                           have q164 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999)
                           have q165 := Oom.fuse_right _ _ _ _ _ _ q163 q64 (Int.negSucc 999999999999999999999999999999999999)
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) q164
                           have q166 := Oom.fuse_cancel _ _ _ _ _ _ q165 q149 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q167 := Oom.fuse_both _ _ _ _ _ _ q166 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q169 := Oom.fuse_both _ _ _ _ _ _ q163 q64 (Int.ofNat 500) (Int.negSucc 999999999999999999999999999999999999)
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499) rfl
                           have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q149 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q173 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999748) (Int.ofNat 1)
                           have q174 := @Eq.refl ℤ (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999747999999999999999999999999999999999749)
                           have q175 := Oom.fuse_both _ _ _ _ _ _ q173 q64 (Int.ofNat 250) (Int.negSucc 999999999999999999999999999999999999)
                             (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999747999999999999999999999999999999999749) q174
                           have q176 := Oom.fuse_cancel _ _ _ _ _ _ q175 q149 (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999747) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q177 := Oom.fuse_both _ _ _ _ _ _ q176 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q179 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999998)
                             (Int.ofNat 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999999875)
                           have q180 := @Eq.refl ℤ (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997999999999999999999999999999999999874)
                           have q181 := Oom.fuse_both _ _ _ _ _ _ q179 q64 (Int.ofNat 125) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q180
                           have q182 := Oom.fuse_cancel _ _ _ _ _ _ q181 q149 (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q183 := Oom.fuse_both _ _ _ _ _ _ q182 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q185 := Oom.fuse_left _ _ _ _ _ _ q163 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q186 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499)
                           have q187 := Oom.fuse_both _ _ _ _ _ _ q185 q64 (Int.ofNat 500) (Int.negSucc 999999999999999999999999999999999999)
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499) q186
                           have q188 := Oom.fuse_cancel _ _ _ _ _ _ q187 q149 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q189 := Oom.fuse_both _ _ _ _ _ _ q188 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                           have q193 := fun (q148 : Oom.Miss false q150 → False) (q151 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q149 Oom.dotZ)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q149 q152)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999747) q149 q153)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                             (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997) q149 (Oom.dot (Int.ofNat 125) q64 Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q149 q154)) → Oom.Miss true q67 → False) (q155 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) q64 Oom.dotZ))) (q156 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499) q64 Oom.dotZ))) (q157 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999747999999999999999999999999999999999749) q64 Oom.dotZ))) (q158 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q64 Oom.dotZ))) (q159 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999499) q64 q12))) (q160 : Oom.Miss true q67) => have q191 := (fun
                             (q162 : Oom.Holds false q150) => have q168 := (Oom.fuse_pos _ _ _ _ _ _ q167 rfl rfl rfl false _ q155 q162 :); have q172 := (Oom.fuse_pos _ _ _ _ _ _ q171 (@Eq.refl Bool true) (@Eq.refl Bool true)
                             (@Eq.refl Bool true) true _ q156 q162 :); have q178 := (Oom.fuse_pos _ _ _ _ _ _ q177 rfl rfl rfl true _ q157 q162 :); have q184 := (Oom.fuse_pos _ _ _ _ _ _ q183 rfl rfl rfl true _ q158 q162 :);
                             have q190 := (Oom.fuse_pos _ _ _ _ _ _ q189 rfl rfl rfl true _ q159 q162 :); (q151 q168 q172 q178 q184 q190 q160 :) :); (Oom.pivot _ _ (fun (q161 : Oom.Miss false q150) => q148 q161) q191 :)
                           let q195 := Oom.V (shield 1000000000000000000 * c.dS)
                           have q197 := fun (q194 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q149 (Oom.dot (Int.negSucc 0) q195 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
                             (@Oom.Order.step _ _ q195 q149 _ _ rfl) q194)
                           have q198 := Oom.fuse_right _ _ _ _ _ _ q52 q64 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                           have q199 := Oom.fuse_left _ _ _ _ _ _ q198 q195 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q200 := Oom.fuse_cancel _ _ _ _ _ _ q199 q149 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q201 := Oom.fuse_both _ _ _ _ _ _ q200 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q202 := Oom.fuse_right _ _ _ _ _ _ q119 q64 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                           have q203 := Oom.fuse_left _ _ _ _ _ _ q202 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                           have q204 := Oom.fuse_cancel _ _ _ _ _ _ q203 q195 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q205 := Oom.fuse_both _ _ _ _ _ _ q204 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q208 := fun (q206 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.R)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                             (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q206)
                           have q209 := Oom.fuse_right _ _ _ _ _ _ q52 q64 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                           have q210 := Oom.fuse_left _ _ _ _ _ _ q209 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q211 := Oom.fuse_cancel _ _ _ _ _ _ q210 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q212 := Oom.fuse_both _ _ _ _ _ _ q211 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q213 := Oom.fuse_cancel _ _ _ _ _ _ q58 q64 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                           have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 (Oom.V (shield 1000000000000000000 * c.R)) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q216 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.R)) (Oom.dot (Int.negSucc 999999999999999999) q64 Oom.dotZ)))
                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                           have q217 := Oom.fuse_pos _ _ _ _ _ _ q215 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q216
                           have q218 := Oom.fuse_neg _ _ _ _ _ _ q212 rfl rfl rfl false false q217
                           have q219 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q208 q218)
                           have q220 := Oom.fuse_cancel _ _ _ _ _ _ q213 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q221 := Oom.fuse_both _ _ _ _ _ _ q220 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q222 := Oom.fuse_pos _ _ _ _ _ _ q221 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q219
                           have q223 := Oom.fuse_neg _ _ _ _ _ _ q205 rfl rfl rfl false false q222
                           have q224 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q195 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q223
                           have q225 := Oom.fuse_cancel _ _ _ _ _ _ q58 q64 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                           have q226 := Oom.fuse_cancel _ _ _ _ _ _ q225 q195 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q227 := Oom.fuse_both _ _ _ _ _ _ q226 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q228 := Oom.fuse_pos _ _ _ _ _ _ q227 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q224)
                           have q229 := Oom.fuse_neg _ _ _ _ _ _ q201 rfl rfl rfl false false q228
                           let q231 := Oom.V c.dp
                           let q232 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q231 (Oom.dot (Int.negSucc 999999999999999999) q149 Oom.dotZ))
                           let q234 := Oom.dot (Int.ofNat 4) q149 q152
                           let q235 := Oom.dot (Int.ofNat 4) q149 q154
                           have q244 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1)
                           have q245 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
                           have q246 := Oom.fuse_both _ _ _ _ _ _ q244 q149 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q245
                           have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 q231 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q250 := Oom.fuse_left _ _ _ _ _ _ q244 q64 (Int.ofNat 500) (Int.ofNat 500) rfl
                           have q251 := Oom.fuse_both _ _ _ _ _ _ q250 q149 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q245
                           have q252 := Oom.fuse_cancel _ _ _ _ _ _ q251 q231 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q253 := Oom.fuse_both _ _ _ _ _ _ q252 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q255 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000500000000000000000000000000000005000) (Int.ofNat 1)
                           have q256 := Oom.fuse_left _ _ _ _ _ _ q255 q64 (Int.ofNat 250) (Int.ofNat 250) (@Eq.refl ℤ (Int.ofNat 250))
                           have q257 := @Eq.refl ℤ (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999747)
                           have q258 := Oom.fuse_both _ _ _ _ _ _ q256 q149 (Int.ofNat 252) (Int.negSucc 999999999999999999) (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999747) q257
                           have q259 := Oom.fuse_cancel _ _ _ _ _ _ q258 q231 (Int.negSucc 500000000000000000500000000000000000000000000000004999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q260 := Oom.fuse_both _ _ _ _ _ _ q259 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                           have q262 := Oom.fuse_left _ _ _ _ _ _ q255 q64 (Int.ofNat 125) (Int.ofNat 125) rfl
                           have q263 := @Eq.refl ℤ (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997)
                           have q264 := Oom.fuse_both _ _ _ _ _ _ q262 q149 (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997) q263
                           have q265 := Oom.fuse_cancel _ _ _ _ _ _ q264 q231 (Int.negSucc 500000000000000000500000000000000000000000000000004999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q266 := Oom.fuse_both _ _ _ _ _ _ q265 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q268 := Oom.fuse_left _ _ _ _ _ _ q244 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q269 := Oom.fuse_left _ _ _ _ _ _ q268 q64 (Int.ofNat 500) (Int.ofNat 500) (@Eq.refl ℤ (Int.ofNat 500))
                           have q270 := Oom.fuse_both _ _ _ _ _ _ q269 q149 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q245
                           have q271 := Oom.fuse_cancel _ _ _ _ _ _ q270 q231 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q272 := Oom.fuse_both _ _ _ _ _ _ q271 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
                           have q276 := fun (q230 : Oom.Miss false q232 → False) (q233 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999) q231 (Oom.dot
                             (Int.ofNat 4) q149 Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999) q231 q234)) → Oom.Miss true (Oom.dot
                             (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 500000000000000000500000000000000000000000000000004999) q231 (Oom.dot (Int.ofNat 252) q149 q153))) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                             (Int.negSucc 500000000000000000500000000000000000000000000000004999) q231 (Oom.dot (Int.ofNat 2) q149 (Oom.dot (Int.ofNat 125) q64 Oom.dotZ)))) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999) q231 q235)) → Oom.Miss true q67 → False) (q236 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q149 Oom.dotZ))) (q237 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q149 q152))) (q238 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999747) q149 q153))) (q239 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                             (Int.negSucc 500000000000000000500000000000000000000000000000004999999999999999999997) q149 (Oom.dot (Int.ofNat 125) q64 Oom.dotZ)))) (q240 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q149 q154))) (q241 : Oom.Miss true q67) => have q274 := (fun (q243 : Oom.Holds false q232) =>
                             have q249 := (Oom.fuse_pos _ _ _ _ _ _ q248 rfl rfl rfl false _ q236 q243 :); have q254 := (Oom.fuse_pos _ _ _ _ _ _ q253 rfl rfl rfl true _ q237 q243 :);
                             have q261 := (Oom.fuse_pos _ _ _ _ _ _ q260 rfl rfl rfl true _ q238 q243 :); have q267 := (Oom.fuse_pos _ _ _ _ _ _ q266 rfl rfl rfl true _ q239 q243 :);
                             have q273 := (Oom.fuse_pos _ _ _ _ _ _ q272 rfl rfl rfl true _ q240 q243 :); (q233 q249 q254 q261 q267 q273 q241 :) :); (Oom.pivot _ _ (fun (q242 : Oom.Miss false q232) => q230 q242) q274 :)
                           have q279 := fun (q277 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q231 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                             (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q231 _ _ rfl) q277)
                           have q280 := Oom.fuse_right _ _ _ _ _ _ q52 q149 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                           have q281 := Oom.fuse_left _ _ _ _ _ _ q280 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q282 := Oom.fuse_cancel _ _ _ _ _ _ q281 q231 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q283 := Oom.fuse_both _ _ _ _ _ _ q282 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q284 := Oom.fuse_cancel _ _ _ _ _ _ q58 q149 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                           have q285 := Oom.fuse_cancel _ _ _ _ _ _ q284 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q286 := Oom.fuse_both _ _ _ _ _ _ q285 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q287 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q149 Oom.dotZ)))
                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                           have q288 := Oom.fuse_pos _ _ _ _ _ _ q286 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q287
                           have q289 := Oom.fuse_neg _ _ _ _ _ _ q283 rfl rfl rfl false false q288
                           let q291 := Oom.V c.dT
                           let q292 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q291 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q231 Oom.dotZ))
                           let q294 := Oom.dot (Int.negSucc 9999) q231 (Oom.dot (Int.ofNat 4) q149 Oom.dotZ)
                           let q295 := Oom.dot (Int.negSucc 9999) q231 q234
                           let q296 := Oom.dot (Int.negSucc 9999) q231 (Oom.dot (Int.ofNat 504) q149 q152)
                           let q297 := Oom.dot (Int.negSucc 9999) q231 (Oom.dot (Int.ofNat 4) q149 q153)
                           let q298 := Oom.dot (Int.negSucc 9999) q231 q235
                           have q307 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
                           have q308 := Oom.fuse_left _ _ _ _ _ _ q307 q149 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q309 := Oom.fuse_both _ _ _ _ _ _ q308 q231 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                           have q310 := Oom.fuse_cancel _ _ _ _ _ _ q309 q291 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q311 := Oom.fuse_both _ _ _ _ _ _ q310 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q313 := Oom.fuse_left _ _ _ _ _ _ q307 q64 (Int.ofNat 500) (Int.ofNat 500) rfl
                           have q314 := Oom.fuse_left _ _ _ _ _ _ q313 q149 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q315 := Oom.fuse_both _ _ _ _ _ _ q314 q231 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                           have q316 := Oom.fuse_cancel _ _ _ _ _ _ q315 q291 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q317 := Oom.fuse_both _ _ _ _ _ _ q316 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                           have q319 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 2)
                           have q320 := Oom.fuse_left _ _ _ _ _ _ q319 q64 (Int.ofNat 500) (Int.ofNat 250) rfl
                           have q321 := Oom.fuse_left _ _ _ _ _ _ q320 q149 (Int.ofNat 504) (Int.ofNat 252) rfl
                           have q322 := Oom.fuse_both _ _ _ _ _ _ q321 q231 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 500000000000000000500000000000000000000000000000004999) rfl
                           have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q291 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                           have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 1) rfl
                           have q326 := Oom.fuse_left _ _ _ _ _ _ q319 q64 (Int.ofNat 250) (Int.ofNat 125) rfl
                           have q327 := Oom.fuse_left _ _ _ _ _ _ q326 q149 (Int.ofNat 4) (Int.ofNat 2) rfl
                           have q328 := Oom.fuse_both _ _ _ _ _ _ q327 q231 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 500000000000000000500000000000000000000000000000004999) rfl
                           have q329 := Oom.fuse_cancel _ _ _ _ _ _ q328 q291 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q330 := Oom.fuse_both _ _ _ _ _ _ q329 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q332 := Oom.fuse_left _ _ _ _ _ _ q307 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q333 := Oom.fuse_left _ _ _ _ _ _ q332 q64 (Int.ofNat 500) (Int.ofNat 500) rfl
                           have q334 := Oom.fuse_left _ _ _ _ _ _ q333 q149 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q335 := Oom.fuse_both _ _ _ _ _ _ q334 q231 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                           have q336 := Oom.fuse_cancel _ _ _ _ _ _ q335 q291 (Int.negSucc 1000000000000000000) (Int.ofNat 1) rfl
                           have q337 := Oom.fuse_both _ _ _ _ _ _ q336 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
                           have q341 := fun (q290 : Oom.Miss false q292 → False) (q293 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000) q291 q294)) → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU
                             (Oom.dot (Int.negSucc 1000000000000000000) q291 q295)) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000) q291 q296)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU
                             (Oom.dot (Int.negSucc 1000000000000000000) q291 q297)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000) q291 q298)) → Oom.Miss true q67 → False) (q299 : Oom.Miss false
                             (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999) q231 (Oom.dot (Int.ofNat 4) q149 Oom.dotZ)))) (q300 : Oom.Miss true (Oom.dot
                             (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999) q231 q234))) (q301 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.negSucc 500000000000000000500000000000000000000000000000004999) q231 (Oom.dot (Int.ofNat 252) q149 q153)))) (q302 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                             (Int.negSucc 500000000000000000500000000000000000000000000000004999) q231 (Oom.dot (Int.ofNat 2) q149 (Oom.dot (Int.ofNat 125) q64 Oom.dotZ))))) (q303 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000001000000000000000000000000000000009999) q231 q235))) (q304 : Oom.Miss true q67) => have q339 := (fun (q306 : Oom.Holds false q292) =>
                             have q312 := (Oom.fuse_pos _ _ _ _ _ _ q311 rfl rfl rfl false _ q299 q306 :); have q318 := (Oom.fuse_pos _ _ _ _ _ _ q317 rfl rfl rfl true _ q300 q306 :);
                             have q325 := (Oom.fuse_pos _ _ _ _ _ _ q324 rfl rfl rfl true _ q301 q306 :); have q331 := (Oom.fuse_pos _ _ _ _ _ _ q330 rfl rfl rfl true _ q302 q306 :);
                             have q338 := (Oom.fuse_pos _ _ _ _ _ _ q337 rfl rfl rfl true _ q303 q306 :); (q293 q312 q318 q325 q331 q338 q304 :) :); (Oom.pivot _ _ (fun (q305 : Oom.Miss false q292) => q290 q305) q339 :)
                           let q343 := Oom.V (shield 1000000000000000000 * c.dJ)
                           have q345 := fun (q342 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q291 (Oom.dot (Int.negSucc 0) q343 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _
                             (@Oom.Order.step _ _ q343 q291 _ _ rfl) q342)
                           have q346 := Oom.fuse_right _ _ _ _ _ _ q52 q231 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                           have q347 := Oom.fuse_left _ _ _ _ _ _ q346 q343 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q348 := Oom.fuse_cancel _ _ _ _ _ _ q347 q291 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q349 := Oom.fuse_both _ _ _ _ _ _ q348 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q350 := Oom.fuse_right _ _ _ _ _ _ q119 q231 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                           have q351 := Oom.fuse_left _ _ _ _ _ _ q350 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                           have q352 := Oom.fuse_cancel _ _ _ _ _ _ q351 q343 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q353 := Oom.fuse_both _ _ _ _ _ _ q352 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q356 := fun (q354 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                             (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q354)
                           have q357 := Oom.fuse_right _ _ _ _ _ _ q52 q231 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                           have q358 := Oom.fuse_left _ _ _ _ _ _ q357 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q359 := Oom.fuse_cancel _ _ _ _ _ _ q358 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q360 := Oom.fuse_both _ _ _ _ _ _ q359 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q361 := Oom.fuse_cancel _ _ _ _ _ _ q58 q231 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                           have q362 := Oom.fuse_cancel _ _ _ _ _ _ q361 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q363 := Oom.fuse_both _ _ _ _ _ _ q362 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q364 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q231 Oom.dotZ)))
                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                           have q365 := Oom.fuse_pos _ _ _ _ _ _ q363 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q364
                           have q366 := Oom.fuse_neg _ _ _ _ _ _ q360 rfl rfl rfl false false q365
                           have q367 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q356 q366)
                           have q368 := Oom.fuse_cancel _ _ _ _ _ _ q361 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q369 := Oom.fuse_both _ _ _ _ _ _ q368 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q370 := Oom.fuse_pos _ _ _ _ _ _ q369 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q367
                           have q371 := Oom.fuse_neg _ _ _ _ _ _ q353 rfl rfl rfl false false q370
                           have q372 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q343 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _
                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q371
                           have q373 := Oom.fuse_cancel _ _ _ _ _ _ q58 q231 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                           have q374 := Oom.fuse_cancel _ _ _ _ _ _ q373 q343 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q375 := Oom.fuse_both _ _ _ _ _ _ q374 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q376 := Oom.fuse_pos _ _ _ _ _ _ q375 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q372)
                           have q377 := Oom.fuse_neg _ _ _ _ _ _ q349 rfl rfl rfl false false q376
                           let q379 := Oom.V c.h
                           let q380 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q379 (Oom.dot (Int.negSucc 999999999999999999) q291 Oom.dotZ))
                           let q382 := Oom.dot (Int.negSucc 0) q379 (Oom.dot (Int.negSucc 0) q291 q294)
                           let q383 := Oom.dot (Int.negSucc 0) Oom.dotU q382
                           let q384 := Oom.dot (Int.negSucc 0) q379 (Oom.dot (Int.negSucc 0) q291 q295)
                           let q385 := Oom.dot (Int.ofNat 1) Oom.dotU q384
                           let q386 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q379 (Oom.dot (Int.negSucc 0) q291 q296))
                           let q387 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q379 (Oom.dot (Int.negSucc 0) q291 q297))
                           have q396 := Oom.fuse_left _ _ _ _ _ _ q58 q149 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q397 := Oom.fuse_left _ _ _ _ _ _ q396 q231 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           have q398 := Oom.fuse_both _ _ _ _ _ _ q397 q291 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                           have q399 := Oom.fuse_cancel _ _ _ _ _ _ q398 q379 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q400 := Oom.fuse_both _ _ _ _ _ _ q399 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q402 := Oom.fuse_left _ _ _ _ _ _ q58 q64 (Int.ofNat 500) (Int.ofNat 500) rfl
                           have q403 := Oom.fuse_left _ _ _ _ _ _ q402 q149 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q404 := Oom.fuse_left _ _ _ _ _ _ q403 q231 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           have q405 := Oom.fuse_both _ _ _ _ _ _ q404 q291 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                           have q406 := Oom.fuse_cancel _ _ _ _ _ _ q405 q379 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q407 := Oom.fuse_both _ _ _ _ _ _ q406 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                           have q409 := Oom.fuse_left _ _ _ _ _ _ q402 q149 (Int.ofNat 504) (Int.ofNat 504) rfl
                           have q410 := Oom.fuse_left _ _ _ _ _ _ q409 q231 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           have q411 := Oom.fuse_both _ _ _ _ _ _ q410 q291 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                           have q412 := Oom.fuse_cancel _ _ _ _ _ _ q411 q379 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q413 := Oom.fuse_both _ _ _ _ _ _ q412 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                           have q415 := Oom.fuse_left _ _ _ _ _ _ q58 q64 (Int.ofNat 250) (Int.ofNat 250) rfl
                           have q416 := Oom.fuse_left _ _ _ _ _ _ q415 q149 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q417 := Oom.fuse_left _ _ _ _ _ _ q416 q231 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           have q418 := Oom.fuse_both _ _ _ _ _ _ q417 q291 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) (@Eq.refl ℤ (Int.negSucc 1000000000000000000))
                           have q419 := Oom.fuse_cancel _ _ _ _ _ _ q418 q379 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q420 := Oom.fuse_both _ _ _ _ _ _ q419 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q422 := Oom.fuse_left _ _ _ _ _ _ q58 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q423 := Oom.fuse_left _ _ _ _ _ _ q422 q64 (Int.ofNat 500) (Int.ofNat 500) rfl
                           have q424 := Oom.fuse_left _ _ _ _ _ _ q423 q149 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q425 := Oom.fuse_left _ _ _ _ _ _ q424 q231 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           have q426 := Oom.fuse_both _ _ _ _ _ _ q425 q291 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                           have q427 := Oom.fuse_cancel _ _ _ _ _ _ q426 q379 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q428 := Oom.fuse_both _ _ _ _ _ _ q427 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
                           have q432 := fun (q378 : Oom.Miss false q380 → False) (q381 : Oom.Miss false q383 → Oom.Miss true q385 → Oom.Miss true q386 → Oom.Miss true q387 → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q379 (Oom.dot (Int.negSucc 0) q291 q298))) → Oom.Miss true q67 → False) (q388 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000) q291 q294)))
                             (q389 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000) q291 q295))) (q390 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                             (Int.negSucc 1000000000000000000) q291 q296))) (q391 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000) q291 q297))) (q392 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU
                             (Oom.dot (Int.negSucc 1000000000000000000) q291 q298))) (q393 : Oom.Miss true q67) => have q430 := (fun (q395 : Oom.Holds false q380) =>
                             have q401 := (Oom.fuse_pos _ _ _ _ _ _ q400 rfl rfl rfl false _ q388 q395 :); have q408 := (Oom.fuse_pos _ _ _ _ _ _ q407 rfl rfl rfl true _ q389 q395 :);
                             have q414 := (Oom.fuse_pos _ _ _ _ _ _ q413 rfl rfl rfl true _ q390 q395 :); have q421 := (Oom.fuse_pos _ _ _ _ _ _ q420 rfl rfl rfl true _ q391 q395 :);
                             have q429 := (Oom.fuse_pos _ _ _ _ _ _ q428 rfl rfl rfl true _ q392 q395 :); (q381 q401 q408 q414 q421 q429 q393 :) :); (Oom.pivot _ _ (fun (q394 : Oom.Miss false q380) => q378 q394) q430 :)
                           have q435 := fun (q433 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q379 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dT)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                             (Scale.h_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q379 _ _ rfl) q433)
                           have q436 := Oom.fuse_right _ _ _ _ _ _ q52 q291 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                           have q437 := Oom.fuse_left _ _ _ _ _ _ q436 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q438 := Oom.fuse_cancel _ _ _ _ _ _ q437 q379 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q439 := Oom.fuse_both _ _ _ _ _ _ q438 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q440 := Oom.fuse_cancel _ _ _ _ _ _ q58 q291 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                           have q441 := Oom.fuse_cancel _ _ _ _ _ _ q440 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q442 := Oom.fuse_both _ _ _ _ _ _ q441 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q443 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dT)) (Oom.dot (Int.negSucc 999999999999999999) q291 Oom.dotZ)))
                             (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                           have q444 := Oom.fuse_pos _ _ _ _ _ _ q442 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q443
                           have q445 := Oom.fuse_neg _ _ _ _ _ _ q439 rfl rfl rfl false false q444
                           let q447 := Oom.L c.M
                           let q448 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q447 q12)
                           let q450 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q447 (Oom.dot (Int.negSucc 399) q64 Oom.dotZ))
                           have q459 := Oom.fuse_right _ _ _ _ _ _ q58 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q460 := Oom.fuse_left _ _ _ _ _ _ q459 q64 (Int.ofNat 500) (Int.ofNat 500) rfl
                           have q461 := Oom.fuse_left _ _ _ _ _ _ q460 q149 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q462 := Oom.fuse_left _ _ _ _ _ _ q461 q231 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           have q463 := Oom.fuse_left _ _ _ _ _ _ q462 q291 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q464 := Oom.fuse_left _ _ _ _ _ _ q463 q379 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q465 := Oom.fuse_cancel _ _ _ _ _ _ q464 q447 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
                           have q468 := Oom.fuse_left _ _ _ _ _ _ q459 q64 (Int.negSucc 399) (Int.negSucc 399) rfl
                           have q469 := Oom.fuse_cancel _ _ _ _ _ _ q468 q447 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q470 := Oom.fuse_both _ _ _ _ _ _ q469 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                           have q474 := fun (q446 : Oom.Miss false q448 → False) (q449 : Oom.Miss false q383 → Oom.Miss true q385 → Oom.Miss true q386 → Oom.Miss true q387 → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                             (Int.ofNat 1) q447 q384)) → Oom.Miss true q450 → False) (q451 : Oom.Miss false q383) (q452 : Oom.Miss true q385) (q453 : Oom.Miss true q386) (q454 : Oom.Miss true q387) (q455 : Oom.Miss true (Oom.dot
                             (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q379 (Oom.dot (Int.negSucc 0) q291 q298)))) (q456 : Oom.Miss true q67) => have q472 := (fun (q458 : Oom.Holds false q448) =>
                             have q467 := (Oom.fuse_pos _ _ _ _ _ _ q466 rfl rfl rfl true _ q455 q458 :); have q471 := (Oom.fuse_pos _ _ _ _ _ _ q470 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q456 q458 :);
                             (q449 q451 q452 q453 q454 q467 q471 :) :); (Oom.pivot _ _ (fun (q457 : Oom.Miss false q448) => q446 q457) q472 :)
                           have q475 := Oom.fuse_right _ _ _ _ _ _ q52 q11 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q476 := Oom.fuse_left _ _ _ _ _ _ q475 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q477 := Oom.fuse_cancel _ _ _ _ _ _ q476 q447 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q478 := Oom.fuse_both _ _ _ _ _ _ q477 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q479 := Oom.fuse_cancel _ _ _ _ _ _ q58 q11 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q480 := Oom.fuse_cancel _ _ _ _ _ _ q479 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q481 := Oom.fuse_both _ _ _ _ _ _ q480 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q482 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M :))
                           have q483 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.M)) q12) :) q482
                           have q484 := Oom.fuse_pos _ _ _ _ _ _ q481 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q483
                           have q485 := Oom.fuse_neg _ _ _ _ _ _ q478 rfl rfl rfl false false q484
                           have q486 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q447 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.M)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _
                             (Scale.M_upper c)) q485
                           let q488 := Oom.L (c.T * c.P)
                           let q489 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q488 q382)
                           let q491 := Oom.dot (Int.negSucc 0) q488 Oom.dotZ
                           let q492 := Oom.dot (Int.negSucc 0) Oom.dotU q491
                           let q493 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q488 q152)
                           let q494 := Oom.dot (Int.ofNat 500) q149 q152
                           let q495 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q488 q494)
                           let q496 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q488 q153)
                           let q497 := Oom.dot (Int.ofNat 1) q447 q152
                           let q498 := Oom.dot (Int.negSucc 0) q488 q497
                           let q499 := Oom.dot (Int.ofNat 7) Oom.dotU q498
                           have q508 := Oom.fuse_right _ _ _ _ _ _ q58 q149 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q509 := Oom.fuse_right _ _ _ _ _ _ q508 q231 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           have q510 := Oom.fuse_right _ _ _ _ _ _ q509 q291 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q511 := Oom.fuse_right _ _ _ _ _ _ q510 q379 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q512 := Oom.fuse_cancel _ _ _ _ _ _ q511 q488 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q513 := Oom.fuse_both _ _ _ _ _ _ q512 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q515 := Oom.fuse_right _ _ _ _ _ _ q402 q149 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q516 := Oom.fuse_right _ _ _ _ _ _ q515 q231 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           have q517 := Oom.fuse_right _ _ _ _ _ _ q516 q291 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q518 := Oom.fuse_right _ _ _ _ _ _ q517 q379 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q519 := Oom.fuse_cancel _ _ _ _ _ _ q518 q488 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q520 := Oom.fuse_both _ _ _ _ _ _ q519 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                           have q522 := Oom.fuse_both _ _ _ _ _ _ q402 q149 (Int.ofNat 500) (Int.ofNat 4) (Int.ofNat 504) rfl
                           have q523 := Oom.fuse_right _ _ _ _ _ _ q522 q231 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           have q524 := Oom.fuse_right _ _ _ _ _ _ q523 q291 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q525 := Oom.fuse_right _ _ _ _ _ _ q524 q379 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q526 := Oom.fuse_cancel _ _ _ _ _ _ q525 q488 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q527 := Oom.fuse_both _ _ _ _ _ _ q526 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                           have q529 := Oom.fuse_right _ _ _ _ _ _ q415 q149 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q530 := Oom.fuse_right _ _ _ _ _ _ q529 q231 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           have q531 := Oom.fuse_right _ _ _ _ _ _ q530 q291 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q532 := Oom.fuse_right _ _ _ _ _ _ q531 q379 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q533 := Oom.fuse_cancel _ _ _ _ _ _ q532 q488 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q534 := Oom.fuse_both _ _ _ _ _ _ q533 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q536 := Oom.fuse_left _ _ _ _ _ _ q518 q447 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q537 := Oom.fuse_cancel _ _ _ _ _ _ q536 q488 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q538 := Oom.fuse_both _ _ _ _ _ _ q537 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                           have q542 := fun (q487 : Oom.Miss false q489 → False) (q490 : Oom.Miss false q492 → Oom.Miss true q493 → Oom.Miss true q495 → Oom.Miss true q496 → Oom.Miss true q499 → Oom.Miss true q450 → False)
                             (q500 : Oom.Miss false q383) (q501 : Oom.Miss true q385) (q502 : Oom.Miss true q386) (q503 : Oom.Miss true q387) (q504 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.ofNat 1) q447 q384)))
                             (q505 : Oom.Miss true q450) => have q540 := (fun (q507 : Oom.Holds false q489) => have q514 := (Oom.fuse_pos _ _ _ _ _ _ q513 rfl rfl rfl false _ q500 q507 :);
                             have q521 := (Oom.fuse_pos _ _ _ _ _ _ q520 rfl rfl rfl true _ q501 q507 :); have q528 := (Oom.fuse_pos _ _ _ _ _ _ q527 rfl rfl rfl true _ q502 q507 :);
                             have q535 := (Oom.fuse_pos _ _ _ _ _ _ q534 rfl rfl rfl true _ q503 q507 :); have q539 := (Oom.fuse_pos _ _ _ _ _ _ q538 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q504 q507 :);
                             (q490 q514 q521 q528 q535 q539 q505 :) :); (Oom.pivot _ _ (fun (q506 : Oom.Miss false q489) => q487 q506) q540 :)
                           let q544 := Oom.L c.P
                           have q548 := fun (q543 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q488 (Oom.dot (Int.negSucc 0) q544 (Oom.dot (Int.negSucc 0) (Oom.L c.T) Oom.dotZ))))) (q545 : Oom.Miss false (Oom.dot
                             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.T) Oom.dotZ))) (q546 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q544 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q488 _ _ _ (@Oom.Order.step _ _ _ q544 _ _ rfl) rfl) q543) q545 q546
                           have q549 := Oom.fuse_right _ _ _ _ _ _ q52 q149 (Int.ofNat 4) (Int.negSucc 3) rfl
                           have q550 := Oom.fuse_right _ _ _ _ _ _ q549 q231 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                           have q551 := Oom.fuse_right _ _ _ _ _ _ q550 q291 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q552 := Oom.fuse_left _ _ _ _ _ _ q551 (Oom.L c.T) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q553 := Oom.fuse_right _ _ _ _ _ _ q552 q379 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q554 := Oom.fuse_left _ _ _ _ _ _ q553 q544 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q555 := Oom.fuse_cancel _ _ _ _ _ _ q554 q488 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q556 := Oom.fuse_both _ _ _ _ _ _ q555 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q557 := Oom.fuse_cancel _ _ _ _ _ _ q58 q149 (Int.negSucc 3) (Int.ofNat 4) rfl
                           have q558 := Oom.fuse_cancel _ _ _ _ _ _ q557 q231 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                           have q559 := Oom.fuse_left _ _ _ _ _ _ q558 q291 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q560 := Oom.fuse_left _ _ _ _ _ _ q559 (Oom.L c.T) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q561 := Oom.fuse_cancel _ _ _ _ _ _ q560 q379 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q562 := Oom.fuse_cancel _ _ _ _ _ _ q561 q544 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q563 := Oom.fuse_both _ _ _ _ _ _ q562 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q566 := fun (q564 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.T) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                             (Oom.eq_bwd _ _ (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q564)
                           have q567 := Oom.fuse_right _ _ _ _ _ _ q52 q291 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q568 := Oom.fuse_left _ _ _ _ _ _ q567 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q569 := Oom.fuse_cancel _ _ _ _ _ _ q568 (Oom.L c.T) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q570 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q571 := Oom.fuse_cancel _ _ _ _ _ _ q58 q291 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q572 := Oom.fuse_cancel _ _ _ _ _ _ q571 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q573 := Oom.fuse_both _ _ _ _ _ _ q572 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q574 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                           have q575 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.negSucc 0) q291 Oom.dotZ)) :) q574
                           have q576 := Oom.fuse_pos _ _ _ _ _ _ q573 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q575
                           have q577 := Oom.fuse_neg _ _ _ _ _ _ q570 rfl rfl rfl false false q576
                           have q578 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q566 q577)
                           have q579 := Oom.fuse_cancel _ _ _ _ _ _ q571 (Oom.L c.T) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q580 := Oom.fuse_both _ _ _ _ _ _ q579 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q581 := Oom.fuse_pos _ _ _ _ _ _ q580 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q578
                           let q583 := Oom.L (2 ^ c.h * c.h / c.s ^ 4)
                           have q585 := fun (q582 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q544 (Oom.dot (Int.negSucc 0) q583 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _
                             (@Scale.P_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q583 q544 _ _ rfl) q582)
                           have q586 := Oom.fuse_right _ _ _ _ _ _ q550 q379 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q587 := Oom.fuse_left _ _ _ _ _ _ q586 q583 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q588 := Oom.fuse_cancel _ _ _ _ _ _ q587 q544 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q589 := Oom.fuse_both _ _ _ _ _ _ q588 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           let q591 := Oom.L (c.s ^ 4)
                           let q592 := Oom.L (2 ^ c.h * c.h)
                           let q594 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q591 Oom.dotZ)
                           have q595 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                           have q596 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q595)
                           have q597 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q596)
                           have q598 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q595)
                           have q600 := fun (q590 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q583 (Oom.dot (Int.ofNat 1) q591 (Oom.dot (Int.negSucc 0) q592 Oom.dotZ))))) (q593 : Oom.Miss false q594) =>
                             Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul (Binary.pow c.h q595) q597) (Binary.pow 4 q598) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q583 _ _ _ (@Oom.Order.step _ _ q592 q591 _ _ rfl) rfl) q590) q593
                           have q601 := Oom.fuse_left _ _ _ _ _ _ q586 q592 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q602 := Oom.fuse_left _ _ _ _ _ _ q601 q591 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q603 := Oom.fuse_cancel _ _ _ _ _ _ q602 q583 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q604 := Oom.fuse_both _ _ _ _ _ _ q603 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q605 := Oom.fuse_left _ _ _ _ _ _ q557 q231 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                           have q606 := Oom.fuse_left _ _ _ _ _ _ q605 q379 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q607 := Oom.fuse_left _ _ _ _ _ _ q606 q592 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q608 := Oom.fuse_cancel _ _ _ _ _ _ q607 q591 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q609 := Oom.fuse_both _ _ _ _ _ _ q608 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q610 := Oom.fuse_cancel _ _ _ _ _ _ q58 q231 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                           have q611 := Oom.fuse_cancel _ _ _ _ _ _ q610 q379 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q612 := Oom.fuse_cancel _ _ _ _ _ _ q611 q592 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q613 := Oom.fuse_both _ _ _ _ _ _ q612 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           let q615 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.h)) Oom.dotZ
                           have q619 := fun (q614 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q592 (Oom.dot (Int.negSucc 0) (Oom.L c.h) q615)))) (q616 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q615))
                             (q617 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.h) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q592 _ _ _
                             (@Oom.Order.step _ _ _ _ _ q615 rfl) rfl) q614) q616 q617
                           have q620 := Oom.fuse_right _ _ _ _ _ _ q52 q231 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                           have q621 := Oom.fuse_right _ _ _ _ _ _ q620 q379 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q622 := Oom.fuse_left _ _ _ _ _ _ q621 (Oom.L (2 ^ c.h) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q623 := Oom.fuse_left _ _ _ _ _ _ q622 (Oom.L c.h) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q624 := Oom.fuse_cancel _ _ _ _ _ _ q623 q592 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q625 := Oom.fuse_both _ _ _ _ _ _ q624 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q626 := Oom.fuse_left _ _ _ _ _ _ q610 q379 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q627 := Oom.fuse_left _ _ _ _ _ _ q626 (Oom.L (2 ^ c.h) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q628 := Oom.fuse_cancel _ _ _ _ _ _ q627 (Oom.L c.h) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q629 := Oom.fuse_both _ _ _ _ _ _ q628 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q630 := Oom.fuse_cancel _ _ _ _ _ _ q58 q379 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q631 := Oom.fuse_cancel _ _ _ _ _ _ q630 (Oom.L (2 ^ c.h) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q632 := Oom.fuse_both _ _ _ _ _ _ q631 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q633 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.h :))
                           have q634 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.h)) (Oom.dot (Int.negSucc 0) q379 Oom.dotZ)) :) q633
                           have q635 := Oom.fuse_pos _ _ _ _ _ _ q632 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q634
                           let q637 := Oom.L (c.p ^ shield 10000)
                           have q639 := fun (q636 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.h) (Oom.dot (Int.negSucc 0) q637 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                             (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q637 _ _ _ rfl) q636)
                           have q640 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                           have q641 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                           have q642 := Oom.fuse_right _ _ _ _ _ _ q641 q231 (Int.negSucc 9999) (Int.ofNat 1) rfl
                           have q643 := Oom.fuse_left _ _ _ _ _ _ q642 (Oom.L c.p) (Int.negSucc 9999) (Int.negSucc 0) rfl
                           have q644 := Oom.fuse_cancel _ _ _ _ _ _ q643 q637 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q645 := Oom.fuse_both _ _ _ _ _ _ q644 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q648 := fun (q646 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                             (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q646)
                           have q649 := Oom.fuse_right _ _ _ _ _ _ q52 q231 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q650 := Oom.fuse_left _ _ _ _ _ _ q649 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q651 := Oom.fuse_cancel _ _ _ _ _ _ q650 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q652 := Oom.fuse_both _ _ _ _ _ _ q651 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q653 := Oom.fuse_cancel _ _ _ _ _ _ q58 q231 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q654 := Oom.fuse_cancel _ _ _ _ _ _ q653 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q655 := Oom.fuse_both _ _ _ _ _ _ q654 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q656 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                           have q657 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q231 Oom.dotZ)) :) q656
                           have q658 := Oom.fuse_pos _ _ _ _ _ _ q655 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q657
                           have q659 := Oom.fuse_neg _ _ _ _ _ _ q652 rfl rfl rfl false false q658
                           have q660 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q648 q659)
                           have q661 := Oom.fuse_cancel _ _ _ _ _ _ q653 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q662 := Oom.fuse_both _ _ _ _ _ _ q661 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q663 := Oom.fuse_pos _ _ _ _ _ _ q662 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q660
                           have q664 := Oom.fuse_neg _ _ _ _ _ _ q645 rfl rfl rfl false false q663
                           have q665 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q637 (Oom.dot (Int.negSucc 9999) (Oom.L c.p) Oom.dotZ)))) _ q640 q664
                           have q666 := Oom.fuse_cancel _ _ _ _ _ _ q610 q637 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q667 := Oom.fuse_both _ _ _ _ _ _ q666 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q668 := Oom.fuse_pos _ _ _ _ _ _ q667 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q665)
                           have q669 := Oom.fuse_left _ _ _ _ _ _ q620 q637 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q670 := Oom.fuse_cancel _ _ _ _ _ _ q669 (Oom.L c.h) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q671 := Oom.fuse_both _ _ _ _ _ _ q670 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q672 := Oom.fuse_neg _ _ _ _ _ _ q671 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q668
                           have q673 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q639 q672)
                           have q674 := Oom.fuse_pos _ _ _ _ _ _ q629 rfl rfl rfl true _ q635 q673
                           have q675 := Oom.fuse_neg _ _ _ _ _ _ q625 rfl rfl rfl false false q674
                           have q676 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                           have q677 := Oom.fuse_right _ _ _ _ _ _ q676 q231 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                           have q678 := Oom.fuse_cancel _ _ _ _ _ _ q677 q291 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q679 := Oom.fuse_both _ _ _ _ _ _ q678 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q680 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                           have q681 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                           have q682 := Oom.fuse_right _ _ _ _ _ _ q680 q149 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q681
                           have q683 := Oom.fuse_cancel _ _ _ _ _ _ q682 q231 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q684 := Oom.fuse_both _ _ _ _ _ _ q683 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q685 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                           have q686 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                           have q687 := Oom.fuse_right _ _ _ _ _ _ q685 q64 (Int.negSucc 999999999999999999999999999999999999)
                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q686
                           have q688 := Oom.fuse_cancel _ _ _ _ _ _ q687 q149 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q689 := Oom.fuse_both _ _ _ _ _ _ q688 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q690 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                           have q691 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                           have q692 := Oom.fuse_right _ _ _ _ _ _ q690 q11 (Int.negSucc 999999999999999999999999999999999999)
                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q691
                           have q693 := Oom.fuse_cancel _ _ _ _ _ _ q692 q64 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q694 := Oom.fuse_both _ _ _ _ _ _ q693 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q695 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q51 q62)
                           have q696 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                           have q697 := Oom.fuse_cancel _ _ _ _ _ _ q696 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                             (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q698 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q699 := Oom.fuse_both _ _ _ _ _ _ q697 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q698
                           have q700 := Oom.fuse_pos _ _ _ _ _ _ q699 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q695
                           have q701 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q114 q147)
                           have q702 := Oom.fuse_pos _ _ _ _ _ _ q694 rfl rfl rfl false _ q700 q701
                           have q703 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q197 q229)
                           have q704 := Oom.fuse_pos _ _ _ _ _ _ q689 rfl rfl rfl false _ q702 q703
                           have q705 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q279 q289)
                           have q706 := Oom.fuse_pos _ _ _ _ _ _ q684 rfl rfl rfl false _ q704 q705
                           have q707 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q345 q377)
                           have q708 := Oom.fuse_pos _ _ _ _ _ _ q679 rfl rfl rfl false _ q706 q707
                           have q709 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q435 q445)
                           have q710 := Oom.fuse_right _ _ _ _ _ _ q58 q291 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                           have q711 := Oom.fuse_cancel _ _ _ _ _ _ q710 q379 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q712 := Oom.fuse_both _ _ _ _ _ _ q711 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q713 := Oom.fuse_pos _ _ _ _ _ _ q712 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q708 q709
                           have q714 := Oom.fuse_right _ _ _ _ _ _ q58 q379 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q715 := Oom.fuse_cancel _ _ _ _ _ _ q714 (Oom.L (2 ^ c.h) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q716 := Oom.fuse_both _ _ _ _ _ _ q715 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q717 := Oom.fuse_pos _ _ _ _ _ _ q716 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q713 q634
                           let q718 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q592 (Oom.dot (Int.negSucc 0) q379 (Oom.dot (Int.negSucc 9999) q231 Oom.dotZ)))
                           have q719 := Oom.FM.Forward.constImp (Oom.Miss false q718) _ q717
                           have q720 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                           have q721 := Oom.fuse_right _ _ _ _ _ _ q720 q149 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                           have q722 := Oom.fuse_cancel _ _ _ _ _ _ q721 q231 (Int.negSucc 9999) (Int.ofNat 1) rfl
                           have q723 := Oom.fuse_both _ _ _ _ _ _ q722 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q724 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
                           have q725 := Oom.fuse_right _ _ _ _ _ _ q724 q64 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) rfl
                           have q726 := Oom.fuse_cancel _ _ _ _ _ _ q725 q149 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q727 := Oom.fuse_both _ _ _ _ _ _ q726 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q728 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                           have q729 := @Eq.refl ℤ (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                           have q730 := Oom.fuse_right _ _ _ _ _ _ q728 q11 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q729
                           have q731 := Oom.fuse_cancel _ _ _ _ _ _ q730 q64 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q732 := Oom.fuse_both _ _ _ _ _ _ q731 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q733 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                           have q734 := Oom.fuse_cancel _ _ _ _ _ _ q733 q11 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q735 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q736 := Oom.fuse_both _ _ _ _ _ _ q734 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q735
                           have q737 := Oom.fuse_pos _ _ _ _ _ _ q736 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q695
                           have q738 := Oom.fuse_pos _ _ _ _ _ _ q732 rfl rfl rfl false _ q737 q701
                           have q739 := Oom.fuse_pos _ _ _ _ _ _ q727 rfl rfl rfl false _ q738 q703
                           have q740 := Oom.fuse_pos _ _ _ _ _ _ q723 rfl rfl rfl false _ q739 q705
                           have q741 := Oom.fuse_right _ _ _ _ _ _ q58 q231 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                           have q742 := Oom.fuse_cancel _ _ _ _ _ _ q741 (Oom.L c.h) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q743 := Oom.fuse_both _ _ _ _ _ _ q742 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q744 := Oom.fuse_pos _ _ _ _ _ _ q743 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q740 q673
                           have q745 := Oom.FM.Forward.constImp (Oom.Miss false q718) _ q744
                           have q746 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q619 q675 q719 q745)
                           have q747 := Oom.fuse_pos _ _ _ _ _ _ q613 rfl rfl rfl true _ Oom.miss_zero q746
                           have q748 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                           have q749 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                           have q750 := Oom.fuse_right _ _ _ _ _ _ q749 q149 (Int.ofNat 4) (Int.negSucc 0) rfl
                           let q751 := Oom.L c.s
                           have q752 := Oom.fuse_left _ _ _ _ _ _ q750 q751 (Int.ofNat 4) (Int.ofNat 1) rfl
                           have q753 := Oom.fuse_cancel _ _ _ _ _ _ q752 q591 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q754 := Oom.fuse_both _ _ _ _ _ _ q753 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q755 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                           have q756 := Oom.fuse_right _ _ _ _ _ _ q52 q149 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q757 := Oom.fuse_left _ _ _ _ _ _ q756 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q758 := Oom.fuse_cancel _ _ _ _ _ _ q757 q751 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q759 := Oom.fuse_both _ _ _ _ _ _ q758 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q760 := Oom.fuse_cancel _ _ _ _ _ _ q58 q149 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q761 := Oom.fuse_cancel _ _ _ _ _ _ q760 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q762 := Oom.fuse_both _ _ _ _ _ _ q761 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q763 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
                           have q764 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) q149 Oom.dotZ)) :) q763
                           have q765 := Oom.fuse_pos _ _ _ _ _ _ q762 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q764
                           have q766 := Oom.fuse_neg _ _ _ _ _ _ q759 rfl rfl rfl false false q765
                           have q767 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q751 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) Oom.dotZ))) :) _ q755 q766
                           have q768 := Oom.fuse_cancel _ _ _ _ _ _ q760 q751 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q769 := Oom.fuse_both _ _ _ _ _ _ q768 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q770 := Oom.fuse_pos _ _ _ _ _ _ q769 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q767)
                           have q771 := Oom.fuse_neg _ _ _ _ _ _ q754 rfl rfl rfl false false q770
                           have q772 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                           have q773 := Oom.fuse_right _ _ _ _ _ _ q772 q64 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999) rfl
                           have q774 := Oom.fuse_cancel _ _ _ _ _ _ q773 q149 (Int.negSucc 3) (Int.ofNat 1) rfl
                           have q775 := Oom.fuse_both _ _ _ _ _ _ q774 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q776 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000) (Int.ofNat 1)
                           have q777 := Oom.fuse_right _ _ _ _ _ _ q776 q11 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                           have q778 := Oom.fuse_cancel _ _ _ _ _ _ q777 q64 (Int.negSucc 3999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q779 := Oom.fuse_both _ _ _ _ _ _ q778 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q780 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                           have q781 := Oom.fuse_cancel _ _ _ _ _ _ q780 q11 (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q782 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q783 := Oom.fuse_both _ _ _ _ _ _ q781 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q782
                           have q784 := Oom.fuse_pos _ _ _ _ _ _ q783 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q695
                           have q785 := Oom.fuse_pos _ _ _ _ _ _ q779 rfl rfl rfl true _ q784 q701
                           have q786 := Oom.fuse_pos _ _ _ _ _ _ q775 rfl rfl rfl true _ q785 q703
                           have q787 := Oom.fuse_cancel _ _ _ _ _ _ q549 q591 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q788 := Oom.fuse_both _ _ _ _ _ _ q787 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q789 := Oom.fuse_neg _ _ _ _ _ _ q788 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q786
                           have q790 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q591 (Oom.dot (Int.ofNat 4) q751 Oom.dotZ)))) (Oom.Miss false q594) _ q748 q771 q789
                           have q791 := Oom.fuse_pos _ _ _ _ _ _ q609 rfl rfl rfl true _ q747 (Oom.FM.Forward.toHolds _ _ q790)
                           have q792 := Oom.fuse_neg _ _ _ _ _ _ q604 rfl rfl rfl false false q791
                           have q793 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                           have q794 := Oom.fuse_right _ _ _ _ _ _ q749 q149 (Int.negSucc 3) (Int.ofNat 1) rfl
                           have q795 := Oom.fuse_left _ _ _ _ _ _ q794 q751 (Int.negSucc 3) (Int.negSucc 0) rfl
                           have q796 := Oom.fuse_cancel _ _ _ _ _ _ q795 q591 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q797 := Oom.fuse_both _ _ _ _ _ _ q796 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q800 := fun (q798 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q751 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                             (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q751 _ _ rfl) q798)
                           have q801 := Oom.fuse_right _ _ _ _ _ _ q52 q149 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q802 := Oom.fuse_left _ _ _ _ _ _ q801 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q803 := Oom.fuse_cancel _ _ _ _ _ _ q802 q751 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q804 := Oom.fuse_both _ _ _ _ _ _ q803 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q805 := Oom.fuse_cancel _ _ _ _ _ _ q58 q149 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q806 := Oom.fuse_cancel _ _ _ _ _ _ q805 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q807 := Oom.fuse_both _ _ _ _ _ _ q806 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q808 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                           have q809 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q149 Oom.dotZ)) :) q808
                           have q810 := Oom.fuse_pos _ _ _ _ _ _ q807 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q809
                           have q811 := Oom.fuse_neg _ _ _ _ _ _ q804 rfl rfl rfl false false q810
                           have q812 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q800 q811)
                           have q813 := Oom.fuse_cancel _ _ _ _ _ _ q805 q751 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q814 := Oom.fuse_both _ _ _ _ _ _ q813 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q815 := Oom.fuse_pos _ _ _ _ _ _ q814 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q812
                           have q816 := Oom.fuse_neg _ _ _ _ _ _ q797 rfl rfl rfl false false q815
                           have q817 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q591 (Oom.dot (Int.negSucc 3) q751 Oom.dotZ)))) _ q793 q816
                           have q818 := Oom.fuse_right _ _ _ _ _ _ q58 q149 (Int.negSucc 3) (Int.negSucc 3) rfl
                           have q819 := Oom.fuse_cancel _ _ _ _ _ _ q818 q591 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q820 := Oom.fuse_both _ _ _ _ _ _ q819 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q821 := Oom.fuse_pos _ _ _ _ _ _ q783 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q695
                           have q822 := Oom.fuse_pos _ _ _ _ _ _ q779 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q821 q701
                           have q823 := Oom.fuse_pos _ _ _ _ _ _ q775 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q822 q703
                           have q824 := Oom.fuse_pos _ _ _ _ _ _ q820 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q823 (Oom.FM.Forward.toHolds _ _ q817)
                           have q825 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q583 (Oom.dot (Int.negSucc 0) q379 q294)))) _ q824
                           have q826 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q600 q792 q825)
                           have q827 := Oom.fuse_cancel _ _ _ _ _ _ q558 q379 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q828 := Oom.fuse_cancel _ _ _ _ _ _ q827 q583 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q829 := Oom.fuse_both _ _ _ _ _ _ q828 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q830 := Oom.fuse_pos _ _ _ _ _ _ q829 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q826
                           have q831 := Oom.fuse_neg _ _ _ _ _ _ q589 rfl rfl rfl false false q830
                           have q832 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q585 q831)
                           have q833 := Oom.fuse_pos _ _ _ _ _ _ q563 rfl rfl rfl true _ q581 q832
                           have q834 := Oom.fuse_neg _ _ _ _ _ _ q556 rfl rfl rfl false false q833
                           have q835 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                           have q836 := Oom.fuse_right _ _ _ _ _ _ q835 q149 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                           have q837 := Oom.fuse_cancel _ _ _ _ _ _ q836 q231 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q838 := Oom.fuse_both _ _ _ _ _ _ q837 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q839 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                           have q840 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                           have q841 := Oom.fuse_right _ _ _ _ _ _ q839 q11 (Int.negSucc 999999999999999999999999999999999999)
                             (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q840
                           have q842 := Oom.fuse_cancel _ _ _ _ _ _ q841 q64 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q843 := Oom.fuse_both _ _ _ _ _ _ q842 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q844 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                           have q845 := Oom.fuse_cancel _ _ _ _ _ _ q844 q11 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1)
                             (@Eq.refl ℤ (Int.ofNat 0))
                           have q846 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q847 := Oom.fuse_both _ _ _ _ _ _ q845 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q846
                           have q848 := Oom.fuse_pos _ _ _ _ _ _ q847 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q695
                           have q849 := Oom.fuse_pos _ _ _ _ _ _ q843 rfl rfl rfl false _ q848 q701
                           have q850 := Oom.fuse_right _ _ _ _ _ _ q680 q64 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                           have q851 := Oom.fuse_cancel _ _ _ _ _ _ q850 q149 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q852 := Oom.fuse_both _ _ _ _ _ _ q851 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q853 := Oom.fuse_pos _ _ _ _ _ _ q852 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q849 q703
                           have q854 := Oom.fuse_pos _ _ _ _ _ _ q838 rfl rfl rfl false _ q853 q705
                           have q855 := Oom.fuse_right _ _ _ _ _ _ q58 q231 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                           have q856 := Oom.fuse_cancel _ _ _ _ _ _ q855 q291 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q857 := Oom.fuse_both _ _ _ _ _ _ q856 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q858 := Oom.fuse_pos _ _ _ _ _ _ q857 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q854 q707
                           have q859 := Oom.fuse_right _ _ _ _ _ _ q58 q291 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q860 := Oom.fuse_cancel _ _ _ _ _ _ q859 (Oom.L c.T) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q861 := Oom.fuse_both _ _ _ _ _ _ q860 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q862 := Oom.fuse_pos _ _ _ _ _ _ q861 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q858 q578
                           have q863 := Oom.FM.Forward.constImp (Oom.Miss false q489) _ q862
                           have q864 := Oom.fuse_left _ _ _ _ _ _ q676 q149 (Int.ofNat 4) (Int.ofNat 4) rfl
                           have q865 := Oom.fuse_both _ _ _ _ _ _ q864 q231 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                           have q866 := Oom.fuse_cancel _ _ _ _ _ _ q865 q291 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q867 := Oom.fuse_both _ _ _ _ _ _ q866 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q868 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                           have q869 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995)
                           have q870 := Oom.fuse_both _ _ _ _ _ _ q868 q149 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) q869
                           have q871 := Oom.fuse_cancel _ _ _ _ _ _ q870 q231 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q872 := Oom.fuse_both _ _ _ _ _ _ q871 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q873 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                           have q874 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999)
                           have q875 := Oom.fuse_right _ _ _ _ _ _ q873 q64 (Int.negSucc 999999999999999999999999999999999999)
                             (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) q874
                           have q876 := Oom.fuse_cancel _ _ _ _ _ _ q875 q149 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q877 := Oom.fuse_both _ _ _ _ _ _ q876 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q878 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000) (Int.ofNat 1)
                           have q879 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                           have q880 := Oom.fuse_right _ _ _ _ _ _ q878 q11 (Int.negSucc 999999999999999999999999999999999999)
                             (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q879
                           have q881 := Oom.fuse_cancel _ _ _ _ _ _ q880 q64 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                             (Int.ofNat 0))
                           have q882 := Oom.fuse_both _ _ _ _ _ _ q881 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q883 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                           have q884 := Oom.fuse_cancel _ _ _ _ _ _ q883 q11 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                             (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q885 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q886 := Oom.fuse_both _ _ _ _ _ _ q884 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q885
                           have q887 := Oom.fuse_pos _ _ _ _ _ _ q886 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q695
                           have q888 := Oom.fuse_pos _ _ _ _ _ _ q882 rfl rfl rfl false _ q887 q701
                           have q889 := Oom.fuse_pos _ _ _ _ _ _ q877 rfl rfl rfl false _ q888 q703
                           have q890 := Oom.fuse_pos _ _ _ _ _ _ q872 rfl rfl rfl false _ q889 q705
                           have q891 := Oom.fuse_pos _ _ _ _ _ _ q867 rfl rfl rfl false _ q890 q707
                           have q892 := Oom.fuse_right _ _ _ _ _ _ q397 q291 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                           have q893 := Oom.fuse_cancel _ _ _ _ _ _ q892 q379 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q894 := Oom.fuse_both _ _ _ _ _ _ q893 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q895 := Oom.fuse_pos _ _ _ _ _ _ q894 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q891 q709
                           have q896 := Oom.fuse_right _ _ _ _ _ _ q509 q379 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q897 := Oom.fuse_cancel _ _ _ _ _ _ q896 q544 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q898 := Oom.fuse_both _ _ _ _ _ _ q897 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q899 := Oom.fuse_pos _ _ _ _ _ _ q898 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q895 q832
                           have q900 := Oom.FM.Forward.constImp (Oom.Miss false q489) _ q899
                           let q902 := Oom.L (c.r ^ shield 900)
                           let q903 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q902 (Oom.dot (Int.negSucc 899) q64 Oom.dotZ))
                           have q913 := Oom.fuse_both _ _ _ _ _ _ q58 q64 (Int.ofNat 500) (Int.negSucc 899) (Int.negSucc 399) rfl
                           have q914 := Oom.fuse_left _ _ _ _ _ _ q913 q447 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q915 := Oom.fuse_cancel _ _ _ _ _ _ q914 q902 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q916 := Oom.fuse_both _ _ _ _ _ _ q915 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                           have q920 := fun (q901 : Oom.Miss false q903 → False) (q904 : Oom.Miss false q492 → Oom.Miss true q493 → Oom.Miss true q495 → Oom.Miss true q496 → Oom.Miss true q499 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU
                             (Oom.dot (Int.negSucc 0) q902 q497)) → False) (q905 : Oom.Miss false q492) (q906 : Oom.Miss true q493) (q907 : Oom.Miss true q495) (q908 : Oom.Miss true q496) (q909 : Oom.Miss true q499)
                             (q910 : Oom.Miss true q450) => have q918 := (fun (q912 : Oom.Holds false q903) => have q917 := (Oom.fuse_pos _ _ _ _ _ _ q916 rfl rfl rfl true _ q910 q912 :); (q904 q905 q906 q907 q908 q909 q917 :) :);
                             (Oom.pivot _ _ (fun (q911 : Oom.Miss false q903) => q901 q911) q918 :)
                           have q921 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ shield 900 :)) _ (shield_eq 900) (@Eq.refl Bool true)
                           have q922 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 900)
                           have q923 := Oom.fuse_right _ _ _ _ _ _ q922 q64 (Int.negSucc 899) (Int.ofNat 1) rfl
                           let q924 := Oom.L c.r
                           have q925 := Oom.fuse_left _ _ _ _ _ _ q923 q924 (Int.negSucc 899) (Int.negSucc 0) rfl
                           have q926 := Oom.fuse_cancel _ _ _ _ _ _ q925 q902 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q927 := Oom.fuse_both _ _ _ _ _ _ q926 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q930 := fun (q928 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q924 (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                             (Oom.eq_bwd _ _ (Scale.r_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q924 _ _ rfl) q928)
                           have q931 := Oom.fuse_right _ _ _ _ _ _ q52 q64 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q932 := Oom.fuse_left _ _ _ _ _ _ q931 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q933 := Oom.fuse_cancel _ _ _ _ _ _ q932 q924 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q934 := Oom.fuse_both _ _ _ _ _ _ q933 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q935 := Oom.fuse_cancel _ _ _ _ _ _ q58 q64 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q936 := Oom.fuse_cancel _ _ _ _ _ _ q935 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q937 := Oom.fuse_both _ _ _ _ _ _ q936 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q938 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R :))
                           have q939 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) (Oom.dot (Int.negSucc 0) q64 Oom.dotZ)) :) q938
                           have q940 := Oom.fuse_pos _ _ _ _ _ _ q937 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q939
                           have q941 := Oom.fuse_neg _ _ _ _ _ _ q934 rfl rfl rfl false false q940
                           have q942 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q930 q941)
                           have q943 := Oom.fuse_cancel _ _ _ _ _ _ q935 q924 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q944 := Oom.fuse_both _ _ _ _ _ _ q943 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q945 := Oom.fuse_pos _ _ _ _ _ _ q944 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q942
                           have q946 := Oom.fuse_neg _ _ _ _ _ _ q927 rfl rfl rfl false false q945
                           have q947 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q902 (Oom.dot (Int.negSucc 899) q924 Oom.dotZ)))) _ q921 q946
                           let q949 := Oom.L q2
                           let q950 := Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.ofNat 1) q949 q498)
                           let q952 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q949 Oom.dotZ)
                           have q962 := Oom.fuse_right _ _ _ _ _ _ q58 q64 (Int.ofNat 500) (Int.ofNat 500) rfl
                           have q963 := Oom.fuse_right _ _ _ _ _ _ q962 q447 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q964 := Oom.fuse_right _ _ _ _ _ _ q963 q488 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q965 := Oom.fuse_cancel _ _ _ _ _ _ q964 q949 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q966 := Oom.fuse_both _ _ _ _ _ _ q965 Oom.dotU (Int.negSucc 0) (Int.ofNat 3) (Int.ofNat 2) rfl
                           have q969 := Oom.fuse_cancel _ _ _ _ _ _ q963 q488 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q970 := Oom.fuse_left _ _ _ _ _ _ q969 q902 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q971 := Oom.fuse_cancel _ _ _ _ _ _ q970 q949 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q972 := Oom.fuse_both _ _ _ _ _ _ q971 Oom.dotU (Int.ofNat 0) (Int.ofNat 3) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                           have q975 := fun (q948 : Oom.Miss false q492 → Oom.Miss true q493 → Oom.Miss true q495 → Oom.Miss true q496 → Oom.Miss true q499 → Oom.Miss true q950 → False) (q951 : Oom.Miss false q952 → Oom.Miss false (Oom.dot
                             (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q949 (Oom.dot (Int.negSucc 0) q902 (Oom.dot (Int.ofNat 1) q488 Oom.dotZ)))) → False) (q953 : Oom.Miss false q492) (q954 : Oom.Miss true q493)
                             (q955 : Oom.Miss true q495) (q956 : Oom.Miss true q496) (q957 : Oom.Miss true q499) (q958 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q902 q497))) => have q960 := (fun
                             (q959 : Oom.Miss true q950) => q948 q953 q954 q955 q956 q957 q959 :); have q967 := (Oom.weaken true true (Int.ofNat 2) (Int.ofNat 7) q498 rfl q957 :); have q974 := (fun (q961 : Oom.Holds true q950) =>
                             have q968 := (Oom.fuse_pos _ _ _ _ _ _ q966 rfl rfl rfl false _ q967 q961 :); have q973 := (Oom.fuse_pos _ _ _ _ _ _ q972 rfl rfl rfl false _ q958 q961 :); (q951 q968 q973 :) :); (Oom.pivot _ _ q960 q974 :)
                           let q977 := Oom.L c.E
                           let q978 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q977 q491)
                           let q980 := Oom.dot (Int.negSucc 0) q977 Oom.dotZ
                           let q981 := Oom.dot (Int.negSucc 0) Oom.dotU q980
                           let q982 := Oom.dot (Int.negSucc 0) q977 q152
                           have q991 := Oom.fuse_right _ _ _ _ _ _ q58 q488 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q992 := Oom.fuse_cancel _ _ _ _ _ _ q991 q977 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q993 := Oom.fuse_both _ _ _ _ _ _ q992 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q995 := Oom.fuse_right _ _ _ _ _ _ q402 q488 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q996 := Oom.fuse_cancel _ _ _ _ _ _ q995 q977 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q997 := Oom.fuse_both _ _ _ _ _ _ q996 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q999 := Oom.fuse_left _ _ _ _ _ _ q402 q149 (Int.ofNat 500) (Int.ofNat 500) rfl
                           have q1000 := Oom.fuse_right _ _ _ _ _ _ q999 q488 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1001 := Oom.fuse_cancel _ _ _ _ _ _ q1000 q977 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1002 := Oom.fuse_both _ _ _ _ _ _ q1001 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                           have q1004 := Oom.fuse_right _ _ _ _ _ _ q415 q488 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1005 := Oom.fuse_cancel _ _ _ _ _ _ q1004 q977 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1006 := Oom.fuse_both _ _ _ _ _ _ q1005 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1008 := Oom.fuse_left _ _ _ _ _ _ q402 q447 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1009 := Oom.fuse_right _ _ _ _ _ _ q1008 q488 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1010 := Oom.fuse_cancel _ _ _ _ _ _ q1009 q977 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1011 := Oom.fuse_both _ _ _ _ _ _ q1010 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
                           have q1013 := Oom.fuse_left _ _ _ _ _ _ q1009 q949 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1014 := Oom.fuse_cancel _ _ _ _ _ _ q1013 q977 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1015 := Oom.fuse_both _ _ _ _ _ _ q1014 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                           have q1019 := fun (q976 : Oom.Miss false q978 → False) (q979 : Oom.Miss false q981 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q982) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q977 q494)) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q977 q153)) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q977 q497)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q977 (Oom.dot (Int.ofNat 1) q949 q497))) → False) (q983 : Oom.Miss false q492) (q984 : Oom.Miss true q493)
                             (q985 : Oom.Miss true q495) (q986 : Oom.Miss true q496) (q987 : Oom.Miss true q499) (q988 : Oom.Miss true q950) => have q1017 := (fun (q990 : Oom.Holds false q978) => have q994 := (Oom.fuse_pos _ _ _ _ _ _ q993
                             (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q983 q990 :); have q998 := (Oom.fuse_pos _ _ _ _ _ _ q997 (@Eq.refl Bool true) (@Eq.refl Bool true)
                             (@Eq.refl Bool true) true _ q984 q990 :); have q1003 := (Oom.fuse_pos _ _ _ _ _ _ q1002 rfl rfl rfl true _ q985 q990 :); have q1007 := (Oom.fuse_pos _ _ _ _ _ _ q1006 (@Eq.refl Bool true) (@Eq.refl Bool true)
                             (@Eq.refl Bool true) true _ q986 q990 :); have q1012 := (Oom.fuse_pos _ _ _ _ _ _ q1011 rfl rfl rfl true _ q987 q990 :); have q1016 := (Oom.fuse_pos _ _ _ _ _ _ q1015 (@Eq.refl Bool true) (@Eq.refl Bool true)
                             (@Eq.refl Bool true) true _ q988 q990 :); (q979 q994 q998 q1003 q1007 q1012 q1016 :) :); (Oom.pivot _ _ (fun (q989 : Oom.Miss false q978) => q976 q989) q1017 :)
                           have q1022 := fun (q1020 : Oom.Miss false q978) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.E_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q488 q977 _ q491 rfl) q1020)
                           let q1024 := Oom.L (Scale.tripSave c)
                           let q1025 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1024 q982)
                           let q1027 := Oom.dot (Int.negSucc 0) q1024 Oom.dotZ
                           let q1028 := Oom.dot (Int.negSucc 0) q1024 q980
                           let q1029 := Oom.dot (Int.ofNat 1) q447 Oom.dotZ
                           let q1030 := Oom.dot (Int.ofNat 1) q949 q1029
                           have q1040 := Oom.fuse_right _ _ _ _ _ _ q962 q977 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1041 := Oom.fuse_cancel _ _ _ _ _ _ q1040 q1024 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1042 := Oom.fuse_both _ _ _ _ _ _ q1041 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                           have q1044 := Oom.fuse_left _ _ _ _ _ _ q962 q149 (Int.ofNat 500) (Int.ofNat 500) rfl
                           have q1045 := Oom.fuse_right _ _ _ _ _ _ q1044 q977 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1046 := Oom.fuse_cancel _ _ _ _ _ _ q1045 q1024 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1047 := Oom.fuse_both _ _ _ _ _ _ q1046 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                           have q1049 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2)
                           have q1050 := Oom.fuse_right _ _ _ _ _ _ q1049 q64 (Int.ofNat 500) (Int.ofNat 250) rfl
                           have q1051 := Oom.fuse_both _ _ _ _ _ _ q1050 q977 (Int.negSucc 0) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1052 := Oom.fuse_cancel _ _ _ _ _ _ q1051 q1024 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1053 := Oom.fuse_both _ _ _ _ _ _ q1052 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1055 := Oom.fuse_left _ _ _ _ _ _ q962 q447 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1056 := Oom.fuse_right _ _ _ _ _ _ q1055 q977 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1057 := Oom.fuse_cancel _ _ _ _ _ _ q1056 q1024 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1058 := Oom.fuse_both _ _ _ _ _ _ q1057 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                           have q1060 := Oom.fuse_left _ _ _ _ _ _ q1055 q949 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1061 := Oom.fuse_right _ _ _ _ _ _ q1060 q977 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1062 := Oom.fuse_cancel _ _ _ _ _ _ q1061 q1024 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1063 := Oom.fuse_both _ _ _ _ _ _ q1062 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) (@Eq.refl ℤ (Int.ofNat 3))
                           have q1066 := fun (q1023 : Oom.Miss false q1025 → False) (q1026 : Oom.Miss false q981 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1027) → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q1024 (Oom.dot (Int.ofNat 500) q149 Oom.dotZ))) → Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q1028) → Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q1024 q1029)) → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q1024 q1030)) → False) (q1031 : Oom.Miss false q981) (q1032 : Oom.Miss true (Oom.dot
                             (Int.ofNat 1) Oom.dotU q982)) (q1033 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q977 q494))) (q1034 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q977 q153))) (q1035 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q977 q497))) (q1036 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q977
                             (Oom.dot (Int.ofNat 1) q949 q497)))) => have q1038 := (fun (q1037 : Oom.Miss false q1025) => q1023 q1037 :); have q1065 := (fun (q1039 : Oom.Holds false q1025) => have q1043 := (Oom.fuse_pos _ _ _ _ _ _ q1042
                             (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1032 q1039 :); have q1048 := (Oom.fuse_pos _ _ _ _ _ _ q1047 rfl rfl rfl true _ q1033 q1039 :);
                             have q1054 := (Oom.fuse_pos _ _ _ _ _ _ q1053 rfl rfl rfl true _ q1034 q1039 :); have q1059 := (Oom.fuse_pos _ _ _ _ _ _ q1058 rfl rfl rfl true _ q1035 q1039 :);
                             have q1064 := (Oom.fuse_pos _ _ _ _ _ _ q1063 rfl rfl rfl true _ q1036 q1039 :); (q1026 q1031 q1043 q1048 q1054 q1059 q1064 :) :); (Oom.pivot _ _ q1038 q1065 :)
                           let q1068 := Oom.L (c.E / c.r ^ shield 500)
                           have q1070 := fun (q1067 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1024 (Oom.dot (Int.negSucc 0) q1068 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ rfl)
                             (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q1068 q1024 _ _ rfl) q1067)
                           have q1071 := Oom.fuse_right _ _ _ _ _ _ q52 q64 (Int.ofNat 500) (Int.negSucc 499) rfl
                           have q1072 := Oom.fuse_right _ _ _ _ _ _ q1071 q977 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1073 := Oom.fuse_left _ _ _ _ _ _ q1072 q1068 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1074 := Oom.fuse_cancel _ _ _ _ _ _ q1073 q1024 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1075 := Oom.fuse_both _ _ _ _ _ _ q1074 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1076 := Oom.fuse_cancel _ _ _ _ _ _ q58 q64 (Int.negSucc 499) (Int.ofNat 500) rfl
                           have q1077 := Oom.fuse_cancel _ _ _ _ _ _ q1076 q977 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1078 := Oom.fuse_cancel _ _ _ _ _ _ q1077 q1068 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1079 := Oom.fuse_both _ _ _ _ _ _ q1078 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           let q1081 := Oom.L (c.r ^ shield 500)
                           let q1083 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1081 Oom.dotZ)
                           have q1084 := Oom.binary_eq _ _ (Scale.T_eq c) (Binary.pow c.dT q595)
                           have q1085 := Binary.mul q1084 (@Oom.binary_eq _ _ (@Scale.P_eq c) (@Binary.div _ _ (Binary.mul (Binary.pow c.h q595) q597) (Binary.pow 4 q598)))
                           have q1086 := Oom.binary_eq _ _ (Scale.r_eq c) (Binary.pow c.R q595)
                           have q1088 := fun (q1080 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1068 (Oom.dot (Int.ofNat 1) q1081 q980)))) (q1082 : Oom.Miss false q1083) => Oom.Laws.L_div_exact _ _ _ rfl
                             (Oom.binary_eq _ _ (Scale.E_eq c) q1085) (Binary.pow (shield 500) q1086) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1068 _ _ _ (@Oom.Order.step _ _ q977 q1081 _ q980 rfl) rfl) q1080) q1082
                           have q1089 := Oom.fuse_cancel _ _ _ _ _ _ q1071 q977 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1090 := Oom.fuse_left _ _ _ _ _ _ q1089 q1081 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1091 := Oom.fuse_cancel _ _ _ _ _ _ q1090 q1068 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1092 := Oom.fuse_both _ _ _ _ _ _ q1091 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1093 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.r ^ shield 500 :)) _ (shield_eq 500) (@Eq.refl Bool true)
                           have q1094 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 500)
                           have q1095 := Oom.fuse_right _ _ _ _ _ _ q1094 q64 (Int.ofNat 500) (Int.negSucc 0) rfl
                           have q1096 := Oom.fuse_left _ _ _ _ _ _ q1095 q924 (Int.ofNat 500) (Int.ofNat 1) rfl
                           have q1097 := Oom.fuse_cancel _ _ _ _ _ _ q1096 q1081 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1098 := Oom.fuse_both _ _ _ _ _ _ q1097 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1099 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.r_eq c))
                           have q1100 := Oom.fuse_right _ _ _ _ _ _ q52 q64 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1101 := Oom.fuse_left _ _ _ _ _ _ q1100 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1102 := Oom.fuse_cancel _ _ _ _ _ _ q1101 q924 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1103 := Oom.fuse_both _ _ _ _ _ _ q1102 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1104 := Oom.fuse_cancel _ _ _ _ _ _ q58 q64 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1105 := Oom.fuse_cancel _ _ _ _ _ _ q1104 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1106 := Oom.fuse_both _ _ _ _ _ _ q1105 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1107 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.R :))
                           have q1108 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) (Oom.dot (Int.ofNat 1) q64 Oom.dotZ)) :) q1107
                           have q1109 := Oom.fuse_pos _ _ _ _ _ _ q1106 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1108
                           have q1110 := Oom.fuse_neg _ _ _ _ _ _ q1103 rfl rfl rfl false false q1109
                           have q1111 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q924 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) Oom.dotZ))) :) _ q1099 q1110
                           have q1112 := Oom.fuse_cancel _ _ _ _ _ _ q1104 q924 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1113 := Oom.fuse_both _ _ _ _ _ _ q1112 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1114 := Oom.fuse_pos _ _ _ _ _ _ q1113 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1111)
                           have q1115 := Oom.fuse_neg _ _ _ _ _ _ q1098 rfl rfl rfl false false q1114
                           have q1116 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500) (Int.ofNat 1)
                           have q1117 := Oom.fuse_right _ _ _ _ _ _ q1116 q11 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 499999999999999999999999999999999999999) rfl
                           have q1118 := Oom.fuse_cancel _ _ _ _ _ _ q1117 q64 (Int.negSucc 499) (Int.ofNat 1) rfl
                           have q1119 := Oom.fuse_both _ _ _ _ _ _ q1118 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1120 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000) (Int.ofNat 500000000000000000000000000000000000000000000000000000001)
                           have q1121 := Oom.fuse_cancel _ _ _ _ _ _ q1120 q11 (Int.negSucc 499999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1122 := @Eq.refl ℤ (Int.negSucc 500000000000000000000000000000000000000000000000000000000)
                           have q1123 := Oom.fuse_both _ _ _ _ _ _ q1121 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1122
                           have q1124 := Oom.fuse_pos _ _ _ _ _ _ q1123 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q695
                           have q1125 := Oom.fuse_pos _ _ _ _ _ _ q1119 rfl rfl rfl true _ q1124 q701
                           have q1126 := Oom.fuse_cancel _ _ _ _ _ _ q1071 q1081 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1127 := Oom.fuse_both _ _ _ _ _ _ q1126 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q1128 := Oom.fuse_neg _ _ _ _ _ _ q1127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1125
                           have q1129 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1081 (Oom.dot (Int.ofNat 500) q924 Oom.dotZ)))) (Oom.Miss false q1083) _ q1093 q1115 q1128
                           have q1130 := Oom.fuse_cancel _ _ _ _ _ _ q1076 q1081 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1131 := Oom.fuse_both _ _ _ _ _ _ q1130 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1132 := Oom.fuse_pos _ _ _ _ _ _ q1131 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1129)
                           have q1133 := Oom.fuse_neg _ _ _ _ _ _ q1092 rfl rfl rfl false false q1132
                           have q1134 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.r ^ shield 500 :)) _ (shield_eq 500) (@Eq.refl Bool true)
                           have q1135 := Oom.fuse_right _ _ _ _ _ _ q1094 q64 (Int.negSucc 499) (Int.ofNat 1) rfl
                           have q1136 := Oom.fuse_left _ _ _ _ _ _ q1135 q924 (Int.negSucc 499) (Int.negSucc 0) rfl
                           have q1137 := Oom.fuse_cancel _ _ _ _ _ _ q1136 q1081 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1138 := Oom.fuse_both _ _ _ _ _ _ q1137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1139 := Oom.fuse_neg _ _ _ _ _ _ q1138 rfl rfl rfl false false q945
                           have q1140 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1081 (Oom.dot (Int.negSucc 499) q924 Oom.dotZ)))) _ q1134 q1139
                           have q1141 := Oom.fuse_right _ _ _ _ _ _ q58 q64 (Int.negSucc 499) (Int.negSucc 499) rfl
                           have q1142 := Oom.fuse_cancel _ _ _ _ _ _ q1141 q1081 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1143 := Oom.fuse_both _ _ _ _ _ _ q1142 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q1144 := Oom.fuse_pos _ _ _ _ _ _ q1123 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q695
                           have q1145 := Oom.fuse_pos _ _ _ _ _ _ q1119 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1144 q701
                           have q1146 := Oom.fuse_pos _ _ _ _ _ _ q1143 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1145 (Oom.FM.Forward.toHolds _ _ q1140)
                           have q1147 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1068 q982))) _ q1146
                           have q1148 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1088 q1133 q1147)
                           have q1149 := Oom.fuse_pos _ _ _ _ _ _ q1079 rfl rfl rfl true _ Oom.miss_zero q1148
                           have q1150 := Oom.fuse_neg _ _ _ _ _ _ q1075 rfl rfl rfl false false q1149
                           let q1152 := Oom.L (c.E * Scale.tripSave c)
                           let q1153 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q1152 q1028)
                           let q1155 := Oom.dot (Int.ofNat 1) q977 (Oom.dot (Int.ofNat 500) q149 Oom.dotZ)
                           let q1156 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 0) q1152 q1155)
                           let q1157 := Oom.dot (Int.negSucc 0) q1152 Oom.dotZ
                           let q1158 := Oom.dot (Int.ofNat 0) Oom.dotU q1157
                           let q1159 := Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot (Int.negSucc 0) q1152 (Oom.dot (Int.ofNat 1) q977 q1029))
                           let q1160 := Oom.dot (Int.ofNat 1) q977 Oom.dotZ
                           let q1161 := Oom.dot (Int.negSucc 0) q1152 q1160
                           let q1162 := Oom.dot (Int.ofNat 1) Oom.dotU q1161
                           have q1173 := Oom.fuse_left _ _ _ _ _ _ q58 q149 (Int.ofNat 500) (Int.ofNat 500) rfl
                           have q1174 := Oom.fuse_cancel _ _ _ _ _ _ q1173 q977 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1175 := Oom.fuse_right _ _ _ _ _ _ q1174 q1024 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1176 := Oom.fuse_cancel _ _ _ _ _ _ q1175 q1152 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1177 := Oom.fuse_both _ _ _ _ _ _ q1176 Oom.dotU (Int.ofNat 2) (Int.ofNat 0) (Int.ofNat 2) rfl
                           have q1179 := Oom.fuse_right _ _ _ _ _ _ q58 q977 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1180 := Oom.fuse_right _ _ _ _ _ _ q1179 q1024 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1181 := Oom.fuse_cancel _ _ _ _ _ _ q1180 q1152 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1182 := Oom.fuse_both _ _ _ _ _ _ q1181 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1184 := Oom.fuse_left _ _ _ _ _ _ q58 q447 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1185 := Oom.fuse_cancel _ _ _ _ _ _ q1184 q977 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1186 := Oom.fuse_right _ _ _ _ _ _ q1185 q1024 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1187 := Oom.fuse_cancel _ _ _ _ _ _ q1186 q1152 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1188 := Oom.fuse_both _ _ _ _ _ _ q1187 Oom.dotU (Int.ofNat 7) (Int.ofNat 0) (Int.ofNat 7) rfl
                           have q1190 := Oom.fuse_left _ _ _ _ _ _ q1184 q949 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1191 := Oom.fuse_cancel _ _ _ _ _ _ q1190 q977 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1192 := Oom.fuse_right _ _ _ _ _ _ q1191 q1024 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1193 := Oom.fuse_cancel _ _ _ _ _ _ q1192 q1152 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1194 := Oom.fuse_both _ _ _ _ _ _ q1193 Oom.dotU (Int.ofNat 3) (Int.ofNat 0) (Int.ofNat 3) rfl
                           have q1196 := Oom.fuse_cancel _ _ _ _ _ _ q58 q977 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1197 := Oom.fuse_right _ _ _ _ _ _ q1196 q1024 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1198 := Oom.fuse_cancel _ _ _ _ _ _ q1197 q1152 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1199 := Oom.fuse_both _ _ _ _ _ _ q1198 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) rfl
                           have q1202 := fun (q1151 : Oom.Miss false q1153 → Oom.Miss false q981 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1027) → False)
                             (q1154 : Oom.Miss true q1156 → Oom.Miss true q1158 → Oom.Miss true q1159 → Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q1152 (Oom.dot
                             (Int.ofNat 1) q977 q1030))) → Oom.Miss true q1162 → False) (q1163 : Oom.Miss false q981) (q1164 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU q1027)) (q1165 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU
                             (Oom.dot (Int.negSucc 0) q1024 (Oom.dot (Int.ofNat 500) q149 Oom.dotZ)))) (q1166 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU q1028)) (q1167 : Oom.Miss true (Oom.dot (Int.ofNat 7) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q1024 q1029))) (q1168 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q1024 q1030))) => have q1170 := (Oom.weaken false true (Int.negSucc 0)
                             (Int.ofNat 1) q1027 rfl q1164 :); have q1171 := (fun (q1169 : Oom.Miss false q1153) => q1151 q1169 q1163 q1170 :); have q1201 := (fun (q1172 : Oom.Holds false q1153) =>
                             have q1178 := (Oom.fuse_pos _ _ _ _ _ _ q1177 rfl rfl rfl true _ q1165 q1172 :); have q1183 := (Oom.fuse_pos _ _ _ _ _ _ q1182 rfl rfl rfl true _ q1166 q1172 :);
                             have q1189 := (Oom.fuse_pos _ _ _ _ _ _ q1188 rfl rfl rfl true _ q1167 q1172 :); have q1195 := (Oom.fuse_pos _ _ _ _ _ _ q1194 rfl rfl rfl true _ q1168 q1172 :);
                             have q1200 := (Oom.fuse_pos _ _ _ _ _ _ q1199 rfl rfl rfl true _ q1164 q1172 :); (q1154 q1178 q1183 q1189 q1195 q1200 :) :); (Oom.pivot _ _ q1171 q1201 :)
                           have q1207 := fun (q1203 : Oom.Miss false q1153) (q1204 : Oom.Miss false q981) (q1205 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q1027)) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _
                             (@Oom.Order.ins _ q1152 _ q1028 _ (@Oom.Order.step _ _ q977 q1024 _ q980 rfl) rfl) q1203) q1204 q1205
                           let q1209 := Oom.L (2 * c.k)
                           let q1210 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1209 q1029)
                           have q1220 := Oom.fuse_right _ _ _ _ _ _ q58 q447 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1221 := Oom.fuse_left _ _ _ _ _ _ q1220 q949 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1222 := Oom.fuse_left _ _ _ _ _ _ q1221 q977 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1223 := Oom.fuse_left _ _ _ _ _ _ q1222 q1152 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1224 := Oom.fuse_cancel _ _ _ _ _ _ q1223 q1209 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1225 := Oom.fuse_both _ _ _ _ _ _ q1224 Oom.dotU (Int.ofNat 2) (Int.ofNat 1) (Int.ofNat 3) rfl
                           have q1228 := fun (q1208 : Oom.Miss false q1210 → False) (q1211 : Oom.Miss true q1156 → Oom.Miss true q1158 → Oom.Miss true q1159 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1209
                             (Oom.dot (Int.negSucc 0) q1152 (Oom.dot (Int.ofNat 1) q977 (Oom.dot (Int.ofNat 1) q949 Oom.dotZ))))) → Oom.Miss true q1162 → False) (q1212 : Oom.Miss true q1156) (q1213 : Oom.Miss true q1158)
                             (q1214 : Oom.Miss true q1159) (q1215 : Oom.Miss true (Oom.dot (Int.ofNat 3) Oom.dotU (Oom.dot (Int.negSucc 0) q1152 (Oom.dot (Int.ofNat 1) q977 q1030)))) (q1216 : Oom.Miss true q1162) => have q1218 := (fun
                             (q1217 : Oom.Miss false q1210) => q1208 q1217 :); have q1227 := (fun (q1219 : Oom.Holds false q1210) => have q1226 := (Oom.fuse_pos _ _ _ _ _ _ q1225 rfl rfl rfl true _ q1215 q1219 :);
                             (q1211 q1212 q1213 q1214 q1226 q1216 :) :); (Oom.pivot _ _ q1218 q1227 :)
                           have q1231 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (2 * c.k))
                           have q1233 := fun (q1229 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1209 (Oom.dot (Int.ofNat 1) (Oom.L c.k) (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ))))) (q1230 : Oom.Miss false
                             (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1209 Oom.dotZ))) => And.left q1231 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1209 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q1229) q1230
                           have q1234 := Oom.fuse_right _ _ _ _ _ _ q52 q447 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1235 := Oom.fuse_left _ _ _ _ _ _ q1234 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1236 := Oom.fuse_left _ _ _ _ _ _ q1235 (Oom.L c.k) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1237 := Oom.fuse_cancel _ _ _ _ _ _ q1236 q1209 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1238 := Oom.fuse_both _ _ _ _ _ _ q1237 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1239 := Oom.fuse_cancel _ _ _ _ _ _ q58 q447 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1240 := Oom.fuse_left _ _ _ _ _ _ q1239 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1241 := Oom.fuse_cancel _ _ _ _ _ _ q1240 (Oom.L c.k) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1242 := Oom.fuse_both _ _ _ _ _ _ q1241 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1243 := Oom.fuse_pos _ _ _ _ _ _ q1242 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q58 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                             (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 2 (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true))))
                             (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_leRow _ _ (@Scale.k_upper c)))
                           have q1244 := Oom.fuse_neg _ _ _ _ _ _ q1238 rfl rfl rfl false false q1243
                           have q1245 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 61)
                           have q1246 := Oom.fuse_cancel _ _ _ _ _ _ q1245 q447 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1247 := Oom.fuse_both _ _ _ _ _ _ q1246 Oom.dotU (Int.negSucc 1) (Int.negSucc 58) (Int.negSucc 0) rfl
                           have q1250 := fun (q1248 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q447 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _
                             (Scale.M_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q447 _ _ rfl) q1248)
                           have q1251 := Oom.fuse_left _ _ _ _ _ _ q52 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1252 := Oom.fuse_cancel _ _ _ _ _ _ q1251 q447 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1253 := Oom.fuse_both _ _ _ _ _ _ q1252 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                           have q1254 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1255 := Oom.fuse_both _ _ _ _ _ _ q1254 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
                           have q1256 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
                           have q1257 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q1256
                           have q1258 := Oom.fuse_pos _ _ _ _ _ _ q1255 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1257
                           have q1259 := Oom.fuse_neg _ _ _ _ _ _ q1253 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1258
                           have q1260 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q1250 q1259)
                           have q1261 := Oom.fuse_pos _ _ _ _ _ _ q1247 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1260
                           have q1262 := Oom.fuse_cancel _ _ _ _ _ _ q1234 q1209 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1263 := Oom.fuse_both _ _ _ _ _ _ q1262 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.negSucc 1) rfl
                           have q1264 := Oom.fuse_neg _ _ _ _ _ _ q1263 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1261
                           let q1266 := Oom.L q3
                           let q1267 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1266 q1161)
                           have q1277 := Oom.fuse_left _ _ _ _ _ _ q58 q949 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1278 := Oom.fuse_right _ _ _ _ _ _ q1277 q977 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1279 := Oom.fuse_right _ _ _ _ _ _ q1278 q1152 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1280 := Oom.fuse_left _ _ _ _ _ _ q1279 q1209 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q1281 := Oom.fuse_cancel _ _ _ _ _ _ q1280 q1266 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1282 := Oom.fuse_both _ _ _ _ _ _ q1281 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.ofNat 2) rfl
                           have q1284 := Oom.fuse_right _ _ _ _ _ _ q58 q977 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1285 := Oom.fuse_right _ _ _ _ _ _ q1284 q1152 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1286 := Oom.fuse_cancel _ _ _ _ _ _ q1285 q1266 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1287 := Oom.fuse_both _ _ _ _ _ _ q1286 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.ofNat 1) rfl
                           have q1290 := fun (q1265 : Oom.Miss true q1156 → Oom.Miss true q1158 → Oom.Miss true q1267 → Oom.Miss true q1159 → False) (q1268 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1266
                             (Oom.dot (Int.ofNat 1) q1209 (Oom.dot (Int.ofNat 1) q949 Oom.dotZ)))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1266 Oom.dotZ)) → False) (q1269 : Oom.Miss true q1156)
                             (q1270 : Oom.Miss true q1158) (q1271 : Oom.Miss true q1159) (q1272 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1209 (Oom.dot (Int.negSucc 0) q1152 (Oom.dot (Int.ofNat 1) q977 (Oom.dot
                             (Int.ofNat 1) q949 Oom.dotZ)))))) (q1273 : Oom.Miss true q1162) => have q1275 := (fun (q1274 : Oom.Miss true q1267) => q1265 q1269 q1270 q1274 q1271 :); have q1289 := (fun (q1276 : Oom.Holds true q1267) =>
                             have q1283 := (Oom.fuse_pos _ _ _ _ _ _ q1282 rfl rfl rfl false _ q1272 q1276 :); have q1288 := (Oom.fuse_pos _ _ _ _ _ _ q1287 rfl rfl rfl false _ q1273 q1276 :); (q1268 q1283 q1288 :) :);
                             (Oom.pivot _ _ q1275 q1289 :)
                           let q1292 := Oom.L q4
                           let q1293 := Oom.dot (Int.ofNat 5) Oom.dotU (Oom.dot (Int.negSucc 0) q1292 q1029)
                           have q1302 := Oom.fuse_left _ _ _ _ _ _ q1220 q977 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1303 := Oom.fuse_left _ _ _ _ _ _ q1302 q1152 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1304 := Oom.fuse_cancel _ _ _ _ _ _ q1303 q1292 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1305 := Oom.fuse_both _ _ _ _ _ _ q1304 Oom.dotU (Int.ofNat 2) (Int.ofNat 5) (Int.ofNat 7) (@Eq.refl ℤ (Int.ofNat 7))
                           have q1308 := fun (q1291 : Oom.Miss false q1293 → False) (q1294 : Oom.Miss true q1156 → Oom.Miss true q1158 → Oom.Miss true q1267 → Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot
                             (Int.ofNat 1) q1292 q1161)) → False) (q1295 : Oom.Miss true q1156) (q1296 : Oom.Miss true q1158) (q1297 : Oom.Miss true q1267) (q1298 : Oom.Miss true q1159) => have q1300 := (fun
                             (q1299 : Oom.Miss false q1293) => q1291 q1299 :); have q1307 := (fun (q1301 : Oom.Holds false q1293) => have q1306 := (Oom.fuse_pos _ _ _ _ _ _ q1305 rfl rfl rfl true _ q1298 q1301 :);
                             (q1294 q1295 q1296 q1297 q1306 :) :); (Oom.pivot _ _ q1300 q1307 :)
                           let q1310 := Oom.L (4 * c.k + 2)
                           have q1313 := fun (q1309 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1292 (Oom.dot (Int.ofNat 1) q1310 (Oom.dot (Int.ofNat 1) (Oom.L 3) Oom.dotZ))))) (q1311 : Oom.Miss false (Oom.dot
                             (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1292 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q4)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1292 _ _ _
                             (@Oom.Order.step _ _ _ q1310 _ _ rfl) rfl) q1309) q1311
                           have q1314 := Oom.fuse_left _ _ _ _ _ _ q1234 (Oom.L 3) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1315 := Oom.fuse_left _ _ _ _ _ _ q1314 q1310 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1316 := Oom.fuse_cancel _ _ _ _ _ _ q1315 q1292 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1317 := Oom.fuse_both _ _ _ _ _ _ q1316 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                           have q1318 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (4 * c.k + 2))
                           have q1319 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (4 * c.k))
                           let q1320 := Oom.L (4 * c.k)
                           have q1321 := Oom.fuse_left _ _ _ _ _ _ q1234 (Oom.L c.k) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1322 := Oom.fuse_left _ _ _ _ _ _ q1321 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1323 := Oom.fuse_cancel _ _ _ _ _ _ q1322 q1320 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1324 := Oom.fuse_both _ _ _ _ _ _ q1323 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                           have q1325 := Oom.fuse_left _ _ _ _ _ _ q58 q447 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1326 := Oom.fuse_left _ _ _ _ _ _ q1325 (Oom.L c.k) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1327 := Oom.fuse_cancel _ _ _ _ _ _ q1326 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1328 := Oom.fuse_both _ _ _ _ _ _ q1327 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1329 := Oom.fuse_cancel _ _ _ _ _ _ q1239 (Oom.L c.k) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1330 := Oom.fuse_both _ _ _ _ _ _ q1329 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1331 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.k) q1029)) (Oom.Laws.L_leRow _ _ (Scale.k_upper c))
                           have q1332 := Oom.fuse_pos _ _ _ _ _ _ q1330 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q1331
                           have q1333 := Oom.fuse_pos _ _ _ _ _ _ q1328 rfl rfl rfl true _ q1332 (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4 (@Eq.refl ℕ 4) 2 (@Eq.refl Bool true)))
                           have q1334 := Oom.fuse_neg _ _ _ _ _ _ q1324 rfl rfl rfl false false q1333
                           have q1335 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 62)
                           have q1336 := Oom.fuse_cancel _ _ _ _ _ _ q1335 q447 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1337 := Oom.fuse_both _ _ _ _ _ _ q1336 Oom.dotU (Int.negSucc 2) (Int.negSucc 58) (Int.negSucc 0) rfl
                           have q1338 := Oom.fuse_pos _ _ _ _ _ _ q1337 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1260
                           have q1339 := Oom.fuse_cancel _ _ _ _ _ _ q1234 q1320 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1340 := Oom.fuse_both _ _ _ _ _ _ q1339 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) rfl
                           have q1341 := Oom.fuse_neg _ _ _ _ _ _ q1340 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1338
                           have q1342 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1320 (Oom.dot (Int.ofNat 1) (Oom.L 4) (Oom.dot (Int.ofNat 1) (Oom.L c.k) Oom.dotZ))))) (Oom.Miss false
                             (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1320 Oom.dotZ))) _ (And.left q1319) q1334 q1341
                           have q1343 := Oom.fuse_cancel _ _ _ _ _ _ q1239 q1320 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1344 := Oom.fuse_both _ _ _ _ _ _ q1343 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                           have q1345 := Oom.fuse_pos _ _ _ _ _ _ q1344 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1342)
                           have q1346 := Oom.fuse_left _ _ _ _ _ _ q1234 q1320 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1347 := Oom.fuse_cancel _ _ _ _ _ _ q1346 q1310 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1348 := Oom.fuse_both _ _ _ _ _ _ q1347 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                           have q1349 := Oom.fuse_neg _ _ _ _ _ _ q1348 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1345
                           have q1350 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
                           have q1351 := Oom.fuse_cancel _ _ _ _ _ _ q1350 q447 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1352 := Oom.fuse_both _ _ _ _ _ _ q1351 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                           have q1353 := Oom.fuse_pos _ _ _ _ _ _ q1352 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1260
                           have q1354 := Oom.fuse_cancel _ _ _ _ _ _ q1325 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1355 := Oom.fuse_both _ _ _ _ _ _ q1354 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1356 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                           have q1357 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)) q1356
                           have q1358 := Oom.fuse_pos _ _ _ _ _ _ q1355 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1353 q1357
                           have q1359 := Oom.fuse_cancel _ _ _ _ _ _ q1235 q1310 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1360 := Oom.fuse_both _ _ _ _ _ _ q1359 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                           have q1361 := Oom.fuse_neg _ _ _ _ _ _ q1360 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1358
                           have q1362 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1310 (Oom.dot (Int.ofNat 1) q1320 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q1310 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ (And.left q1318) q1349 q1361
                           have q1363 := Oom.fuse_left _ _ _ _ _ _ q1239 (Oom.L 3) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1364 := Oom.fuse_cancel _ _ _ _ _ _ q1363 q1310 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1365 := Oom.fuse_both _ _ _ _ _ _ q1364 Oom.dotU (Int.negSucc 4) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                           have q1366 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L 3) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1367 := Oom.fuse_both _ _ _ _ _ _ q1366 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                           have q1368 := Oom.fuse_pos _ _ _ _ _ _ q1367 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 3 rfl 2 (@Eq.refl Bool true)))
                           have q1369 := Oom.fuse_pos _ _ _ _ _ _ q1365 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1368 (Oom.FM.Forward.toHolds _ _ q1362)
                           have q1370 := Oom.fuse_neg _ _ _ _ _ _ q1317 rfl rfl rfl false false q1369
                           have q1371 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 65)
                           have q1372 := Oom.fuse_cancel _ _ _ _ _ _ q1371 q447 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1373 := Oom.fuse_both _ _ _ _ _ _ q1372 Oom.dotU (Int.negSucc 5) (Int.negSucc 58) (Int.negSucc 0) rfl
                           have q1374 := Oom.fuse_pos _ _ _ _ _ _ q1373 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q1260
                           have q1375 := Oom.fuse_cancel _ _ _ _ _ _ q1234 q1292 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1376 := Oom.fuse_both _ _ _ _ _ _ q1375 Oom.dotU (Int.negSucc 0) (Int.ofNat 5) (Int.negSucc 5) rfl
                           have q1377 := Oom.fuse_neg _ _ _ _ _ _ q1376 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1374
                           let q1379 := Oom.L q5
                           let q1380 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1379 q1161)
                           have q1389 := Oom.fuse_left _ _ _ _ _ _ q1285 q1266 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1390 := Oom.fuse_cancel _ _ _ _ _ _ q1389 q1379 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1391 := Oom.fuse_both _ _ _ _ _ _ q1390 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                           have q1393 := Oom.fuse_left _ _ _ _ _ _ q1285 q1292 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1394 := Oom.fuse_cancel _ _ _ _ _ _ q1393 q1379 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1395 := Oom.fuse_both _ _ _ _ _ _ q1394 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 2))
                           have q1398 := fun (q1378 : Oom.Miss true q1156 → Oom.Miss true q1380 → Oom.Miss true q1158 → False) (q1381 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1379 (Oom.dot
                             (Int.ofNat 1) q1266 Oom.dotZ))) → Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1379 (Oom.dot (Int.ofNat 1) q1292 Oom.dotZ))) → False) (q1382 : Oom.Miss true q1156)
                             (q1383 : Oom.Miss true q1158) (q1384 : Oom.Miss true q1267) (q1385 : Oom.Miss true (Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.ofNat 1) q1292 q1161))) => have q1387 := (fun (q1386 : Oom.Miss true q1380) =>
                             q1378 q1382 q1386 q1383 :); have q1397 := (fun (q1388 : Oom.Holds true q1380) => have q1392 := (Oom.fuse_pos _ _ _ _ _ _ q1391 (@Eq.refl Bool true) (@Eq.refl Bool true)
                             (@Eq.refl Bool true) false _ q1384 q1388 :); have q1396 := (Oom.fuse_pos _ _ _ _ _ _ q1395 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1385 q1388 :); (q1381 q1392 q1396 :) :);
                             (Oom.pivot _ _ q1387 q1397 :)
                           let q1400 := Oom.L q6
                           let q1401 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1400 q1157)
                           have q1409 := Oom.fuse_left _ _ _ _ _ _ q58 q977 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1410 := Oom.fuse_right _ _ _ _ _ _ q1409 q1152 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1411 := Oom.fuse_left _ _ _ _ _ _ q1410 q1379 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1412 := Oom.fuse_cancel _ _ _ _ _ _ q1411 q1400 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1413 := Oom.fuse_both _ _ _ _ _ _ q1412 Oom.dotU (Int.ofNat 0) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1415 := Oom.fuse_right _ _ _ _ _ _ q58 q1152 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1416 := Oom.fuse_cancel _ _ _ _ _ _ q1415 q1400 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1417 := Oom.fuse_both _ _ _ _ _ _ q1416 Oom.dotU (Int.negSucc 0) (Int.ofNat 1) (Int.ofNat 0) rfl
                           have q1420 := fun (q1399 : Oom.Miss true q1401 → Oom.Miss true q1156 → False) (q1402 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1400 (Oom.dot
                             (Int.ofNat 1) q1379 q1160))) → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1400 Oom.dotZ)) → False) (q1403 : Oom.Miss true q1156) (q1404 : Oom.Miss true q1380)
                             (q1405 : Oom.Miss true q1158) => have q1407 := (fun (q1406 : Oom.Miss true q1401) => q1399 q1406 q1403 :); have q1419 := (fun (q1408 : Oom.Holds true q1401) =>
                             have q1414 := (Oom.fuse_pos _ _ _ _ _ _ q1413 rfl rfl rfl false _ q1404 q1408 :); have q1418 := (Oom.fuse_pos _ _ _ _ _ _ q1417 (@Eq.refl Bool true) (@Eq.refl Bool true)
                             (@Eq.refl Bool true) false _ q1405 q1408 :); (q1402 q1414 q1418 :) :); (Oom.pivot _ _ q1407 q1419 :)
                           let q1422 := Oom.L q8
                           let q1423 := Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1422 q1155)
                           have q1430 := Oom.fuse_right _ _ _ _ _ _ q58 q149 (Int.ofNat 500) (Int.ofNat 500) rfl
                           have q1431 := Oom.fuse_right _ _ _ _ _ _ q1430 q977 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1432 := Oom.fuse_left _ _ _ _ _ _ q1431 q1152 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1433 := Oom.fuse_cancel _ _ _ _ _ _ q1432 q1422 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1434 := Oom.fuse_both _ _ _ _ _ _ q1433 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 2) rfl
                           have q1437 := fun (q1421 : Oom.Miss false q1423 → False) (q1424 : Oom.Miss true q1401 → Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.ofNat 1) q1422 q1157)) → False) (q1425 : Oom.Miss true q1401)
                             (q1426 : Oom.Miss true q1156) => have q1428 := (fun (q1427 : Oom.Miss false q1423) => q1421 q1427 :); have q1436 := (fun (q1429 : Oom.Holds false q1423) =>
                             have q1435 := (Oom.fuse_pos _ _ _ _ _ _ q1434 rfl rfl rfl true _ q1426 q1429 :); (q1424 q1425 q1435 :) :); (Oom.pivot _ _ q1428 q1436 :)
                           have q1438 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q8))
                           have q1439 := Oom.fuse_right _ _ _ _ _ _ q52 q149 (Int.ofNat 500) (Int.negSucc 499) rfl
                           have q1440 := Oom.fuse_right _ _ _ _ _ _ q1439 q977 (Int.ofNat 1) (Int.negSucc 0) rfl
                           let q1441 := Oom.L q7
                           have q1442 := Oom.fuse_left _ _ _ _ _ _ q1440 q1441 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1443 := Oom.fuse_cancel _ _ _ _ _ _ q1442 q1422 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1444 := Oom.fuse_both _ _ _ _ _ _ q1443 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) rfl
                           have q1445 := Oom.fuse_cancel _ _ _ _ _ _ q58 q149 (Int.negSucc 499) (Int.ofNat 500) rfl
                           have q1446 := Oom.fuse_cancel _ _ _ _ _ _ q1445 q977 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1447 := Oom.fuse_cancel _ _ _ _ _ _ q1446 q1441 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1448 := Oom.fuse_both _ _ _ _ _ _ q1447 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           let q1450 := Oom.L (c.s ^ shield 500)
                           have q1453 := fun (q1449 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1441 (Oom.dot (Int.ofNat 1) q1450 q1160)))) (q1451 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q1441 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q7)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1441 _ _ _ (@Oom.Order.step _ _ q977 q1450 _ q1160 rfl) rfl) q1449) q1451
                           have q1454 := Oom.fuse_cancel _ _ _ _ _ _ q1439 q977 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1455 := Oom.fuse_left _ _ _ _ _ _ q1454 q1450 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1456 := Oom.fuse_cancel _ _ _ _ _ _ q1455 q1441 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1457 := Oom.fuse_both _ _ _ _ _ _ q1456 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1458 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ shield 500 :)) _ (shield_eq 500) (@Eq.refl Bool true)
                           have q1459 := Oom.fuse_right _ _ _ _ _ _ q1094 q149 (Int.ofNat 500) (Int.negSucc 0) rfl
                           have q1460 := Oom.fuse_left _ _ _ _ _ _ q1459 q751 (Int.ofNat 500) (Int.ofNat 1) rfl
                           have q1461 := Oom.fuse_cancel _ _ _ _ _ _ q1460 q1450 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1462 := Oom.fuse_both _ _ _ _ _ _ q1461 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1463 := Oom.fuse_neg _ _ _ _ _ _ q1462 rfl rfl rfl false false q770
                           have q1464 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000) (Int.ofNat 1)
                           have q1465 := Oom.fuse_right _ _ _ _ _ _ q1464 q11 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 499999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                           have q1466 := Oom.fuse_cancel _ _ _ _ _ _ q1465 q64 (Int.negSucc 499999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1467 := Oom.fuse_both _ _ _ _ _ _ q1466 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1468 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000000000)
                             (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                           have q1469 := Oom.fuse_cancel _ _ _ _ _ _ q1468 q11 (Int.negSucc 499999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1470 := @Eq.refl ℤ (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q1471 := Oom.fuse_both _ _ _ _ _ _ q1469 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q1470
                           have q1472 := Oom.fuse_pos _ _ _ _ _ _ q1471 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q695
                           have q1473 := Oom.fuse_pos _ _ _ _ _ _ q1467 rfl rfl rfl true _ q1472 q701
                           have q1474 := Oom.fuse_right _ _ _ _ _ _ q1116 q64 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 499999999999999999999999999999999999999) rfl
                           have q1475 := Oom.fuse_cancel _ _ _ _ _ _ q1474 q149 (Int.negSucc 499) (Int.ofNat 1) rfl
                           have q1476 := Oom.fuse_both _ _ _ _ _ _ q1475 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1477 := Oom.fuse_pos _ _ _ _ _ _ q1476 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1473 q703
                           have q1478 := Oom.fuse_cancel _ _ _ _ _ _ q1439 q1450 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1479 := Oom.fuse_both _ _ _ _ _ _ q1478 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                           have q1480 := Oom.fuse_neg _ _ _ _ _ _ q1479 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1477
                           have q1481 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1450 (Oom.dot (Int.ofNat 500) q751 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                             (Oom.dot (Int.negSucc 0) q1450 Oom.dotZ))) _ q1458 q1463 q1480
                           have q1482 := Oom.fuse_cancel _ _ _ _ _ _ q1445 q1450 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1483 := Oom.fuse_both _ _ _ _ _ _ q1482 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1484 := Oom.fuse_pos _ _ _ _ _ _ q1483 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q1481)
                           have q1485 := Oom.fuse_neg _ _ _ _ _ _ q1457 rfl rfl rfl false false q1484
                           have q1486 := Oom.fuse_right _ _ _ _ _ _ q58 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1487 := Oom.fuse_left _ _ _ _ _ _ q1486 q149 (Int.negSucc 499) (Int.negSucc 499) rfl
                           have q1488 := Oom.fuse_cancel _ _ _ _ _ _ q1487 q977 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1489 := Oom.fuse_both _ _ _ _ _ _ q1488 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1490 := Oom.fuse_left _ _ _ _ _ _ q1116 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1491 := Oom.fuse_right _ _ _ _ _ _ q1490 q64 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 499999999999999999999999999999999999999) rfl
                           have q1492 := Oom.fuse_cancel _ _ _ _ _ _ q1491 q149 (Int.negSucc 499) (Int.ofNat 1) rfl
                           have q1493 := Oom.fuse_both _ _ _ _ _ _ q1492 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1494 := Oom.fuse_left _ _ _ _ _ _ q1464 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1495 := Oom.fuse_right _ _ _ _ _ _ q1494 q11 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 499999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                           have q1496 := Oom.fuse_cancel _ _ _ _ _ _ q1495 q64 (Int.negSucc 499999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1497 := Oom.fuse_both _ _ _ _ _ _ q1496 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1498 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                           have q1499 := Oom.fuse_left _ _ _ _ _ _ q1498 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1500 := Oom.fuse_cancel _ _ _ _ _ _ q1499 q11 (Int.negSucc 499999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1501 := Oom.fuse_both _ _ _ _ _ _ q1500 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999)
                             (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) q1470
                           have q1502 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                           have q1503 := Oom.fuse_cancel _ _ _ _ _ _ q1502 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1504 := @Eq.refl ℤ (Int.negSucc 499999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                           have q1505 := Oom.fuse_both _ _ _ _ _ _ q1503 Oom.dotU (Int.negSucc 500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1) (Int.negSucc 0) q1504
                           have q1506 := Oom.fuse_pos _ _ _ _ _ _ q1505 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base n))
                           have q1507 := Oom.fuse_pos _ _ _ _ _ _ q1501 rfl rfl rfl true _ q1506 q695
                           have q1508 := Oom.fuse_pos _ _ _ _ _ _ q1497 rfl rfl rfl true _ q1507 q701
                           have q1509 := Oom.fuse_pos _ _ _ _ _ _ q1493 rfl rfl rfl true _ q1508 q703
                           have q1512 := fun (q1510 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q977 (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ le (@Oom.Order.restore _ _ _ _
                             (@Oom.Order.step _ _ _ q977 _ _ rfl) q1510)
                           have q1513 := Oom.fuse_pos _ _ _ _ _ _ q1489 rfl rfl rfl true _ q1509 (Oom.FM.Forward.toHolds _ _ q1512)
                           have q1514 := Oom.fuse_cancel _ _ _ _ _ _ q1440 q1441 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1515 := Oom.fuse_both _ _ _ _ _ _ q1514 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1516 := Oom.fuse_neg _ _ _ _ _ _ q1515 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1513
                           have q1517 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q1453 q1485 q1516)
                           have q1518 := Oom.fuse_pos _ _ _ _ _ _ q1448 rfl rfl rfl true _ Oom.miss_zero q1517
                           have q1519 := Oom.fuse_neg _ _ _ _ _ _ q1444 rfl rfl rfl false false q1518
                           have q1520 := Oom.fuse_right _ _ _ _ _ _ q58 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1521 := Oom.fuse_left _ _ _ _ _ _ q1520 q149 (Int.negSucc 499) (Int.negSucc 499) rfl
                           have q1522 := Oom.fuse_right _ _ _ _ _ _ q1521 q447 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1523 := Oom.fuse_left _ _ _ _ _ _ q1522 q977 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           let q1524 := Oom.L (c.k * n)
                           have q1525 := Oom.fuse_cancel _ _ _ _ _ _ q1523 q1524 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1526 := Oom.fuse_both _ _ _ _ _ _ q1525 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1527 := Oom.fuse_cancel _ _ _ _ _ _ q58 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1528 := Oom.fuse_left _ _ _ _ _ _ q1527 q149 (Int.negSucc 499) (Int.negSucc 499) rfl
                           have q1529 := Oom.fuse_left _ _ _ _ _ _ q1528 q447 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1530 := Oom.fuse_cancel _ _ _ _ _ _ q1529 q977 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1531 := Oom.fuse_both _ _ _ _ _ _ q1530 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1532 := Oom.fuse_left _ _ _ _ _ _ q1116 q11 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1533 := Oom.fuse_right _ _ _ _ _ _ q1532 q64 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 499999999999999999999999999999999999999) rfl
                           have q1534 := Oom.fuse_cancel _ _ _ _ _ _ q1533 q149 (Int.negSucc 499) (Int.ofNat 1) rfl
                           have q1535 := Oom.fuse_both _ _ _ _ _ _ q1534 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1536 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 500000000000000000000000000000000000000) (Int.ofNat 499999999999999999999999999999999999999999999999999999999999999999999999999)
                           have q1537 := @Eq.refl ℤ (Int.negSucc 499999999999999999999999999999999999999999999999999999999999999999999999998)
                           have q1538 := Oom.fuse_both _ _ _ _ _ _ q1536 q11 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 0) q1537
                           have q1539 := Oom.fuse_cancel _ _ _ _ _ _ q1538 q64 (Int.negSucc 499999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1540 := Oom.fuse_both _ _ _ _ _ _ q1539 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1541 := Oom.fuse_pos _ _ _ _ _ _ q1540 rfl rfl rfl true _ (@Oom.fuse_pos _ _ _ _ q13 _ q34 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ (Oom.miss_neg true
                             (Int.negSucc 0) rfl) q695) q701
                           have q1542 := Oom.fuse_pos _ _ _ _ _ _ q1535 rfl rfl rfl true _ q1541 q703
                           have q1543 := Oom.fuse_left _ _ _ _ _ _ q459 q149 (Int.negSucc 499) (Int.negSucc 499) rfl
                           have q1544 := Oom.fuse_cancel _ _ _ _ _ _ q1543 q447 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1545 := Oom.fuse_both _ _ _ _ _ _ q1544 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1546 := Oom.fuse_pos _ _ _ _ _ _ q1545 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1542 (Oom.FM.Forward.toHolds _ _ q486)
                           have q1547 := Oom.fuse_pos _ _ _ _ _ _ q1531 rfl rfl rfl true _ q1546 (Oom.FM.Forward.toHolds _ _ q1512)
                           have q1548 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.k * n))
                           have q1549 := Oom.fuse_cancel _ _ _ _ _ _ q52 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1550 := Oom.fuse_right _ _ _ _ _ _ q1549 q447 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1551 := Oom.fuse_left _ _ _ _ _ _ q1550 (Oom.L c.k) (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1552 := Oom.fuse_cancel _ _ _ _ _ _ q1551 q1524 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1553 := Oom.fuse_both _ _ _ _ _ _ q1552 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1554 := Oom.fuse_neg _ _ _ _ _ _ q1553 rfl rfl rfl false false q1332
                           have q1555 := Oom.fuse_right _ _ _ _ _ _ q52 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1556 := Oom.fuse_right _ _ _ _ _ _ q1555 q447 (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1557 := Oom.fuse_cancel _ _ _ _ _ _ q1556 q1524 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1558 := Oom.fuse_both _ _ _ _ _ _ q1557 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1559 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 59)
                           have q1560 := Oom.fuse_cancel _ _ _ _ _ _ q1559 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1561 := Oom.fuse_both _ _ _ _ _ _ q1560 Oom.dotU (Int.negSucc 59) (Int.ofNat 1) (Int.negSucc 0) rfl
                           have q1562 := Oom.fuse_pos _ _ _ _ _ _ q1561 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ (Oom.Laws.L_base n))
                           have q1563 := Oom.fuse_left _ _ _ _ _ _ q58 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1564 := Oom.fuse_cancel _ _ _ _ _ _ q1563 q447 (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1565 := Oom.fuse_both _ _ _ _ _ _ q1564 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
                           have q1566 := Oom.fuse_pos _ _ _ _ _ _ q1565 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q1562 q1260
                           have q1567 := Oom.fuse_neg _ _ _ _ _ _ q1558 rfl rfl rfl false false q1566
                           have q1568 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1524 (Oom.dot (Int.ofNat 1) (Oom.L c.k) (Oom.dot (Int.ofNat 1) (Oom.L n) Oom.dotZ))))) (Oom.Miss false
                             (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1524 Oom.dotZ))) _ (And.left q1548) q1554 q1567
                           have q1569 := Oom.fuse_pos _ _ _ _ _ _ q1526 rfl rfl rfl true _ q1547 (Oom.FM.Forward.toHolds _ _ q1568)
                           have q1570 := Oom.fuse_left _ _ _ _ _ _ q1440 q1524 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1571 := Oom.fuse_cancel _ _ _ _ _ _ q1570 q1422 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1572 := Oom.fuse_both _ _ _ _ _ _ q1571 Oom.dotU (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1573 := Oom.fuse_neg _ _ _ _ _ _ q1572 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q1569
                           have q1574 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q1422 (Oom.dot (Int.ofNat 1) q1441 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q1422 (Oom.dot (Int.ofNat 1) q1524 Oom.dotZ)))) _ q1438 q1519 q1573
                           let q1576 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L q9) q1157)
                           have q1582 := Oom.fuse_left _ _ _ _ _ _ q1415 q1400 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1583 := Oom.fuse_cancel _ _ _ _ _ _ q1582 (Oom.L q9) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1584 := Oom.fuse_both _ _ _ _ _ _ q1583 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q1586 := Oom.fuse_left _ _ _ _ _ _ q1415 q1422 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1587 := Oom.fuse_cancel _ _ _ _ _ _ q1586 (Oom.L q9) (Int.negSucc 0) (Int.ofNat 1) rfl
                           have q1588 := Oom.fuse_both _ _ _ _ _ _ q1587 Oom.dotU (Int.ofNat 1) (Int.ofNat 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                           have q1592 := fun (q1575 : Oom.Miss true q1576 → False) (q1577 : Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q9) (Oom.dot (Int.ofNat 1) q1400 Oom.dotZ))) → Oom.Miss false
                             (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L q9) (Oom.dot (Int.ofNat 1) q1422 Oom.dotZ))) → False) (q1578 : Oom.Miss true q1401) (q1579 : Oom.Miss true (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                             (Int.ofNat 1) q1422 q1157))) => have q1590 := (fun (q1581 : Oom.Holds true q1576) => have q1585 := (Oom.fuse_pos _ _ _ _ _ _ q1584 (@Eq.refl Bool true) (@Eq.refl Bool true)
                             (@Eq.refl Bool true) false _ q1578 q1581 :); have q1589 := (Oom.fuse_pos _ _ _ _ _ _ q1588 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q1579 q1581 :); (q1577 q1585 q1589 :) :);
                             (Oom.pivot _ _ (fun (q1580 : Oom.Miss true q1576) => q1575 q1580) q1590 :)
                           have q1596 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q9))
                           have q1601 := fun (q1598 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q1400 (Oom.dot (Int.ofNat 1) q1379 q1160)))) (q1599 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                             (Int.negSucc 0) q1400 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q6)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q1400 _ _ _ (@Oom.Order.step _ _ q977 q1379 _ q1160 rfl) rfl) q1598) q1599
                           have q1602 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q5))
                           have q1605 := And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q3))
                           let q1609 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q977 (Oom.dot (Int.negSucc 0) q949 (Oom.dot (Int.negSucc 0) q902 Oom.dotZ)))
                           have q1616 := Oom.fuse_left _ _ _ _ _ _ q58 q488 (Int.ofNat 1) (Int.ofNat 1) rfl
                           have q1617 := Oom.fuse_right _ _ _ _ _ _ q1616 q902 (Int.negSucc 0) (Int.negSucc 0) rfl
                           have q1618 := Oom.fuse_right _ _ _ _ _ _ q1617 q949 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                           have q1619 := Oom.fuse_cancel _ _ _ _ _ _ q1618 q977 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                           have q1620 := Oom.fuse_both _ _ _ _ _ _ q1619 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                           have q1623 := fun (q1608 : Oom.Miss false q1609 → Oom.Miss false q952 → False) (q1610 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q977 (Oom.dot (Int.ofNat 1) q488 Oom.dotZ))) → False)
                             (q1611 : Oom.Miss false q952) (q1612 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q949 (Oom.dot (Int.negSucc 0) q902 (Oom.dot (Int.ofNat 1) q488 Oom.dotZ))))) => have q1614 := (fun
                             (q1613 : Oom.Miss false q1609) => q1608 q1613 q1611 :); have q1622 := (fun (q1615 : Oom.Holds false q1609) => have q1621 := (Oom.fuse_pos _ _ _ _ _ _ q1620 rfl rfl rfl false _ q1612 q1615 :); (q1610 q1621 :) :);
                             (Oom.pivot _ _ q1614 q1622 :)
                           have q1627 := fun (q1624 : Oom.Miss false q1609) (q1625 : Oom.Miss false q952) => And.left (Oom.Laws.L_div_up _ _ _ (@Eq.refl ℕ q2)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q949 q977 _ _ rfl) q1624) q1625
                           have q1628 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.E_eq c))
                           have q1637 := fun (q1 : Nat.lt (c.E * Scale.tripSave c) q9) => have q1595 := (fun (q1593 : Oom.Miss true q1576) => And.left (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _
                             (@Oom.Order.step _ _ q1152 _ _ q1157 rfl) q1593) :); have q1597 := (Oom.combine _ _ _ q1437 q1574 (Oom.combine _ _ _ q1592 q1595 q1596) :); have q1603 := (Oom.combine _ _ _ q1398
                             (Oom.combine _ _ _ q1420 q1597 q1601) q1602 :); have q1604 := (Oom.combine _ _ _ q1308 (Oom.FM.Forward.lift2 _ _ _ q1313 q1370 q1377) q1603 :); have q1606 := (Oom.combine _ _ _ q1228
                             (Oom.FM.Forward.lift2 _ _ _ q1233 q1244 q1264) (Oom.combine _ _ _ q1290 q1604 q1605) :); have q1607 := (Oom.combine _ _ _ q1066 (Oom.FM.Forward.lift1 _ _ q1070 q1150) (Oom.combine _ _ _ q1202 q1207 q1606) :);
                             have q1629 := (Oom.combine _ _ _ q975 (Oom.combine _ _ _ q1019 q1022 q1607) (Oom.combine _ _ _ q1623 q1627 q1628) :); have q1630 := (Oom.combine _ _ _ q542 (Oom.FM.Forward.lift3 _ _ _ _ q548 q834 q863 q900)
                             (Oom.combine _ _ _ q920 q947 q1629) :); have q1631 := (Oom.combine _ _ _ q432 (Oom.FM.Forward.lift1 _ _ q435 q445) (Oom.combine _ _ _ q474 q486 q1630) :); have q1632 := (Oom.combine _ _ _ q341
                             (Oom.FM.Forward.lift1 _ _ q345 q377) q1631 :); have q1633 := (Oom.combine _ _ _ q276 (Oom.FM.Forward.lift1 _ _ q279 q289) q1632 :); have q1634 := (Oom.combine _ _ _ q193
                             (Oom.FM.Forward.lift1 _ _ q197 q229) q1633 :); have q1635 := (Oom.combine _ _ _ q110 (Oom.FM.Forward.lift1 _ _ q114 q147) q1634 :); (Oom.combine _ _ _ q48 (Oom.FM.Forward.lift1 _ _ q51 q62) q1635 :)
                           exact Nat.le_of_not_gt q1637))
  · exact acc pos (by (set_option backward.isDefEq.respectTransparency false in
                       let q2 := 3 * (4 * c.k + 2)
                       let q3 := c.E * q2
                       let q4 := q3 + c.k * n
                       let q6 := Oom.V c.M
                       let q7 := Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) q6 Oom.dotZ)
                       let q9 := Oom.dot (Int.negSucc 999999999999999999999999999999999999) q6 Oom.dotZ
                       let q10 := Oom.dot (Int.negSucc 0) Oom.dotU q9
                       let q11 := Oom.dot (Int.ofNat 2) Oom.dotU (Oom.dot (Int.negSucc 333333333333333333333333333333333332) q6 Oom.dotZ)
                       have q14 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1000000000000000000000000000000000000000000000000000001)
                       have q15 := Oom.fuse_cancel _ _ _ _ _ _ q14 q6 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q16 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000)
                       have q17 := Oom.fuse_both _ _ _ _ _ _ q15 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q16
                       have q19 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                         (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                       have q20 := Oom.fuse_cancel _ _ _ _ _ _ q19 q6 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                         (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q21 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                       have q22 := Oom.fuse_both _ _ _ _ _ _ q20 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q21
                       have q24 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 333333333333333333333333333333333333) (Int.ofNat 333333333333333333333333333333333332999999999999999998)
                       have q25 := Oom.fuse_cancel _ _ _ _ _ _ q24 q6 (Int.negSucc 333333333333333333333333333333333332) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q26 := @Eq.refl ℤ (Int.negSucc 333333333333333333333333333333333332999999999999999997)
                       have q27 := Oom.fuse_both _ _ _ _ _ _ q25 Oom.dotU (Int.ofNat 2) (Int.negSucc 999999999999999999) (Int.negSucc 0) q26
                       have q31 := fun (q5 : Oom.Miss false q7 → False) (q8 : Oom.Miss false q10 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                         (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q6 Oom.dotZ)) → Oom.Miss true q11 → False) =>
                         have q29 := (fun (q13 : Oom.Holds false q7) => have q18 := (Oom.fuse_pos _ _ _ _ _ _ q17 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q13 :);
                         have q23 := (Oom.fuse_pos _ _ _ _ _ _ q22 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q13 :); have q28 := (Oom.fuse_pos _ _ _ _ _ _ q27
                         (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q13 :); (q8 q18 q23 q28 :) :); (Oom.pivot _ _ (fun (q12 : Oom.Miss false q7) => q5 q12) q29 :)
                       have q34 := fun (q32 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q6 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.M_lower c)
                         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q6 _ _ rfl) q32)
                       have q35 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1)
                       have q36 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q37 := Oom.fuse_cancel _ _ _ _ _ _ q36 q6 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q38 := Oom.fuse_both _ _ _ _ _ _ q37 Oom.dotU (Int.ofNat 0) (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) (@Eq.refl ℤ (Int.ofNat 1000000000000000000))
                       have q39 := Oom.Laws.V_num _ _ (shield_eq 1000000000000000000)
                       have q40 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 999999999999999999) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000)) Oom.dotZ)) (And.right q39)
                       have q41 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 1)
                       have q42 := Oom.fuse_cancel _ _ _ _ _ _ q41 (Oom.V (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q43 := Oom.fuse_both _ _ _ _ _ _ q42 Oom.dotU (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) (Int.ofNat 0) rfl
                       have q44 := Oom.fuse_pos _ _ _ _ _ _ q43 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q40
                       have q45 := Oom.fuse_neg _ _ _ _ _ _ q38 rfl rfl rfl false false q44
                       let q47 := Oom.V c.S
                       let q48 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q47 (Oom.dot (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q6 Oom.dotZ))
                       have q55 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                       have q56 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                       have q57 := Oom.fuse_right _ _ _ _ _ _ q55 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                         (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q56
                       have q58 := Oom.fuse_cancel _ _ _ _ _ _ q57 q47 (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q59 := Oom.fuse_both _ _ _ _ _ _ q58 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q63 := fun (q46 : Oom.Miss false q48 → False) (q49 : Oom.Miss false q10 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                         (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q47 Oom.dotZ)) → Oom.Miss true q11 → False) (q50 : Oom.Miss false q10) (q51 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                         (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q6 Oom.dotZ))) (q52 : Oom.Miss true q11) =>
                         have q61 := (fun (q54 : Oom.Holds false q48) => have q60 := (Oom.fuse_pos _ _ _ _ _ _ q59 rfl rfl rfl false _ q51 q54 :); (q49 q50 q60 q52 :) :); (Oom.pivot _ _ (fun (q53 : Oom.Miss false q48) => q46 q53) q61 :)
                       let q65 := Oom.V (shield 1000000000000000000 * c.dS)
                       have q67 := fun (q64 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q47 (Oom.dot (Int.negSucc 0) q65 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.S_lower c) (@Oom.Order.restore _ _ _ _
                         (@Oom.Order.step _ _ q65 q47 _ _ rfl) q64)
                       have q68 := Oom.fuse_right _ _ _ _ _ _ q35 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) rfl
                       have q69 := Oom.fuse_left _ _ _ _ _ _ q68 q65 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q70 := Oom.fuse_cancel _ _ _ _ _ _ q69 q47 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q71 := Oom.fuse_both _ _ _ _ _ _ q70 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q72 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 1000000000000000000)
                       have q73 := Oom.fuse_right _ _ _ _ _ _ q72 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                       have q74 := Oom.fuse_left _ _ _ _ _ _ q73 (Oom.V c.dS) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                       have q75 := Oom.fuse_cancel _ _ _ _ _ _ q74 q65 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q76 := Oom.fuse_both _ _ _ _ _ _ q75 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       let q78 := Oom.V (shield 1000000000000000000 * c.R)
                       have q80 := fun (q77 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dS) (Oom.dot (Int.negSucc 0) q78 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dS_lower c) (@Oom.Order.restore _ _ _ _
                         (@Oom.Order.step _ _ q78 _ _ _ rfl) q77)
                       have q81 := Oom.fuse_right _ _ _ _ _ _ q35 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) rfl
                       have q82 := Oom.fuse_left _ _ _ _ _ _ q81 q78 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q83 := Oom.fuse_cancel _ _ _ _ _ _ q82 (Oom.V c.dS) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q84 := Oom.fuse_both _ _ _ _ _ _ q83 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q85 := Oom.fuse_right _ _ _ _ _ _ q72 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                       have q86 := Oom.fuse_left _ _ _ _ _ _ q85 (Oom.V c.R) (Int.negSucc 999999999999999999) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 999999999999999999))
                       have q87 := Oom.fuse_cancel _ _ _ _ _ _ q86 q78 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q88 := Oom.fuse_both _ _ _ _ _ _ q87 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       let q90 := Oom.V (shield 1000000000000000000 * c.R0)
                       have q92 := fun (q89 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R) (Oom.dot (Int.negSucc 0) q90 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.R_lower c) (@Oom.Order.restore _ _ _ _
                         (@Oom.Order.step _ _ q90 _ _ _ rfl) q89)
                       have q93 := Oom.fuse_right _ _ _ _ _ _ q35 q6 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                       have q94 := Oom.fuse_left _ _ _ _ _ _ q93 q90 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q95 := Oom.fuse_cancel _ _ _ _ _ _ q94 (Oom.V c.R) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q96 := Oom.fuse_both _ _ _ _ _ _ q95 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q97 := Oom.fuse_right _ _ _ _ _ _ q72 q6 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                       have q98 := Oom.fuse_left _ _ _ _ _ _ q97 (Oom.V c.R0) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                       have q99 := Oom.fuse_cancel _ _ _ _ _ _ q98 q90 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q100 := Oom.fuse_both _ _ _ _ _ _ q99 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q103 := fun (q101 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.R0) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.M)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                         (Scale.R0_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q101)
                       have q104 := Oom.fuse_right _ _ _ _ _ _ q35 q6 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                       have q105 := Oom.fuse_left _ _ _ _ _ _ q104 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q106 := Oom.fuse_cancel _ _ _ _ _ _ q105 (Oom.V c.R0) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q107 := Oom.fuse_both _ _ _ _ _ _ q106 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q108 := Oom.fuse_cancel _ _ _ _ _ _ q41 q6 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                       have q109 := Oom.fuse_cancel _ _ _ _ _ _ q108 (Oom.V (shield 1000000000000000000 * c.M)) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q110 := Oom.fuse_both _ _ _ _ _ _ q109 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q111 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.M)) (Oom.dot (Int.negSucc 999999999999999999) q6 Oom.dotZ)))
                         (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                       have q112 := Oom.fuse_pos _ _ _ _ _ _ q110 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q111
                       have q113 := Oom.fuse_neg _ _ _ _ _ _ q107 rfl rfl rfl false false q112
                       have q114 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q103 q113)
                       have q115 := Oom.fuse_cancel _ _ _ _ _ _ q108 (Oom.V c.R0) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q116 := Oom.fuse_both _ _ _ _ _ _ q115 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q117 := Oom.fuse_pos _ _ _ _ _ _ q116 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q114
                       have q118 := Oom.fuse_neg _ _ _ _ _ _ q100 rfl rfl rfl false false q117
                       have q119 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q90 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R0) Oom.dotZ)))) _
                         (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q118
                       have q120 := Oom.fuse_cancel _ _ _ _ _ _ q41 q6 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                       have q121 := Oom.fuse_cancel _ _ _ _ _ _ q120 q90 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q122 := Oom.fuse_both _ _ _ _ _ _ q121 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q123 := Oom.fuse_pos _ _ _ _ _ _ q122 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q119)
                       have q124 := Oom.fuse_neg _ _ _ _ _ _ q96 rfl rfl rfl false false q123
                       have q125 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q92 q124)
                       have q126 := Oom.fuse_cancel _ _ _ _ _ _ q120 (Oom.V c.R) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q127 := Oom.fuse_both _ _ _ _ _ _ q126 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q128 := Oom.fuse_pos _ _ _ _ _ _ q127 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q125
                       have q129 := Oom.fuse_neg _ _ _ _ _ _ q88 rfl rfl rfl false false q128
                       have q130 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q78 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.R) Oom.dotZ)))) _
                         (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q129
                       have q131 := Oom.fuse_cancel _ _ _ _ _ _ q41 q6 (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                       have q132 := Oom.fuse_cancel _ _ _ _ _ _ q131 q78 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q133 := Oom.fuse_both _ _ _ _ _ _ q132 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q134 := Oom.fuse_pos _ _ _ _ _ _ q133 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q130)
                       have q135 := Oom.fuse_neg _ _ _ _ _ _ q84 rfl rfl rfl false false q134
                       have q136 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q80 q135)
                       have q137 := Oom.fuse_cancel _ _ _ _ _ _ q131 (Oom.V c.dS) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q138 := Oom.fuse_both _ _ _ _ _ _ q137 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q139 := Oom.fuse_pos _ _ _ _ _ _ q138 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q136
                       have q140 := Oom.fuse_neg _ _ _ _ _ _ q76 rfl rfl rfl false false q139
                       have q141 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q65 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dS) Oom.dotZ)))) _
                         (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q140
                       have q142 := Oom.fuse_cancel _ _ _ _ _ _ q41 q6 (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000)
                         (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                       have q143 := Oom.fuse_cancel _ _ _ _ _ _ q142 q65 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q144 := Oom.fuse_both _ _ _ _ _ _ q143 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q145 := Oom.fuse_pos _ _ _ _ _ _ q144 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q141)
                       have q146 := Oom.fuse_neg _ _ _ _ _ _ q71 rfl rfl rfl false false q145
                       let q148 := Oom.V c.dp
                       let q149 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q148 (Oom.dot (Int.negSucc 999999999999999999) q47 Oom.dotZ))
                       have q156 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001000000000000000000000000000000010000) (Int.ofNat 1)
                       have q157 := @Eq.refl ℤ (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995)
                       have q158 := Oom.fuse_both _ _ _ _ _ _ q156 q47 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q157
                       have q159 := Oom.fuse_cancel _ _ _ _ _ _ q158 q148 (Int.negSucc 1000000000000000001000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q160 := Oom.fuse_both _ _ _ _ _ _ q159 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q164 := fun (q147 : Oom.Miss false q149 → False) (q150 : Oom.Miss false q10 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999) q148
                         (Oom.dot (Int.ofNat 4) q47 Oom.dotZ))) → Oom.Miss true q11 → False) (q151 : Oom.Miss false q10) (q152 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot
                         (Int.negSucc 1000000000000000001000000000000000000000000000000009999999999999999999995) q47 Oom.dotZ))) (q153 : Oom.Miss true q11) => have q162 := (fun (q155 : Oom.Holds false q149) =>
                         have q161 := (Oom.fuse_pos _ _ _ _ _ _ q160 rfl rfl rfl false _ q152 q155 :); (q150 q151 q161 q153 :) :); (Oom.pivot _ _ (fun (q154 : Oom.Miss false q149) => q147 q154) q162 :)
                       have q167 := fun (q165 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q148 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.S)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                         (Scale.dp_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q148 _ _ rfl) q165)
                       have q168 := Oom.fuse_right _ _ _ _ _ _ q35 q47 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                       have q169 := Oom.fuse_left _ _ _ _ _ _ q168 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q170 := Oom.fuse_cancel _ _ _ _ _ _ q169 q148 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q171 := Oom.fuse_both _ _ _ _ _ _ q170 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q172 := Oom.fuse_cancel _ _ _ _ _ _ q41 q47 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                       have q173 := Oom.fuse_cancel _ _ _ _ _ _ q172 (Oom.V (shield 1000000000000000000 * c.S)) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q174 := Oom.fuse_both _ _ _ _ _ _ q173 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q175 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.S)) (Oom.dot (Int.negSucc 999999999999999999) q47 Oom.dotZ)))
                         (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                       have q176 := Oom.fuse_pos _ _ _ _ _ _ q174 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q175
                       have q177 := Oom.fuse_neg _ _ _ _ _ _ q171 rfl rfl rfl false false q176
                       let q179 := Oom.V c.dT
                       let q180 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q179 (Oom.dot (Int.negSucc 999999999999999999999999999999999999) q148 Oom.dotZ))
                       let q182 := Oom.dot (Int.negSucc 9999) q148 (Oom.dot (Int.ofNat 4) q47 Oom.dotZ)
                       have q188 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000001) (Int.ofNat 1)
                       have q189 := Oom.fuse_left _ _ _ _ _ _ q188 q47 (Int.ofNat 4) (Int.ofNat 4) rfl
                       have q190 := Oom.fuse_both _ _ _ _ _ _ q189 q148 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000001000000000000000000000000000000009999) rfl
                       have q191 := Oom.fuse_cancel _ _ _ _ _ _ q190 q179 (Int.negSucc 1000000000000000000) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q192 := Oom.fuse_both _ _ _ _ _ _ q191 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                       have q196 := fun (q178 : Oom.Miss false q180 → False) (q181 : Oom.Miss false q10 → Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000000) q179 q182)) → Oom.Miss true q11 → False)
                         (q183 : Oom.Miss false q10) (q184 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 1000000000000000001000000000000000000000000000000009999) q148 (Oom.dot (Int.ofNat 4) q47 Oom.dotZ))))
                         (q185 : Oom.Miss true q11) => have q194 := (fun (q187 : Oom.Holds false q180) => have q193 := (Oom.fuse_pos _ _ _ _ _ _ q192 rfl rfl rfl false _ q184 q187 :); (q181 q183 q193 q185 :) :);
                         (Oom.pivot _ _ (fun (q186 : Oom.Miss false q180) => q178 q186) q194 :)
                       let q198 := Oom.V (shield 1000000000000000000 * c.dJ)
                       have q200 := fun (q197 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q179 (Oom.dot (Int.negSucc 0) q198 Oom.dotZ)))) => Oom.Laws.V_le _ _ (Scale.dT_lower c) (@Oom.Order.restore _ _ _ _
                         (@Oom.Order.step _ _ q198 q179 _ _ rfl) q197)
                       have q201 := Oom.fuse_right _ _ _ _ _ _ q35 q148 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000000000000000000000) rfl
                       have q202 := Oom.fuse_left _ _ _ _ _ _ q201 q198 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q203 := Oom.fuse_cancel _ _ _ _ _ _ q202 q179 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q204 := Oom.fuse_both _ _ _ _ _ _ q203 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q205 := Oom.fuse_right _ _ _ _ _ _ q72 q148 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1000000000000000000) rfl
                       have q206 := Oom.fuse_left _ _ _ _ _ _ q205 (Oom.V c.dJ) (Int.negSucc 999999999999999999) (Int.negSucc 0) rfl
                       have q207 := Oom.fuse_cancel _ _ _ _ _ _ q206 q198 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q208 := Oom.fuse_both _ _ _ _ _ _ q207 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q211 := fun (q209 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V c.dJ) (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dp)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                         (Scale.dJ_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q209)
                       have q212 := Oom.fuse_right _ _ _ _ _ _ q35 q148 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                       have q213 := Oom.fuse_left _ _ _ _ _ _ q212 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q214 := Oom.fuse_cancel _ _ _ _ _ _ q213 (Oom.V c.dJ) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q215 := Oom.fuse_both _ _ _ _ _ _ q214 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q216 := Oom.fuse_cancel _ _ _ _ _ _ q41 q148 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                       have q217 := Oom.fuse_cancel _ _ _ _ _ _ q216 (Oom.V (shield 1000000000000000000 * c.dp)) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q218 := Oom.fuse_both _ _ _ _ _ _ q217 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q219 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dp)) (Oom.dot (Int.negSucc 999999999999999999) q148 Oom.dotZ)))
                         (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                       have q220 := Oom.fuse_pos _ _ _ _ _ _ q218 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q219
                       have q221 := Oom.fuse_neg _ _ _ _ _ _ q215 rfl rfl rfl false false q220
                       have q222 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q211 q221)
                       have q223 := Oom.fuse_cancel _ _ _ _ _ _ q216 (Oom.V c.dJ) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q224 := Oom.fuse_both _ _ _ _ _ _ q223 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q225 := Oom.fuse_pos _ _ _ _ _ _ q224 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q222
                       have q226 := Oom.fuse_neg _ _ _ _ _ _ q208 rfl rfl rfl false false q225
                       have q227 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q198 (Oom.dot (Int.negSucc 999999999999999999) (Oom.V c.dJ) Oom.dotZ)))) _
                         (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000)) q226
                       have q228 := Oom.fuse_cancel _ _ _ _ _ _ q41 q148 (Int.ofNat 1000000000000000000000000000000000000) (Int.negSucc 999999999999999999999999999999999999) rfl
                       have q229 := Oom.fuse_cancel _ _ _ _ _ _ q228 q198 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q230 := Oom.fuse_both _ _ _ _ _ _ q229 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q231 := Oom.fuse_pos _ _ _ _ _ _ q230 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q227)
                       have q232 := Oom.fuse_neg _ _ _ _ _ _ q204 rfl rfl rfl false false q231
                       let q234 := Oom.V c.h
                       let q235 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q234 (Oom.dot (Int.negSucc 999999999999999999) q179 Oom.dotZ))
                       let q237 := Oom.dot (Int.negSucc 0) q234 (Oom.dot (Int.negSucc 0) q179 q182)
                       let q238 := Oom.dot (Int.negSucc 0) Oom.dotU q237
                       have q244 := Oom.fuse_left _ _ _ _ _ _ q41 q47 (Int.ofNat 4) (Int.ofNat 4) rfl
                       have q245 := Oom.fuse_left _ _ _ _ _ _ q244 q148 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                       have q246 := Oom.fuse_both _ _ _ _ _ _ q245 q179 (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000) rfl
                       have q247 := Oom.fuse_cancel _ _ _ _ _ _ q246 q234 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q248 := Oom.fuse_both _ _ _ _ _ _ q247 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                       have q252 := fun (q233 : Oom.Miss false q235 → False) (q236 : Oom.Miss false q10 → Oom.Miss false q238 → Oom.Miss true q11 → False) (q239 : Oom.Miss false q10) (q240 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU
                         (Oom.dot (Int.negSucc 1000000000000000000) q179 q182))) (q241 : Oom.Miss true q11) => have q250 := (fun (q243 : Oom.Holds false q235) => have q249 := (Oom.fuse_pos _ _ _ _ _ _ q248 rfl rfl rfl false _ q240 q243 :);
                         (q236 q239 q249 q241 :) :); (Oom.pivot _ _ (fun (q242 : Oom.Miss false q235) => q233 q242) q250 :)
                       have q255 := fun (q253 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q234 (Oom.dot (Int.negSucc 0) (Oom.V (shield 1000000000000000000 * c.dT)) Oom.dotZ)))) => Oom.Laws.V_le _ _
                         (Scale.h_lower c) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q234 _ _ rfl) q253)
                       have q256 := Oom.fuse_right _ _ _ _ _ _ q35 q179 (Int.negSucc 999999999999999999) (Int.ofNat 1000000000000000000) rfl
                       have q257 := Oom.fuse_left _ _ _ _ _ _ q256 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q258 := Oom.fuse_cancel _ _ _ _ _ _ q257 q234 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q259 := Oom.fuse_both _ _ _ _ _ _ q258 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q260 := Oom.fuse_cancel _ _ _ _ _ _ q41 q179 (Int.ofNat 1000000000000000000) (Int.negSucc 999999999999999999) rfl
                       have q261 := Oom.fuse_cancel _ _ _ _ _ _ q260 (Oom.V (shield 1000000000000000000 * c.dT)) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q262 := Oom.fuse_both _ _ _ _ _ _ q261 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q263 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.V (shield 1000000000000000000 * c.dT)) (Oom.dot (Int.negSucc 999999999999999999) q179 Oom.dotZ)))
                         (@Oom.Laws.V_mul_l_lo _ _ _ rfl 1000000000000000000 (shield_eq 1000000000000000000))
                       have q264 := Oom.fuse_pos _ _ _ _ _ _ q262 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q263
                       have q265 := Oom.fuse_neg _ _ _ _ _ _ q259 rfl rfl rfl false false q264
                       let q267 := Oom.L c.M
                       let q268 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.ofNat 1) q267 q9)
                       have q276 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 3)
                       have q277 := Oom.fuse_both _ _ _ _ _ _ q276 q6 (Int.ofNat 1) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 333333333333333333333333333333333332) rfl
                       have q278 := Oom.fuse_cancel _ _ _ _ _ _ q277 q267 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q279 := Oom.fuse_both _ _ _ _ _ _ q278 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.ofNat 2) (@Eq.refl ℤ (Int.ofNat 6))
                       have q282 := fun (q266 : Oom.Miss false q10 → Oom.Miss false q238 → Oom.Miss true q268 → False) (q269 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q267 (Oom.dot
                         (Int.ofNat 1) q6 Oom.dotZ))) → False) (q270 : Oom.Miss false q10) (q271 : Oom.Miss false q238) (q272 : Oom.Miss true q11) => have q274 := (fun (q273 : Oom.Miss true q268) => q266 q270 q271 q273 :); have q281 := (fun
                         (q275 : Oom.Holds true q268) => have q280 := (Oom.fuse_pos _ _ _ _ _ _ q279 rfl rfl rfl false _ q272 q275 :); (q269 q280 :) :); (Oom.pivot _ _ q274 q281 :)
                       let q284 := Oom.L (c.T * c.P)
                       let q285 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q284 q237)
                       let q287 := Oom.dot (Int.negSucc 0) q284 Oom.dotZ
                       let q288 := Oom.dot (Int.negSucc 0) Oom.dotU q287
                       have q294 := Oom.fuse_right _ _ _ _ _ _ q41 q47 (Int.ofNat 4) (Int.ofNat 4) rfl
                       have q295 := Oom.fuse_right _ _ _ _ _ _ q294 q148 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                       have q296 := Oom.fuse_right _ _ _ _ _ _ q295 q179 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q297 := Oom.fuse_right _ _ _ _ _ _ q296 q234 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q298 := Oom.fuse_cancel _ _ _ _ _ _ q297 q284 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q299 := Oom.fuse_both _ _ _ _ _ _ q298 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                       have q303 := fun (q283 : Oom.Miss false q285 → False) (q286 : Oom.Miss false q10 → Oom.Miss false q288 → Oom.Miss true q268 → False) (q289 : Oom.Miss false q10) (q290 : Oom.Miss false q238)
                         (q291 : Oom.Miss true q268) => have q301 := (fun (q293 : Oom.Holds false q285) => have q300 := (Oom.fuse_pos _ _ _ _ _ _ q299 rfl rfl rfl false _ q290 q293 :); (q286 q289 q300 q291 :) :);
                         (Oom.pivot _ _ (fun (q292 : Oom.Miss false q285) => q283 q292) q301 :)
                       let q305 := Oom.L c.P
                       have q309 := fun (q304 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q284 (Oom.dot (Int.negSucc 0) q305 (Oom.dot (Int.negSucc 0) (Oom.L c.T) Oom.dotZ))))) (q306 : Oom.Miss false (Oom.dot
                         (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.T) Oom.dotZ))) (q307 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q305 Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl
                         (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q284 _ _ _ (@Oom.Order.step _ _ _ q305 _ _ rfl) rfl) q304) q306 q307
                       have q310 := Oom.fuse_right _ _ _ _ _ _ q35 q47 (Int.ofNat 4) (Int.negSucc 3) rfl
                       have q311 := Oom.fuse_right _ _ _ _ _ _ q310 q148 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                       have q312 := Oom.fuse_right _ _ _ _ _ _ q311 q179 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q313 := Oom.fuse_left _ _ _ _ _ _ q312 (Oom.L c.T) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q314 := Oom.fuse_right _ _ _ _ _ _ q313 q234 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q315 := Oom.fuse_left _ _ _ _ _ _ q314 q305 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q316 := Oom.fuse_cancel _ _ _ _ _ _ q315 q284 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q317 := Oom.fuse_both _ _ _ _ _ _ q316 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q318 := Oom.fuse_cancel _ _ _ _ _ _ q41 q47 (Int.negSucc 3) (Int.ofNat 4) rfl
                       have q319 := Oom.fuse_cancel _ _ _ _ _ _ q318 q148 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                       have q320 := Oom.fuse_left _ _ _ _ _ _ q319 q179 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q321 := Oom.fuse_left _ _ _ _ _ _ q320 (Oom.L c.T) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q322 := Oom.fuse_cancel _ _ _ _ _ _ q321 q234 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q323 := Oom.fuse_cancel _ _ _ _ _ _ q322 q305 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q324 := Oom.fuse_both _ _ _ _ _ _ q323 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q327 := fun (q325 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.T) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dT)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                         (Oom.eq_bwd _ _ (Scale.T_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q325)
                       have q328 := Oom.fuse_right _ _ _ _ _ _ q35 q179 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q329 := Oom.fuse_left _ _ _ _ _ _ q328 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q330 := Oom.fuse_cancel _ _ _ _ _ _ q329 (Oom.L c.T) (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q331 := Oom.fuse_both _ _ _ _ _ _ q330 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q332 := Oom.fuse_cancel _ _ _ _ _ _ q41 q179 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q333 := Oom.fuse_cancel _ _ _ _ _ _ q332 (Oom.L (2 ^ c.dT) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q334 := Oom.fuse_both _ _ _ _ _ _ q333 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q335 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dT :))
                       have q336 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dT)) (Oom.dot (Int.negSucc 0) q179 Oom.dotZ)) :) q335
                       have q337 := Oom.fuse_pos _ _ _ _ _ _ q334 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q336
                       have q338 := Oom.fuse_neg _ _ _ _ _ _ q331 rfl rfl rfl false false q337
                       have q339 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q327 q338)
                       have q340 := Oom.fuse_cancel _ _ _ _ _ _ q332 (Oom.L c.T) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q341 := Oom.fuse_both _ _ _ _ _ _ q340 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q342 := Oom.fuse_pos _ _ _ _ _ _ q341 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q339
                       let q344 := Oom.L (2 ^ c.h * c.h / c.s ^ 4)
                       have q346 := fun (q343 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q305 (Oom.dot (Int.negSucc 0) q344 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (@Oom.eq_le _ _ (@Oom.eq_bwd _ _ (@Scale.P_eq c)))
                         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q344 q305 _ _ rfl) q343)
                       have q347 := Oom.fuse_right _ _ _ _ _ _ q311 q234 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q348 := Oom.fuse_left _ _ _ _ _ _ q347 q344 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q349 := Oom.fuse_cancel _ _ _ _ _ _ q348 q305 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q350 := Oom.fuse_both _ _ _ _ _ _ q349 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       let q352 := Oom.L (c.s ^ 4)
                       let q353 := Oom.L (2 ^ c.h * c.h)
                       let q355 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q352 Oom.dotZ)
                       have q356 := Oom.binary_num _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                       have q357 := Oom.binary_eq _ _ (Scale.p_eq c) (Binary.pow c.dp q356)
                       have q358 := Oom.binary_eq _ _ (Scale.h_eq c) (Binary.pow (shield 10000) q357)
                       have q359 := Oom.binary_eq _ _ (Scale.s_eq c) (Binary.pow c.S q356)
                       have q361 := fun (q351 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q344 (Oom.dot (Int.ofNat 1) q352 (Oom.dot (Int.negSucc 0) q353 Oom.dotZ))))) (q354 : Oom.Miss false q355) =>
                         Oom.Laws.L_div_exact _ _ _ rfl (Binary.mul (Binary.pow c.h q356) q358) (Binary.pow 4 q359) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q344 _ _ _ (@Oom.Order.step _ _ q353 q352 _ _ rfl) rfl) q351) q354
                       have q362 := Oom.fuse_left _ _ _ _ _ _ q347 q353 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q363 := Oom.fuse_left _ _ _ _ _ _ q362 q352 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 1))
                       have q364 := Oom.fuse_cancel _ _ _ _ _ _ q363 q344 (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q365 := Oom.fuse_both _ _ _ _ _ _ q364 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q366 := Oom.fuse_left _ _ _ _ _ _ q318 q148 (Int.ofNat 10000) (Int.ofNat 10000) rfl
                       have q367 := Oom.fuse_left _ _ _ _ _ _ q366 q234 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q368 := Oom.fuse_left _ _ _ _ _ _ q367 q353 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q369 := Oom.fuse_cancel _ _ _ _ _ _ q368 q352 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q370 := Oom.fuse_both _ _ _ _ _ _ q369 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q371 := Oom.fuse_cancel _ _ _ _ _ _ q41 q148 (Int.ofNat 10000) (Int.negSucc 9999) rfl
                       have q372 := Oom.fuse_cancel _ _ _ _ _ _ q371 q234 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q373 := Oom.fuse_cancel _ _ _ _ _ _ q372 q353 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q374 := Oom.fuse_both _ _ _ _ _ _ q373 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       let q376 := Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.h)) Oom.dotZ
                       have q380 := fun (q375 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q353 (Oom.dot (Int.negSucc 0) (Oom.L c.h) q376)))) (q377 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU q376))
                         (q378 : Oom.Miss false (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.h) Oom.dotZ))) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q353 _ _ _
                         (@Oom.Order.step _ _ _ _ _ q376 rfl) rfl) q375) q377 q378
                       have q381 := Oom.fuse_right _ _ _ _ _ _ q35 q148 (Int.negSucc 9999) (Int.ofNat 10000) rfl
                       have q382 := Oom.fuse_right _ _ _ _ _ _ q381 q234 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q383 := Oom.fuse_left _ _ _ _ _ _ q382 (Oom.L (2 ^ c.h) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q384 := Oom.fuse_left _ _ _ _ _ _ q383 (Oom.L c.h) (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q385 := Oom.fuse_cancel _ _ _ _ _ _ q384 q353 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q386 := Oom.fuse_both _ _ _ _ _ _ q385 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q387 := Oom.fuse_left _ _ _ _ _ _ q371 q234 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q388 := Oom.fuse_left _ _ _ _ _ _ q387 (Oom.L (2 ^ c.h) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q389 := Oom.fuse_cancel _ _ _ _ _ _ q388 (Oom.L c.h) (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q390 := Oom.fuse_both _ _ _ _ _ _ q389 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q391 := Oom.fuse_cancel _ _ _ _ _ _ q41 q234 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q392 := Oom.fuse_cancel _ _ _ _ _ _ q391 (Oom.L (2 ^ c.h) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q393 := Oom.fuse_both _ _ _ _ _ _ q392 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q394 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.h :))
                       have q395 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.h)) (Oom.dot (Int.negSucc 0) q234 Oom.dotZ)) :) q394
                       have q396 := Oom.fuse_pos _ _ _ _ _ _ q393 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q395
                       let q398 := Oom.L (c.p ^ shield 10000)
                       have q400 := fun (q397 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.h) (Oom.dot (Int.negSucc 0) q398 Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _
                         (Scale.h_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q398 _ _ _ rfl) q397)
                       have q401 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.p ^ shield 10000 :)) _ (shield_eq 10000) (@Eq.refl Bool true)
                       have q402 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 10000)
                       have q403 := Oom.fuse_right _ _ _ _ _ _ q402 q148 (Int.negSucc 9999) (Int.ofNat 1) rfl
                       have q404 := Oom.fuse_left _ _ _ _ _ _ q403 (Oom.L c.p) (Int.negSucc 9999) (Int.negSucc 0) rfl
                       have q405 := Oom.fuse_cancel _ _ _ _ _ _ q404 q398 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q406 := Oom.fuse_both _ _ _ _ _ _ q405 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q409 := fun (q407 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.p) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.dp)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                         (Oom.eq_bwd _ _ (Scale.p_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q407)
                       have q410 := Oom.fuse_right _ _ _ _ _ _ q35 q148 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q411 := Oom.fuse_left _ _ _ _ _ _ q410 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q412 := Oom.fuse_cancel _ _ _ _ _ _ q411 (Oom.L c.p) (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q413 := Oom.fuse_both _ _ _ _ _ _ q412 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q414 := Oom.fuse_cancel _ _ _ _ _ _ q41 q148 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q415 := Oom.fuse_cancel _ _ _ _ _ _ q414 (Oom.L (2 ^ c.dp) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q416 := Oom.fuse_both _ _ _ _ _ _ q415 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q417 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.dp :))
                       have q418 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.dp)) (Oom.dot (Int.negSucc 0) q148 Oom.dotZ)) :) q417
                       have q419 := Oom.fuse_pos _ _ _ _ _ _ q416 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q418
                       have q420 := Oom.fuse_neg _ _ _ _ _ _ q413 rfl rfl rfl false false q419
                       have q421 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q409 q420)
                       have q422 := Oom.fuse_cancel _ _ _ _ _ _ q414 (Oom.L c.p) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q423 := Oom.fuse_both _ _ _ _ _ _ q422 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q424 := Oom.fuse_pos _ _ _ _ _ _ q423 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q421
                       have q425 := Oom.fuse_neg _ _ _ _ _ _ q406 rfl rfl rfl false false q424
                       have q426 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q398 (Oom.dot (Int.negSucc 9999) (Oom.L c.p) Oom.dotZ)))) _ q401 q425
                       have q427 := Oom.fuse_cancel _ _ _ _ _ _ q371 q398 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q428 := Oom.fuse_both _ _ _ _ _ _ q427 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q429 := Oom.fuse_pos _ _ _ _ _ _ q428 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q426)
                       have q430 := Oom.fuse_left _ _ _ _ _ _ q381 q398 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q431 := Oom.fuse_cancel _ _ _ _ _ _ q430 (Oom.L c.h) (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q432 := Oom.fuse_both _ _ _ _ _ _ q431 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q433 := Oom.fuse_neg _ _ _ _ _ _ q432 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q429
                       have q434 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q400 q433)
                       have q435 := Oom.fuse_pos _ _ _ _ _ _ q390 rfl rfl rfl true _ q396 q434
                       have q436 := Oom.fuse_neg _ _ _ _ _ _ q386 rfl rfl rfl false false q435
                       have q437 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000) (Int.ofNat 1)
                       have q438 := Oom.fuse_right _ _ _ _ _ _ q437 q148 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                       have q439 := Oom.fuse_cancel _ _ _ _ _ _ q438 q179 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q440 := Oom.fuse_both _ _ _ _ _ _ q439 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q441 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                       have q442 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                       have q443 := Oom.fuse_right _ _ _ _ _ _ q441 q47 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) q442
                       have q444 := Oom.fuse_cancel _ _ _ _ _ _ q443 q148 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q445 := Oom.fuse_both _ _ _ _ _ _ q444 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q446 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000) (Int.ofNat 1)
                       have q447 := @Eq.refl ℤ (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                       have q448 := Oom.fuse_right _ _ _ _ _ _ q446 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                         (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) q447
                       have q449 := Oom.fuse_cancel _ _ _ _ _ _ q448 q47 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q450 := Oom.fuse_both _ _ _ _ _ _ q449 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q451 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q34 q45)
                       have q452 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                       have q453 := Oom.fuse_cancel _ _ _ _ _ _ q452 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999)
                         (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q454 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                       have q455 := Oom.fuse_both _ _ _ _ _ _ q453 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q454
                       have q456 := Oom.fuse_pos _ _ _ _ _ _ q455 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q451
                       have q457 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q67 q146)
                       have q458 := Oom.fuse_pos _ _ _ _ _ _ q450 rfl rfl rfl false _ q456 q457
                       have q459 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q167 q177)
                       have q460 := Oom.fuse_pos _ _ _ _ _ _ q445 rfl rfl rfl false _ q458 q459
                       have q461 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q200 q232)
                       have q462 := Oom.fuse_pos _ _ _ _ _ _ q440 rfl rfl rfl false _ q460 q461
                       have q463 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q255 q265)
                       have q464 := Oom.fuse_right _ _ _ _ _ _ q41 q179 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                       have q465 := Oom.fuse_cancel _ _ _ _ _ _ q464 q234 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q466 := Oom.fuse_both _ _ _ _ _ _ q465 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q467 := Oom.fuse_pos _ _ _ _ _ _ q466 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q462 q463
                       have q468 := Oom.fuse_right _ _ _ _ _ _ q41 q234 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q469 := Oom.fuse_cancel _ _ _ _ _ _ q468 (Oom.L (2 ^ c.h) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q470 := Oom.fuse_both _ _ _ _ _ _ q469 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                       have q471 := Oom.fuse_pos _ _ _ _ _ _ q470 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q467 q395
                       let q472 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q353 (Oom.dot (Int.negSucc 0) q234 (Oom.dot (Int.negSucc 9999) q148 Oom.dotZ)))
                       have q473 := Oom.FM.Forward.constImp (Oom.Miss false q472) _ q471
                       have q474 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000) (Int.ofNat 1)
                       have q475 := Oom.fuse_right _ _ _ _ _ _ q474 q47 (Int.negSucc 999999999999999999) (Int.negSucc 9999999999999999999999) rfl
                       have q476 := Oom.fuse_cancel _ _ _ _ _ _ q475 q148 (Int.negSucc 9999) (Int.ofNat 1) rfl
                       have q477 := Oom.fuse_both _ _ _ _ _ _ q476 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q478 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000) (Int.ofNat 1)
                       have q479 := Oom.fuse_right _ _ _ _ _ _ q478 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                         (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                       have q480 := Oom.fuse_cancel _ _ _ _ _ _ q479 q47 (Int.negSucc 9999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q481 := Oom.fuse_both _ _ _ _ _ _ q480 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q482 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                         (Int.ofNat 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                       have q483 := Oom.fuse_cancel _ _ _ _ _ _ q482 q6 (Int.negSucc 9999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q484 := @Eq.refl ℤ (Int.negSucc 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                       have q485 := Oom.fuse_both _ _ _ _ _ _ q483 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q484
                       have q486 := Oom.fuse_pos _ _ _ _ _ _ q485 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q451
                       have q487 := Oom.fuse_pos _ _ _ _ _ _ q481 rfl rfl rfl false _ q486 q457
                       have q488 := Oom.fuse_pos _ _ _ _ _ _ q477 rfl rfl rfl false _ q487 q459
                       have q489 := Oom.fuse_right _ _ _ _ _ _ q41 q148 (Int.negSucc 9999) (Int.negSucc 9999) rfl
                       have q490 := Oom.fuse_cancel _ _ _ _ _ _ q489 (Oom.L c.h) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q491 := Oom.fuse_both _ _ _ _ _ _ q490 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                       have q492 := Oom.fuse_pos _ _ _ _ _ _ q491 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q488 q434
                       have q493 := Oom.FM.Forward.constImp (Oom.Miss false q472) _ q492
                       have q494 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift3 _ _ _ _ q380 q436 q473 q493)
                       have q495 := Oom.fuse_pos _ _ _ _ _ _ q374 rfl rfl rfl true _ Oom.miss_zero q494
                       have q496 := Oom.Laws.L_powRow_up _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                       have q497 := Oom.fuse_nil (Int.ofNat 1) (Int.negSucc 0) (Int.ofNat 4)
                       have q498 := Oom.fuse_right _ _ _ _ _ _ q497 q47 (Int.ofNat 4) (Int.negSucc 0) rfl
                       have q499 := Oom.fuse_left _ _ _ _ _ _ q498 (Oom.L c.s) (Int.ofNat 4) (Int.ofNat 1) rfl
                       have q500 := Oom.fuse_cancel _ _ _ _ _ _ q499 q352 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q501 := Oom.fuse_both _ _ _ _ _ _ q500 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q502 := Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Scale.s_eq c))
                       have q503 := Oom.fuse_right _ _ _ _ _ _ q35 q47 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q504 := Oom.fuse_left _ _ _ _ _ _ q503 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q505 := Oom.fuse_cancel _ _ _ _ _ _ q504 (Oom.L c.s) (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q506 := Oom.fuse_both _ _ _ _ _ _ q505 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q507 := Oom.fuse_cancel _ _ _ _ _ _ q41 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q508 := Oom.fuse_cancel _ _ _ _ _ _ q507 (Oom.L (2 ^ c.S) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q509 := Oom.fuse_both _ _ _ _ _ _ q508 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q510 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.S :))
                       have q511 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) (Oom.dot (Int.ofNat 1) q47 Oom.dotZ)) :) q510
                       have q512 := Oom.fuse_pos _ _ _ _ _ _ q509 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q511
                       have q513 := Oom.fuse_neg _ _ _ _ _ _ q506 rfl rfl rfl false false q512
                       have q514 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.s) (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) Oom.dotZ))) :) _ q502 q513
                       have q515 := Oom.fuse_cancel _ _ _ _ _ _ q507 (Oom.L c.s) (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q516 := Oom.fuse_both _ _ _ _ _ _ q515 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q517 := Oom.fuse_pos _ _ _ _ _ _ q516 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q514)
                       have q518 := Oom.fuse_neg _ _ _ _ _ _ q501 rfl rfl rfl false false q517
                       have q519 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4) (Int.ofNat 1)
                       have q520 := Oom.fuse_right _ _ _ _ _ _ q519 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                         (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                       have q521 := Oom.fuse_cancel _ _ _ _ _ _ q520 q47 (Int.negSucc 3) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q522 := Oom.fuse_both _ _ _ _ _ _ q521 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q523 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000)
                         (Int.ofNat 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                       have q524 := Oom.fuse_cancel _ _ _ _ _ _ q523 q6 (Int.negSucc 3999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q525 := @Eq.refl ℤ (Int.negSucc 4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                       have q526 := Oom.fuse_both _ _ _ _ _ _ q524 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q525
                       have q527 := Oom.fuse_pos _ _ _ _ _ _ q526 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q451
                       have q528 := Oom.fuse_pos _ _ _ _ _ _ q522 rfl rfl rfl true _ q527 q457
                       have q529 := Oom.fuse_cancel _ _ _ _ _ _ q310 q352 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q530 := Oom.fuse_both _ _ _ _ _ _ q529 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                       have q531 := Oom.fuse_neg _ _ _ _ _ _ q530 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q528
                       have q532 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q352 (Oom.dot (Int.ofNat 4) (Oom.L c.s) Oom.dotZ)))) (Oom.Miss false q355) _ q496 q518 q531
                       have q533 := Oom.fuse_pos _ _ _ _ _ _ q370 rfl rfl rfl true _ q495 (Oom.FM.Forward.toHolds _ _ q532)
                       have q534 := Oom.fuse_neg _ _ _ _ _ _ q365 rfl rfl rfl false false q533
                       have q535 := Oom.Laws.L_powRow_lo _ _ _ (@Eq.refl ℕ (c.s ^ 4 :)) _ (@Eq.refl ℕ 4) (@Eq.refl Bool true)
                       have q536 := Oom.fuse_right _ _ _ _ _ _ q497 q47 (Int.negSucc 3) (Int.ofNat 1) rfl
                       have q537 := Oom.fuse_left _ _ _ _ _ _ q536 (Oom.L c.s) (Int.negSucc 3) (Int.negSucc 0) rfl
                       have q538 := Oom.fuse_cancel _ _ _ _ _ _ q537 q352 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q539 := Oom.fuse_both _ _ _ _ _ _ q538 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q542 := fun (q540 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.s) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.S)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                         (Oom.eq_bwd _ _ (Scale.s_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q540)
                       have q543 := Oom.fuse_right _ _ _ _ _ _ q35 q47 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q544 := Oom.fuse_left _ _ _ _ _ _ q543 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q545 := Oom.fuse_cancel _ _ _ _ _ _ q544 (Oom.L c.s) (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q546 := Oom.fuse_both _ _ _ _ _ _ q545 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q547 := Oom.fuse_cancel _ _ _ _ _ _ q41 q47 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q548 := Oom.fuse_cancel _ _ _ _ _ _ q547 (Oom.L (2 ^ c.S) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q549 := Oom.fuse_both _ _ _ _ _ _ q548 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q550 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.S :))
                       have q551 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.S)) (Oom.dot (Int.negSucc 0) q47 Oom.dotZ)) :) q550
                       have q552 := Oom.fuse_pos _ _ _ _ _ _ q549 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q551
                       have q553 := Oom.fuse_neg _ _ _ _ _ _ q546 rfl rfl rfl false false q552
                       have q554 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q542 q553)
                       have q555 := Oom.fuse_cancel _ _ _ _ _ _ q547 (Oom.L c.s) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q556 := Oom.fuse_both _ _ _ _ _ _ q555 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q557 := Oom.fuse_pos _ _ _ _ _ _ q556 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q554
                       have q558 := Oom.fuse_neg _ _ _ _ _ _ q539 rfl rfl rfl false false q557
                       have q559 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q352 (Oom.dot (Int.negSucc 3) (Oom.L c.s) Oom.dotZ)))) _ q535 q558
                       have q560 := Oom.fuse_right _ _ _ _ _ _ q41 q47 (Int.negSucc 3) (Int.negSucc 3) rfl
                       have q561 := Oom.fuse_cancel _ _ _ _ _ _ q560 q352 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q562 := Oom.fuse_both _ _ _ _ _ _ q561 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                       have q563 := Oom.fuse_pos _ _ _ _ _ _ q526 rfl rfl rfl false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q451
                       have q564 := Oom.fuse_pos _ _ _ _ _ _ q522 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q563 q457
                       have q565 := Oom.fuse_pos _ _ _ _ _ _ q562 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q564 (Oom.FM.Forward.toHolds _ _ q559)
                       have q566 := Oom.FM.Forward.constImp (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q344 (Oom.dot (Int.negSucc 0) q234 q182)))) _ q565
                       have q567 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q361 q534 q566)
                       have q568 := Oom.fuse_cancel _ _ _ _ _ _ q319 q234 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q569 := Oom.fuse_cancel _ _ _ _ _ _ q568 q344 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q570 := Oom.fuse_both _ _ _ _ _ _ q569 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q571 := Oom.fuse_pos _ _ _ _ _ _ q570 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q567
                       have q572 := Oom.fuse_neg _ _ _ _ _ _ q350 rfl rfl rfl false false q571
                       have q573 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q346 q572)
                       have q574 := Oom.fuse_pos _ _ _ _ _ _ q324 rfl rfl rfl true _ q342 q573
                       have q575 := Oom.fuse_neg _ _ _ _ _ _ q317 rfl rfl rfl false false q574
                       have q576 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000) (Int.ofNat 1)
                       have q577 := Oom.fuse_right _ _ _ _ _ _ q576 q47 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999999999999999999999999999999999999999) rfl
                       have q578 := Oom.fuse_cancel _ _ _ _ _ _ q577 q148 (Int.negSucc 999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q579 := Oom.fuse_both _ _ _ _ _ _ q578 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q580 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                         (Int.ofNat 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                       have q581 := Oom.fuse_cancel _ _ _ _ _ _ q580 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ
                         (Int.ofNat 0))
                       have q582 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                       have q583 := Oom.fuse_both _ _ _ _ _ _ q581 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q582
                       have q584 := Oom.fuse_pos _ _ _ _ _ _ q583 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q451
                       have q585 := Oom.fuse_right _ _ _ _ _ _ q441 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                         (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999999) rfl
                       have q586 := Oom.fuse_cancel _ _ _ _ _ _ q585 q47 (Int.negSucc 999999999999999999999999999999999999999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q587 := Oom.fuse_both _ _ _ _ _ _ q586 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q588 := Oom.fuse_pos _ _ _ _ _ _ q587 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q584 q457
                       have q589 := Oom.fuse_pos _ _ _ _ _ _ q579 rfl rfl rfl false _ q588 q459
                       have q590 := Oom.fuse_right _ _ _ _ _ _ q41 q148 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                       have q591 := Oom.fuse_cancel _ _ _ _ _ _ q590 q179 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q592 := Oom.fuse_both _ _ _ _ _ _ q591 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q593 := Oom.fuse_pos _ _ _ _ _ _ q592 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q589 q461
                       have q594 := Oom.fuse_right _ _ _ _ _ _ q41 q179 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q595 := Oom.fuse_cancel _ _ _ _ _ _ q594 (Oom.L c.T) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q596 := Oom.fuse_both _ _ _ _ _ _ q595 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                       have q597 := Oom.fuse_pos _ _ _ _ _ _ q596 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q593 q339
                       have q598 := Oom.FM.Forward.constImp (Oom.Miss false q285) _ q597
                       have q599 := Oom.fuse_left _ _ _ _ _ _ q437 q47 (Int.ofNat 4) (Int.ofNat 4) rfl
                       have q600 := Oom.fuse_both _ _ _ _ _ _ q599 q148 (Int.negSucc 9999) (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999) rfl
                       have q601 := Oom.fuse_cancel _ _ _ _ _ _ q600 q179 (Int.negSucc 999999999999999999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q602 := Oom.fuse_both _ _ _ _ _ _ q601 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q603 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000010000) (Int.ofNat 1)
                       have q604 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995)
                       have q605 := Oom.fuse_both _ _ _ _ _ _ q603 q47 (Int.ofNat 4) (Int.negSucc 999999999999999999) (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) q604
                       have q606 := Oom.fuse_cancel _ _ _ _ _ _ q605 q148 (Int.negSucc 1000000000000000000000000000000000000000000000000009999) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q607 := Oom.fuse_both _ _ _ _ _ _ q606 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q608 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996) (Int.ofNat 1)
                       have q609 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                       have q610 := Oom.fuse_right _ _ _ _ _ _ q608 q6 (Int.negSucc 999999999999999999999999999999999999999999999999999999999999999999999999)
                         (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999) q609
                       have q611 := Oom.fuse_cancel _ _ _ _ _ _ q610 q47 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q612 := Oom.fuse_both _ _ _ _ _ _ q611 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q613 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000)
                         (Int.ofNat 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001)
                       have q614 := Oom.fuse_cancel _ _ _ _ _ _ q613 q6 (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999995999999999999999999999999999999999999999999999999999999999999999999999999)
                         (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q615 := @Eq.refl ℤ (Int.negSucc 1000000000000000000000000000000000000000000000000009999999999999999999996000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
                       have q616 := Oom.fuse_both _ _ _ _ _ _ q614 Oom.dotU (Int.negSucc 0) (Int.negSucc 999999999999999999) (Int.negSucc 0) q615
                       have q617 := Oom.fuse_pos _ _ _ _ _ _ q616 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ (Oom.miss_neg false (Int.negSucc 0) rfl) q451
                       have q618 := Oom.fuse_pos _ _ _ _ _ _ q612 rfl rfl rfl false _ q617 q457
                       have q619 := Oom.fuse_pos _ _ _ _ _ _ q607 rfl rfl rfl false _ q618 q459
                       have q620 := Oom.fuse_pos _ _ _ _ _ _ q602 rfl rfl rfl false _ q619 q461
                       have q621 := Oom.fuse_right _ _ _ _ _ _ q245 q179 (Int.negSucc 999999999999999999) (Int.negSucc 999999999999999999) rfl
                       have q622 := Oom.fuse_cancel _ _ _ _ _ _ q621 q234 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q623 := Oom.fuse_both _ _ _ _ _ _ q622 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q624 := Oom.fuse_pos _ _ _ _ _ _ q623 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q620 q463
                       have q625 := Oom.fuse_right _ _ _ _ _ _ q295 q234 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q626 := Oom.fuse_cancel _ _ _ _ _ _ q625 q305 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q627 := Oom.fuse_both _ _ _ _ _ _ q626 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q628 := Oom.fuse_pos _ _ _ _ _ _ q627 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q624 q573
                       have q629 := Oom.FM.Forward.constImp (Oom.Miss false q285) _ q628
                       let q631 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r) q9)
                       let q633 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r) Oom.dotZ)
                       let q634 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.r) (Oom.dot (Int.ofNat 1) q267 Oom.dotZ))
                       have q640 := Oom.fuse_right _ _ _ _ _ _ q41 q6 (Int.negSucc 999999999999999999999999999999999999) (Int.negSucc 999999999999999999999999999999999999) rfl
                       have q641 := Oom.fuse_cancel _ _ _ _ _ _ q640 (Oom.L c.r) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q642 := Oom.fuse_both _ _ _ _ _ _ q641 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                       have q644 := Oom.fuse_left _ _ _ _ _ _ q640 q267 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q645 := Oom.fuse_cancel _ _ _ _ _ _ q644 (Oom.L c.r) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q646 := Oom.fuse_both _ _ _ _ _ _ q645 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) (@Eq.refl ℤ (Int.ofNat 6))
                       have q650 := fun (q630 : Oom.Miss false q631 → False) (q632 : Oom.Miss false q633 → Oom.Miss false q288 → Oom.Miss true q634 → False) (q635 : Oom.Miss false q10) (q636 : Oom.Miss false q288)
                         (q637 : Oom.Miss true q268) => have q648 := (fun (q639 : Oom.Holds false q631) => have q643 := (Oom.fuse_pos _ _ _ _ _ _ q642 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q635 q639 :);
                         have q647 := (Oom.fuse_pos _ _ _ _ _ _ q646 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q637 q639 :); (q632 q643 q636 q647 :) :);
                         (Oom.pivot _ _ (fun (q638 : Oom.Miss false q631) => q630 q638) q648 :)
                       have q653 := fun (q651 : (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L c.r) (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.R)) Oom.dotZ))) :)) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _
                         (Oom.eq_bwd _ _ (Scale.r_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) q651)
                       have q654 := Oom.Laws.L_powTwo_lo _ _ (@Eq.refl ℕ (2 ^ c.R :))
                       have q655 := Oom.fuse_left _ _ _ _ _ _ q93 (Oom.V c.R) (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q656 := Oom.fuse_cancel _ _ _ _ _ _ q655 (Oom.L (2 ^ c.R) :) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q657 := Oom.fuse_both _ _ _ _ _ _ q656 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q658 := Oom.fuse_neg _ _ _ _ _ _ q657 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q128
                       have q659 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.R)) (Oom.dot (Int.negSucc 0) (Oom.V c.R) Oom.dotZ))) :) _ q654 q658
                       have q660 := Oom.fuse_cancel _ _ _ _ _ _ q120 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q661 := Oom.fuse_both _ _ _ _ _ _ q660 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q662 := Oom.fuse_pos _ _ _ _ _ _ q661 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero (Oom.FM.Forward.toHolds _ _ q659)
                       have q663 := Oom.fuse_left _ _ _ _ _ _ q93 (Oom.L (2 ^ c.R) :) (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q664 := Oom.fuse_cancel _ _ _ _ _ _ q663 (Oom.L c.r) (Int.ofNat 1) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q665 := Oom.fuse_both _ _ _ _ _ _ q664 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q666 := Oom.fuse_neg _ _ _ _ _ _ q665 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q662
                       let q668 := Oom.L c.E
                       let q669 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q668 q287)
                       let q671 := Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q668 Oom.dotZ)
                       have q677 := Oom.fuse_right _ _ _ _ _ _ q41 q284 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q678 := Oom.fuse_cancel _ _ _ _ _ _ q677 q668 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q679 := Oom.fuse_both _ _ _ _ _ _ q678 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) rfl
                       have q683 := fun (q667 : Oom.Miss false q669 → False) (q670 : Oom.Miss false q633 → Oom.Miss false q671 → Oom.Miss true q634 → False) (q672 : Oom.Miss false q633) (q673 : Oom.Miss false q288)
                         (q674 : Oom.Miss true q634) => have q681 := (fun (q676 : Oom.Holds false q669) => have q680 := (Oom.fuse_pos _ _ _ _ _ _ q679 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false _ q673 q676 :);
                         (q670 q672 q680 q674 :) :); (Oom.pivot _ _ (fun (q675 : Oom.Miss false q669) => q667 q675) q681 :)
                       have q686 := fun (q684 : Oom.Miss false q669) => Oom.Laws.L_leRow _ _ (Oom.eq_le _ _ (Oom.eq_bwd _ _ (Scale.E_eq c))) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q284 q668 _ q287 rfl) q684)
                       let q688 := Oom.L (c.r * c.E)
                       let q689 := Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q688 (Oom.dot (Int.negSucc 0) q668 (Oom.dot (Int.negSucc 0) (Oom.L c.r) Oom.dotZ)))
                       let q691 := Oom.dot (Int.ofNat 1) q668 (Oom.dot (Int.ofNat 1) q267 Oom.dotZ)
                       have q698 := Oom.fuse_left _ _ _ _ _ _ q41 q267 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q699 := Oom.fuse_right _ _ _ _ _ _ q698 (Oom.L c.r) (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q700 := Oom.fuse_cancel _ _ _ _ _ _ q699 q668 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q701 := Oom.fuse_cancel _ _ _ _ _ _ q700 q688 (Int.negSucc 0) (Int.ofNat 1) (@Eq.refl ℤ (Int.ofNat 0))
                       have q702 := Oom.fuse_both _ _ _ _ _ _ q701 Oom.dotU (Int.ofNat 6) (Int.ofNat 0) (Int.ofNat 6) rfl
                       have q705 := fun (q687 : Oom.Miss false q689 → Oom.Miss false q633 → Oom.Miss false q671 → False) (q690 : Oom.Miss true (Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) q688 q691)) → False)
                         (q692 : Oom.Miss false q633) (q693 : Oom.Miss false q671) (q694 : Oom.Miss true q634) => have q696 := (fun (q695 : Oom.Miss false q689) => q687 q695 q692 q693 :); have q704 := (fun (q697 : Oom.Holds false q689) =>
                         have q703 := (Oom.fuse_pos _ _ _ _ _ _ q702 rfl rfl rfl true _ q694 q697 :); (q690 q703 :) :); (Oom.pivot _ _ q696 q704 :)
                       have q710 := fun (q706 : Oom.Miss false q689) (q707 : Oom.Miss false q633) (q708 : Oom.Miss false q671) => Oom.Laws.L_mulRow_lo _ _ _ rfl (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q688 _ _ _
                         (@Oom.Order.step _ _ _ q668 _ _ rfl) rfl) q706) q707 q708
                       let q712 := Oom.L q4
                       let q713 := Oom.dot (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) q712 q691)
                       have q718 := Oom.fuse_right _ _ _ _ _ _ q41 q267 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q719 := Oom.fuse_right _ _ _ _ _ _ q718 q668 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q720 := Oom.fuse_left _ _ _ _ _ _ q719 q688 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q721 := Oom.fuse_cancel _ _ _ _ _ _ q720 q712 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q722 := Oom.fuse_both _ _ _ _ _ _ q721 Oom.dotU (Int.ofNat 0) (Int.ofNat 6) (Int.ofNat 6) rfl
                       have q726 := fun (q711 : Oom.Miss false q713 → False) (q714 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q712 (Oom.dot (Int.negSucc 0) q688 Oom.dotZ))) → False) (q715 : Oom.Miss true (Oom.dot
                         (Int.ofNat 6) Oom.dotU (Oom.dot (Int.negSucc 0) q688 q691))) => have q724 := (fun (q717 : Oom.Holds false q713) => have q723 := (Oom.fuse_pos _ _ _ _ _ _ q722 rfl rfl rfl true _ q715 q717 :); (q714 q723 :) :);
                         (Oom.pivot _ _ (fun (q716 : Oom.Miss false q713) => q711 q716) q724 :)
                       have q727 := And.left (Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ q4))
                       have q728 := Oom.fuse_right _ _ _ _ _ _ q35 q267 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q729 := Oom.fuse_right _ _ _ _ _ _ q728 q668 (Int.ofNat 1) (Int.negSucc 0) rfl
                       let q730 := Oom.L q3
                       have q731 := Oom.fuse_left _ _ _ _ _ _ q729 q730 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q732 := Oom.fuse_cancel _ _ _ _ _ _ q731 q712 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q733 := Oom.fuse_both _ _ _ _ _ _ q732 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) rfl
                       have q734 := Oom.fuse_cancel _ _ _ _ _ _ q41 q267 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q735 := Oom.fuse_cancel _ _ _ _ _ _ q734 q668 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q736 := Oom.fuse_cancel _ _ _ _ _ _ q735 q730 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q737 := Oom.fuse_both _ _ _ _ _ _ q736 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       let q739 := Oom.L q2
                       have q742 := fun (q738 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q730 (Oom.dot (Int.ofNat 1) q739 (Oom.dot (Int.ofNat 1) q668 Oom.dotZ))))) (q740 : Oom.Miss false (Oom.dot
                         (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q730 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q3)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q730 _ _ _
                         (@Oom.Order.step _ _ q668 q739 _ _ rfl) rfl) q738) q740
                       have q743 := Oom.fuse_cancel _ _ _ _ _ _ q728 q668 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q744 := Oom.fuse_left _ _ _ _ _ _ q743 q739 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q745 := Oom.fuse_cancel _ _ _ _ _ _ q744 q730 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q746 := Oom.fuse_both _ _ _ _ _ _ q745 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                       let q748 := Oom.L (4 * c.k + 2)
                       have q751 := fun (q747 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q739 (Oom.dot (Int.ofNat 1) q748 (Oom.dot (Int.ofNat 1) (Oom.L 3) Oom.dotZ))))) (q749 : Oom.Miss false (Oom.dot
                         (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q739 Oom.dotZ))) => And.left (Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ q2)) (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q739 _ _ _
                         (@Oom.Order.step _ _ _ q748 _ _ rfl) rfl) q747) q749
                       have q752 := Oom.fuse_left _ _ _ _ _ _ q728 (Oom.L 3) (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q753 := Oom.fuse_left _ _ _ _ _ _ q752 q748 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q754 := Oom.fuse_cancel _ _ _ _ _ _ q753 q739 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q755 := Oom.fuse_both _ _ _ _ _ _ q754 Oom.dotU (Int.ofNat 0) (Int.ofNat 5) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                       have q756 := Oom.Laws.L_add_up _ _ _ (@Eq.refl ℕ (4 * c.k + 2))
                       let q758 := Oom.L (4 * c.k)
                       have q760 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (4 * c.k))
                       have q762 := fun (q757 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q758 (Oom.dot (Int.ofNat 1) (Oom.L c.k) (Oom.dot (Int.ofNat 1) (Oom.L 4) Oom.dotZ))))) (q759 : Oom.Miss false (Oom.dot
                         (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q758 Oom.dotZ))) => And.left q760 (@Oom.Order.restore _ _ _ _ (@Oom.Order.ins _ q758 _ _ _ (@Oom.Order.step _ _ _ _ _ _ rfl) rfl) q757) q759
                       have q763 := Oom.fuse_left _ _ _ _ _ _ q728 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q764 := Oom.fuse_left _ _ _ _ _ _ q763 (Oom.L c.k) (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q765 := Oom.fuse_cancel _ _ _ _ _ _ q764 q758 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q766 := Oom.fuse_both _ _ _ _ _ _ q765 Oom.dotU (Int.ofNat 0) (Int.ofNat 2) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                       have q767 := Oom.fuse_left _ _ _ _ _ _ q734 (Oom.L 4) (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q768 := Oom.fuse_cancel _ _ _ _ _ _ q767 (Oom.L c.k) (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q769 := Oom.fuse_both _ _ _ _ _ _ q768 Oom.dotU (Int.negSucc 1) (Int.ofNat 0) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                       have q770 := Oom.fuse_cancel _ _ _ _ _ _ q41 (Oom.L 4) (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q771 := Oom.fuse_both _ _ _ _ _ _ q770 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                       have q772 := Oom.fuse_pos _ _ _ _ _ _ q771 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 4 (@Eq.refl ℕ 4) 2 (@Eq.refl Bool true)))
                       have q773 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L c.k) (Oom.dot (Int.ofNat 1) q267 Oom.dotZ))) (Oom.Laws.L_leRow _ _ (Scale.k_upper c))
                       have q774 := Oom.fuse_pos _ _ _ _ _ _ q769 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q772 q773
                       have q775 := Oom.fuse_neg _ _ _ _ _ _ q766 rfl rfl rfl false false q774
                       have q776 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 62)
                       have q777 := Oom.fuse_cancel _ _ _ _ _ _ q776 q267 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q778 := Oom.fuse_both _ _ _ _ _ _ q777 Oom.dotU (Int.negSucc 2) (Int.negSucc 58) (Int.negSucc 0) rfl
                       have q781 := fun (q779 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q267 (Oom.dot (Int.negSucc 0) (Oom.L (shield 1000000000000000000)) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ (Scale.M_lower c)
                         (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ _ q267 _ _ rfl) q779)
                       have q782 := Oom.fuse_left _ _ _ _ _ _ q35 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q783 := Oom.fuse_cancel _ _ _ _ _ _ q782 q267 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q784 := Oom.fuse_both _ _ _ _ _ _ q783 Oom.dotU (Int.ofNat 0) (Int.negSucc 58) (Int.ofNat 59) (@Eq.refl ℤ (Int.ofNat 59))
                       have q785 := Oom.fuse_cancel _ _ _ _ _ _ q41 (Oom.L (shield 1000000000000000000)) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q786 := Oom.fuse_both _ _ _ _ _ _ q785 Oom.dotU (Int.ofNat 59) (Int.negSucc 58) (Int.ofNat 0) rfl
                       have q787 := Oom.Laws.L_num_lo _ _ (shield_eq 1000000000000000000) 59 rfl
                       have q788 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.negSucc 58) Oom.dotU (Oom.dot (Int.ofNat 1) (Oom.L (shield 1000000000000000000)) Oom.dotZ)) q787
                       have q789 := Oom.fuse_pos _ _ _ _ _ _ q786 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q788
                       have q790 := Oom.fuse_neg _ _ _ _ _ _ q784 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q789
                       have q791 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift1 _ _ q781 q790)
                       have q792 := Oom.fuse_pos _ _ _ _ _ _ q778 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q791
                       have q793 := Oom.fuse_cancel _ _ _ _ _ _ q728 q758 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q794 := Oom.fuse_both _ _ _ _ _ _ q793 Oom.dotU (Int.negSucc 0) (Int.ofNat 2) (Int.negSucc 2) rfl
                       have q795 := Oom.fuse_neg _ _ _ _ _ _ q794 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q792
                       have q796 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q762 q775 q795)
                       have q797 := Oom.fuse_cancel _ _ _ _ _ _ q734 q758 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q798 := Oom.fuse_both _ _ _ _ _ _ q797 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                       have q799 := Oom.fuse_pos _ _ _ _ _ _ q798 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q796
                       have q800 := Oom.fuse_left _ _ _ _ _ _ q728 q758 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q801 := Oom.fuse_cancel _ _ _ _ _ _ q800 q748 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q802 := Oom.fuse_both _ _ _ _ _ _ q801 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                       have q803 := Oom.fuse_neg _ _ _ _ _ _ q802 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q799
                       have q804 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 60)
                       have q805 := Oom.fuse_cancel _ _ _ _ _ _ q804 q267 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q806 := Oom.fuse_both _ _ _ _ _ _ q805 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 0) rfl
                       have q807 := Oom.fuse_pos _ _ _ _ _ _ q806 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q791
                       have q808 := Oom.fuse_left _ _ _ _ _ _ q41 q267 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q809 := Oom.fuse_cancel _ _ _ _ _ _ q808 (Oom.L 2) (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q810 := Oom.fuse_both _ _ _ _ _ _ q809 Oom.dotU (Int.negSucc 1) (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q811 := Oom.Laws.L_num_up _ _ (@Eq.refl ℕ 2) 1 (@Eq.refl Bool true)
                       have q812 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L 2) Oom.dotZ)) q811
                       have q813 := Oom.fuse_pos _ _ _ _ _ _ q810 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q807 q812
                       have q814 := Oom.fuse_left _ _ _ _ _ _ q728 (Oom.L 2) (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q815 := Oom.fuse_cancel _ _ _ _ _ _ q814 q748 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q816 := Oom.fuse_both _ _ _ _ _ _ q815 Oom.dotU (Int.ofNat 1) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                       have q817 := Oom.fuse_neg _ _ _ _ _ _ q816 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q813
                       have q818 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q748 (Oom.dot (Int.ofNat 1) q758 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                         (Int.negSucc 0) q748 (Oom.dot (Int.ofNat 1) (Oom.L 2) Oom.dotZ)))) _ (And.left q756) q803 q817
                       have q819 := Oom.fuse_left _ _ _ _ _ _ q734 (Oom.L 3) (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q820 := Oom.fuse_cancel _ _ _ _ _ _ q819 q748 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q821 := Oom.fuse_both _ _ _ _ _ _ q820 Oom.dotU (Int.negSucc 4) (Int.ofNat 3) (Int.negSucc 1) (@Eq.refl ℤ (Int.negSucc 1))
                       have q822 := Oom.fuse_cancel _ _ _ _ _ _ q41 (Oom.L 3) (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q823 := Oom.fuse_both _ _ _ _ _ _ q822 Oom.dotU (Int.negSucc 1) (Int.ofNat 2) (Int.ofNat 0) rfl
                       have q824 := Oom.fuse_pos _ _ _ _ _ _ q823 rfl rfl rfl true _ Oom.miss_zero (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_num_up _ 3 rfl 2 (@Eq.refl Bool true)))
                       have q825 := Oom.fuse_pos _ _ _ _ _ _ q821 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q824 (Oom.FM.Forward.toHolds _ _ q818)
                       have q826 := Oom.fuse_neg _ _ _ _ _ _ q755 rfl rfl rfl false false q825
                       have q827 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 65)
                       have q828 := Oom.fuse_cancel _ _ _ _ _ _ q827 q267 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q829 := Oom.fuse_both _ _ _ _ _ _ q828 Oom.dotU (Int.negSucc 5) (Int.negSucc 58) (Int.negSucc 0) rfl
                       have q830 := Oom.fuse_pos _ _ _ _ _ _ q829 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) q791
                       have q831 := Oom.fuse_cancel _ _ _ _ _ _ q728 q739 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q832 := Oom.fuse_both _ _ _ _ _ _ q831 Oom.dotU (Int.negSucc 0) (Int.ofNat 5) (Int.negSucc 5) rfl
                       have q833 := Oom.fuse_neg _ _ _ _ _ _ q832 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q830
                       have q834 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q751 q826 q833)
                       have q835 := Oom.fuse_cancel _ _ _ _ _ _ q734 q739 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q836 := Oom.fuse_both _ _ _ _ _ _ q835 Oom.dotU (Int.negSucc 4) (Int.ofNat 5) (Int.ofNat 0) rfl
                       have q837 := Oom.fuse_pos _ _ _ _ _ _ q836 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q834
                       have q838 := Oom.fuse_neg _ _ _ _ _ _ q746 rfl rfl rfl false false q837
                       have q839 := Oom.fuse_right _ _ _ _ _ _ q41 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q840 := Oom.fuse_left _ _ _ _ _ _ q839 q267 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q841 := Oom.fuse_cancel _ _ _ _ _ _ q840 q668 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q842 := Oom.fuse_both _ _ _ _ _ _ q841 Oom.dotU (Int.negSucc 5) (Int.ofNat 0) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                       have q843 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 64)
                       have q844 := Oom.fuse_cancel _ _ _ _ _ _ q843 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q845 := Oom.fuse_both _ _ _ _ _ _ q844 Oom.dotU (Int.negSucc 64) (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q846 := Oom.fuse_pos _ _ _ _ _ _ q845 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base n))
                       have q847 := Oom.fuse_left _ _ _ _ _ _ q41 (Oom.L n) (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q848 := Oom.fuse_cancel _ _ _ _ _ _ q847 q267 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q849 := Oom.fuse_both _ _ _ _ _ _ q848 Oom.dotU (Int.negSucc 5) (Int.negSucc 58) (Int.negSucc 64) rfl
                       have q850 := Oom.fuse_pos _ _ _ _ _ _ q849 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q846 q791
                       have q853 := fun (q851 : Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q668 (Oom.dot (Int.negSucc 0) (Oom.L n) Oom.dotZ)))) => Oom.Laws.L_leRow _ _ le (@Oom.Order.restore _ _ _ _
                         (@Oom.Order.step _ _ _ q668 _ _ rfl) q851)
                       have q854 := Oom.fuse_pos _ _ _ _ _ _ q842 rfl rfl rfl true _ q850 (Oom.FM.Forward.toHolds _ _ q853)
                       have q855 := Oom.fuse_cancel _ _ _ _ _ _ q729 q730 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q856 := Oom.fuse_both _ _ _ _ _ _ q855 Oom.dotU (Int.negSucc 0) (Int.ofNat 5) (Int.negSucc 5) (@Eq.refl ℤ (Int.negSucc 5))
                       have q857 := Oom.fuse_neg _ _ _ _ _ _ q856 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q854
                       have q858 := Oom.FM.Forward.toHolds _ _ (Oom.FM.Forward.lift2 _ _ _ q742 q838 q857)
                       have q859 := Oom.fuse_pos _ _ _ _ _ _ q737 rfl rfl rfl true _ Oom.miss_zero q858
                       have q860 := Oom.fuse_neg _ _ _ _ _ _ q733 rfl rfl rfl false false q859
                       let q861 := Oom.L (c.k * n)
                       have q862 := Oom.fuse_right _ _ _ _ _ _ q41 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q863 := Oom.fuse_cancel _ _ _ _ _ _ q862 q267 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q864 := Oom.fuse_left _ _ _ _ _ _ q863 q668 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q865 := Oom.fuse_cancel _ _ _ _ _ _ q864 q861 (Int.ofNat 1) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q866 := Oom.fuse_both _ _ _ _ _ _ q865 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 4) rfl
                       have q867 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 5)
                       have q868 := Oom.fuse_cancel _ _ _ _ _ _ q867 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q869 := Oom.fuse_cancel _ _ _ _ _ _ q868 q668 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q870 := Oom.fuse_both _ _ _ _ _ _ q869 Oom.dotU (Int.negSucc 4) (Int.ofNat 0) (Int.negSucc 0) rfl
                       have q871 := Oom.fuse_pos _ _ _ _ _ _ q870 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (Oom.FM.Forward.toHolds _ _ q853)
                       have q872 := Oom.Laws.L_mulRow_up _ _ _ (@Eq.refl ℕ (c.k * n))
                       have q873 := Oom.fuse_cancel _ _ _ _ _ _ q35 (Oom.L n) (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q874 := Oom.fuse_right _ _ _ _ _ _ q873 q267 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q875 := Oom.fuse_left _ _ _ _ _ _ q874 (Oom.L c.k) (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q876 := Oom.fuse_cancel _ _ _ _ _ _ q875 q861 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q877 := Oom.fuse_both _ _ _ _ _ _ q876 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q878 := Oom.fuse_neg _ _ _ _ _ _ q877 rfl rfl rfl false false (@Oom.fuse_pos _ _ _ _ _ _ (@Oom.fuse_both _ _ _ _ _ _ (@Oom.fuse_cancel _ _ _ _ _ _ q734 _ _ _ (@Eq.refl ℤ (Int.ofNat 0))) _ _ _ _ (@Eq.refl ℤ
                         (Int.ofNat 0))) (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) _ _ Oom.miss_zero q773)
                       have q879 := Oom.fuse_right _ _ _ _ _ _ q35 (Oom.L n) (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q880 := Oom.fuse_right _ _ _ _ _ _ q879 q267 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q881 := Oom.fuse_cancel _ _ _ _ _ _ q880 q861 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q882 := Oom.fuse_both _ _ _ _ _ _ q881 Oom.dotU (Int.negSucc 0) (Int.ofNat 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.negSucc 0))
                       have q883 := Oom.fuse_nil (Int.ofNat 1) (Int.ofNat 1) (Int.ofNat 59)
                       have q884 := Oom.fuse_cancel _ _ _ _ _ _ q883 (Oom.L n) (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q885 := Oom.fuse_both _ _ _ _ _ _ q884 Oom.dotU (Int.negSucc 59) (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q886 := Oom.fuse_pos _ _ _ _ _ _ q885 rfl rfl rfl true _ (Oom.miss_neg true (Int.negSucc 0) rfl) (@Oom.FM.Forward.toHolds _ _ (@Oom.Laws.L_base n))
                       have q887 := Oom.fuse_both _ _ _ _ _ _ q848 Oom.dotU (Int.negSucc 0) (Int.negSucc 58) (Int.negSucc 59) rfl
                       have q888 := Oom.fuse_pos _ _ _ _ _ _ q887 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ q886 q791
                       have q889 := Oom.fuse_neg _ _ _ _ _ _ q882 rfl rfl rfl false false q888
                       have q890 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q861 (Oom.dot (Int.ofNat 1) (Oom.L c.k) (Oom.dot (Int.ofNat 1) (Oom.L n) Oom.dotZ))))) (Oom.Miss false
                         (Oom.dot (Int.negSucc 0) Oom.dotU (Oom.dot (Int.negSucc 0) q861 Oom.dotZ))) _ (And.left q872) q878 q889
                       have q891 := Oom.fuse_pos _ _ _ _ _ _ q866 rfl rfl rfl true _ q871 (Oom.FM.Forward.toHolds _ _ q890)
                       have q892 := Oom.fuse_left _ _ _ _ _ _ q729 q861 (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q893 := Oom.fuse_cancel _ _ _ _ _ _ q892 q712 (Int.negSucc 0) (Int.negSucc 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q894 := Oom.fuse_both _ _ _ _ _ _ q893 Oom.dotU (Int.ofNat 1) (Int.ofNat 6) (Int.negSucc 4) (@Eq.refl ℤ (Int.negSucc 4))
                       have q895 := Oom.fuse_neg _ _ _ _ _ _ q894 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) false false q891
                       have q896 := Oom.FM.Forward.lift2 (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot (Int.negSucc 0) q712 (Oom.dot (Int.ofNat 1) q730 Oom.dotZ)))) (Oom.Miss false (Oom.dot (Int.ofNat 1) Oom.dotU (Oom.dot
                         (Int.negSucc 0) q712 (Oom.dot (Int.ofNat 1) q861 Oom.dotZ)))) _ q727 q860 q895
                       have q903 := Oom.fuse_right _ _ _ _ _ _ q35 q6 (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q904 := Oom.fuse_left _ _ _ _ _ _ q903 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.ofNat 1) rfl
                       have q905 := Oom.fuse_cancel _ _ _ _ _ _ q904 q267 (Int.negSucc 0) (Int.negSucc 0) rfl
                       have q906 := Oom.fuse_both _ _ _ _ _ _ q905 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) (@Eq.refl ℤ (Int.ofNat 0))
                       have q907 := Oom.fuse_cancel _ _ _ _ _ _ q41 q6 (Int.negSucc 0) (Int.ofNat 1) rfl
                       have q908 := Oom.fuse_cancel _ _ _ _ _ _ q907 (Oom.L (2 ^ c.M) :) (Int.ofNat 1) (Int.negSucc 0) rfl
                       have q909 := Oom.fuse_both _ _ _ _ _ _ q908 Oom.dotU (Int.ofNat 0) (Int.ofNat 0) (Int.ofNat 0) rfl
                       have q910 := Oom.Laws.L_powTwo_up _ _ (@Eq.refl ℕ (2 ^ c.M :))
                       have q911 := Oom.FM.Forward.toHolds _ (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) (Oom.L (2 ^ c.M)) (Oom.dot (Int.ofNat 1) q6 Oom.dotZ)) :) q910
                       have q912 := Oom.fuse_pos _ _ _ _ _ _ q909 (@Eq.refl Bool true) (@Eq.refl Bool true) (@Eq.refl Bool true) true _ Oom.miss_zero q911
                       have q913 := Oom.fuse_neg _ _ _ _ _ _ q906 rfl rfl rfl false false q912
                       have q914 := Oom.FM.Forward.lift1 (Oom.Miss false (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.negSucc 0) q267 (Oom.dot (Int.ofNat 1) (Oom.L (2 ^ c.M)) Oom.dotZ))) :) _ (Oom.Laws.L_leRow _ _ (Scale.M_upper c)) q913
                       have q920 := fun (q1 : Nat.lt (c.r * c.E) q4) => have q899 := (fun (q897 : Oom.Miss true (Oom.dot (Int.ofNat 0) Oom.dotU (Oom.dot (Int.ofNat 1) q712 (Oom.dot (Int.negSucc 0) q688 Oom.dotZ)))) => And.left
                         (Oom.Laws.L_ltRow _ _ q1) (@Oom.Order.restore _ _ _ _ (@Oom.Order.step _ _ q688 q712 _ _ rfl) q897) :); have q900 := (Oom.combine _ _ _ q705 q710 (Oom.combine _ _ _ q726 q896 q899) :);
                         have q901 := (Oom.combine _ _ _ q650 (Oom.FM.Forward.lift1 _ _ q653 q666) (Oom.combine _ _ _ q683 q686 q900) :); have q902 := (Oom.combine _ _ _ q303 (Oom.FM.Forward.lift3 _ _ _ _ q309 q575 q598 q629) q901 :);
                         have q915 := (Oom.combine _ _ _ q252 (Oom.FM.Forward.lift1 _ _ q255 q265) (Oom.combine _ _ _ q282 q902 q914) :); have q916 := (Oom.combine _ _ _ q196 (Oom.FM.Forward.lift1 _ _ q200 q232) q915 :);
                         have q917 := (Oom.combine _ _ _ q164 (Oom.FM.Forward.lift1 _ _ q167 q177) q916 :); have q918 := (Oom.combine _ _ _ q63 (Oom.FM.Forward.lift1 _ _ q67 q146) q917 :);
                         (Oom.combine _ _ _ q31 (Oom.FM.Forward.lift1 _ _ q34 q45) q918 :)
                       exact Nat.le_of_not_gt q920))

instance : BarrierAPI where
  barrier _ _ flat := by
    iterate 4 refine Eventually.of_forall (fun _ => ?_)
    exact fun c e _ _ _ _ => no_trip c (e.symm ▸ flat)

end OAI.NumberTheory.HeckeWeil.Flats.Barrier
